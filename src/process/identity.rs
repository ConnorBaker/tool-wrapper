//! Relate the verified sequence of child accesses to Linux PID lifetimes.
//! A process incarnation distinguishes two processes successively using the
//! same PID. Group membership is sampled separately at every system call.

use super::child::WaitStatus;
use super::reap::{Action, DirectChild, cleanup};
use super::supervision::{Access, Target, addressed};
use vstd::prelude::*;

verus! {
    impl<P, S> Access<P, S> {
        pub(super) open spec fn target(self) -> Target<P> {
            match self {
                Self::Send(t) => t,
                Self::Poll(p) | Self::Reap(p, _) | Self::Cleanup(p, _) => Target::Process(p),
            }
        }

        // A final cleanup wait can release the PID even if its outcome is unknown.
        pub(super) open spec fn consumes(self) -> bool {
            self is Reap || self matches Self::Cleanup(_, Action::AlreadyReaped | Action::Wait(_))
        }

        pub(super) open spec fn permitted(self, pid: P, shared: bool, last: bool) -> bool {
            &&& match self.target() { Target::Process(p) => p == pid, Target::Group(g) => !shared && g == pid }
            &&& self.consumes() ==> last
        }
    }

    pub(super) open spec fn bound<P,S>(log: Seq<Access<P,S>>, pid: P, shared: bool) -> bool {
        forall|i:int| 0 <= i < log.len() ==> (#[trigger] log[i]).permitted(pid, shared, i + 1 == log.len())
    }

    /// Process snapshots at the invocation of each wait, kill or probe.
    pub(super) struct Table<P> {
        pub slots: Map<P, int>,
        pub groups: Map<int, P>,
    }

    /// Linux reserves an unreaped child's PID. With exclusive reaping and
    /// SIGCHLD auto-reap disabled, only a consuming wait can relinquish it.
    /// After a consuming wait the next snapshot may immediately reuse the PID.
    pub(super) open spec fn exclusive<P,S>(worlds: Seq<Table<P>>, log: Seq<Access<P,S>>, pid: P, spawned: int) -> bool {
        &&& worlds.len() == log.len() + 1
        &&& worlds[0].slots.contains_key(pid) && worlds[0].slots[pid] == spawned
        &&& forall|i:int| 0 <= i < log.len() && !(#[trigger] log[i]).consumes()
            && worlds[i].slots.contains_key(pid) ==> worlds[i+1].slots.contains_key(pid)
                && worlds[i+1].slots[pid] == worlds[i].slots[pid]
    }

    /// Kernel addressing before delivery/permission checks. Group membership
    /// can change freely between two sends to the same numeric PGID.
    pub(super) open spec fn recipients<P,S>(world: Table<P>, call: Access<P,S>) -> Set<int> {
        match call.target() {
            Target::Process(p) =>
                if world.slots.contains_key(p) { set![world.slots[p]] } else { Set::empty() },
            Target::Group(g) =>
                world.groups.dom().filter(|instance:int| world.groups[instance] == g),
        }
    }

    pub(super) open spec fn addresses_instance<P,S>(world: Table<P>, call: Access<P,S>, pid: P, spawned: int, shared: bool) -> bool {
        &&& world.slots.contains_key(pid) && world.slots[pid] == spawned
        &&& if call.target() is Group {
            !shared && recipients(world, call) == world.groups.dom().filter(|instance:int| world.groups[instance] == pid)
        } else { recipients(world, call) == set![spawned] }
    }

    pub(super) open spec fn targets_spawned<P,S>(worlds: Seq<Table<P>>, log: Seq<Access<P,S>>, pid: P, spawned: int, shared: bool) -> bool {
        forall|i:int| 0 <= i < log.len() ==> addresses_instance(worlds[i], #[trigger] log[i], pid, spawned, shared)
    }

    /// Under exclusive reaping, the supervisor and its cleanup address the
    /// same child incarnation, or its current group, until the consuming wait.
    pub(super) open spec fn owned_accesses<P,S>(accesses: Seq<Access<P,S>>, cleanup: Seq<Access<P,S>>, pid: P, shared: bool) -> bool {
        let log = accesses + cleanup;
        &&& bound(log, pid, shared)
        &&& forall|worlds: Seq<Table<P>>, spawned: int| #[trigger] exclusive(worlds, log, pid, spawned) ==>
            targets_spawned(worlds, log, pid, spawned, shared)
    }

    proof fn still_reserved<P,S>(worlds: Seq<Table<P>>, log: Seq<Access<P,S>>, pid: P, spawned: int, shared: bool, i: int)
        requires exclusive(worlds, log, pid, spawned), bound(log, pid, shared), 0 <= i < log.len(),
        ensures worlds[i].slots.contains_key(pid), worlds[i].slots[pid] == spawned,
        decreases i,
    {
        if i > 0 {
            still_reserved(worlds, log, pid, spawned, shared, i-1);
            assert(!log[i-1].consumes());
        }
    }

    pub(super) proof fn compose<C: DirectChild>(log: Seq<Access<i32,WaitStatus>>, before: Seq<Access<i32,WaitStatus>>,
        after: Seq<Access<i32,WaitStatus>>, pid: i32, shared: bool, result: Result<WaitStatus,C::Error>)
        requires addressed(log, pid, shared, match result { Ok(s) => Some(s), Err(_) => None }),
            cleanup::<C,WaitStatus>(pid, before, after, result),
        ensures after.len() >= before.len(), owned_accesses(log, after.skip(before.len() as int), pid, shared),
    {
        let tail = after.skip(before.len() as int);
        let all = log + tail;
        assert forall|i:int| 0 <= i < all.len() implies
            (#[trigger] all[i]).permitted(pid, shared, i + 1 == all.len()) by {
            if i < log.len() {
                assert(all[i] == log[i]);
            } else {
                let j = i - log.len();
                assert(all[i] == after[before.len()+j]);
            }
        }
        assert forall|worlds:Seq<Table<i32>>, spawned:int| #[trigger] exclusive(worlds, all, pid, spawned)
            implies targets_spawned(worlds, all, pid, spawned, shared) by {
            assert forall|i:int| 0 <= i < all.len() implies
                addresses_instance(worlds[i], #[trigger] all[i], pid, spawned, shared) by {
                still_reserved(worlds, all, pid, spawned, shared, i);
                if !(all[i].target() is Group) {
                    assert(recipients(worlds[i], all[i]) =~= set![spawned]);
                }
            }
        }
    }
}
