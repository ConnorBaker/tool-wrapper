//! Keep Rust's internal spawn allocation above the standard descriptors.

#[cfg(verus_keep_ghost)]
use super::inheritance::{Descriptor, DescriptorTable, retains, transitive_retention};
use super::signals::UnrestoredStop;
#[cfg(verus_keep_ghost)]
use super::{installed_open, native_pipes::ChildReceipt, std_child, std_wait::io_errno};
use rustix::fs::{Mode, OFlags, open};
use rustix::process::Pid;
use std::os::fd::{AsRawFd, OwnedFd};
use std::{
    io,
    process::{Child, ChildStderr, ChildStdin, ChildStdout, Command},
};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, set::Set};

verus! {
    // The reply already carries the outcome. Record only where it came from.
    pub(super) enum Cut<S> {
        ReservationFailed(u32),
        Spawned(S,S),
    }

    pub(super) open spec fn occupied(table: DescriptorTable, until: u32) -> bool {
        forall|slot: u32| slot < until ==> #[trigger] table.contains_key(slot)
    }

    pub(super) open spec fn prepared(before: DescriptorTable, at_spawn: DescriptorTable) -> bool {
        &&& occupied(at_spawn, 3) && retains(before,at_spawn)
        &&& forall|slot: u32| slot < 3 ==> {
            if #[trigger] before.contains_key(slot) {
                at_spawn[slot] == before[slot]
            } else {
                at_spawn[slot].close_on_exec
            }
        }
    }

    pub(super) open spec fn extended(before: DescriptorTable, peers: DescriptorTable, after: DescriptorTable) -> bool {
        &&& forall|slot: u32| #[trigger] peers.contains_key(slot) ==> slot >= 3 && !before.contains_key(slot)
        &&& after == before.union_prefer_right(peers)
    }

    pub(super) proof fn no_peers(table: DescriptorTable)
        ensures extended(table,Map::empty(),table),
    {
        assert(table.union_prefer_right(Map::empty()) =~= table);
    }


}

proof_trait! {
    trait Reservation: Sized {
        spec {
            spec fn ready(&self, slot: u32) -> bool;
            spec fn missing(origin: &Self, current: &Self, slot: u32) -> bool;
            spec fn finished(origin: &Self, current: &Self, slot: u32,
                result: Result<Option<Self::Owner>, Self::Error>) -> bool;
            spec fn slot(owner: Self::Owner) -> i32;
            spec fn vacant(error: &Self::Error) -> bool;
        }
        type Owner;
        type Error;

        fn probe(&mut self, slot: u32) -> (r: Result<(), Self::Error>) {
            requires old(self).ready(slot),
            ensures match r {
                Ok(()) => Self::finished(old(self),final(self),slot,Ok(None)),
                Err(error) if Self::vacant(&error) => Self::missing(old(self),final(self),slot),
                Err(error) => Self::finished(old(self),final(self),slot,Err(error)),
            },
        }
        fn open_root(&mut self, #[cfg(verus_keep_ghost)] slot: u32, #[cfg(verus_keep_ghost)] origin: Ghost<Self>) -> (r: Result<Self::Owner, Self::Error>) {
            requires Self::missing(&origin@,old(self),slot),
            ensures match r {
                Ok(owner) => Self::slot(owner) == slot
                    && Self::finished(&origin@,final(self),slot,Ok(Some(owner))),
                Err(error) => Self::finished(&origin@,final(self),slot,Err(error)),
            },
        }
        fn number(owner: &Self::Owner) -> (r: i32) {
            ensures r == Self::slot(*owner),
        }
        fn is_missing(error: &Self::Error) -> (r: bool) {
            ensures r == Self::vacant(error),
        }
        fn conflict(&mut self, owner: Self::Owner) -> (r: Self::Error) {
            requires false,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).ready(slot), slot < 3,
    ensures R::finished(old(io),final(io),slot,r),
))]
pub(super) fn reserve_slot<R: Reservation>(
    io: &mut R,
    slot: u32,
) -> Result<Option<R::Owner>, R::Error> {
    proof_decl! { let ghost origin = *io; }
    match io.probe(slot) {
        Ok(()) => return Ok(None),
        Err(error) if !R::is_missing(&error) => return Err(error),
        Err(_) => {}
    }
    let owner = io.open_root(
        #[cfg(verus_keep_ghost)]
        slot,
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(origin)),
    )?;
    if R::number(&owner) != slot as i32 {
        return Err(io.conflict(owner));
    }
    Ok(Some(owner))
}

proof_trait! {
    trait Slots: Sized {
        spec {
            spec fn table(&self) -> DescriptorTable;
            spec fn reserved(&self, count:u32) -> bool;
            spec fn descriptor(owner: Self::Owner) -> (u32, Descriptor);
            spec fn peers(child: Self::Child) -> DescriptorTable;
            spec fn admitted(command: &Self::Command) -> bool;
            spec fn same_command(before: &Self::Command, after: &Self::Command) -> bool;
            spec fn entered(before:&Self, after:&Self) -> bool;
            spec fn exited(before:&Self, after:&Self) -> bool;
            spec fn scope(before:&Self, after:&Self, cut:Cut<Self>, reply:Result<Self::Child,Self::Error>) -> bool;
            spec fn launched(command:&Self::Command, before:&Self, after:&Self,
                reply:Result<Self::Child,Self::Error>) -> bool;
            proof fn unroll(before:&Self, held:&Self, used:&Self, after:&Self, cut:Cut<Self>,
                reply:Result<Self::Child,Self::Error>)
                requires Self::entered(before,held), Self::scope(held,used,cut,reply),
                    *used == *after || Self::exited(used,after),
                ensures Self::scope(before,after,cut,reply);
        }
        type Owner;
        type Child;
        type Command;
        type Error;
        fn reserve(&mut self, slot: u32) -> (r: Result<Option<Self::Owner>, Self::Error>) {
            requires slot < 3, old(self).reserved(slot), occupied(old(self).table(),slot),
            ensures r is Ok ==> final(self).reserved((slot+1) as u32) && Self::entered(old(self),final(self)),
                match r {
                    Err(error) => final(self).table() == old(self).table()
                        && Self::scope(old(self),final(self),Cut::ReservationFailed(slot),Err(error)),
                    Ok(None) => old(self).table().contains_key(slot) && final(self).table() == old(self).table(),
                    Ok(Some(owner)) => {
                        let (actual,file) = Self::descriptor(owner);
                        &&& actual == slot && file.close_on_exec
                        &&& !old(self).table().contains_key(slot)
                        &&& final(self).table() == old(self).table().insert(slot,file)
                    },
                },
        }
        fn release(&mut self, owner: Self::Owner) -> (r: ()) {
            requires old(self).table().contains_pair(Self::descriptor(owner).0, Self::descriptor(owner).1),
            ensures final(self).table() == old(self).table().remove(Self::descriptor(owner).0),
                Self::exited(old(self),final(self)),
        }
        fn launch(&mut self, command: &mut Self::Command) -> (r: Result<Self::Child,Self::Error>) {
            requires old(self).reserved(3), occupied(old(self).table(),3), Self::admitted(old(command)),
            ensures extended(old(self).table(),
                    match r { Ok(child) => Self::peers(child), Err(_) => Map::empty() }, final(self).table()),
                Self::scope(old(self),final(self),Cut::Spawned(*old(self),*final(self)),r),
                Self::launched(old(command),old(self),final(self),r),
                Self::same_command(old(command), final(command)),
        }
    }
}

verus! {
    pub(super) open spec fn returned<S: Slots>(r: Result<S::Child,S::Error>) -> DescriptorTable {
        match r { Ok(child) => S::peers(child), Err(_) => Map::empty() }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires slot <= 3, old(io).reserved(slot), occupied(old(io).table(),slot), S::admitted(old(command)),
    ensures extended(old(io).table(),returned::<S>(r),final(io).table()),
        S::scope(old(io),final(io),final(cut)@,r),
        match final(cut)@ {
            Cut::ReservationFailed(at) => slot <= at < 3 && r is Err && *final(command) == *old(command),
            Cut::Spawned(before,after) => prepared(old(io).table(),before.table())
                && S::same_command(old(command),final(command)) && S::launched(old(command),&before,&after,r),
        },
    decreases 3 - slot as int,
))]
pub(super) fn protect<S: Slots>(
    io: &mut S,
    command: &mut S::Command,
    slot: u32,
    #[cfg(verus_keep_ghost)] cut: &mut Ghost<Cut<S>>,
) -> Result<S::Child, S::Error> {
    if slot == 3 {
        let reply = io.launch(command);
        proof! { *cut = Ghost(Cut::Spawned(*old(io),*io)); }
        return reply;
    }
    let owner = match io.reserve(slot) {
        Ok(owner) => owner,
        Err(error) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                *cut = Ghost(Cut::ReservationFailed(slot));
                no_peers(old(io).table());
            }
            return Err(error);
        }
    };
    let next = slot + 1;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(occupied(io.table(),next)) by {
            assert forall|fd: u32| fd < next implies #[trigger] io.table().contains_key(fd) by {
                if fd < slot { assert(old(io).table().contains_key(fd)); }
            }
        }
    }
    proof_decl! { let ghost held = *io; let ghost reservation = owner; }
    let reply = protect(
        io,
        command,
        next,
        #[cfg(verus_keep_ghost)]
        cut,
    );
    proof_decl! { let ghost used = *io; }
    if let Some(owner) = owner {
        #[cfg(verus_keep_ghost)]
        proof! {
            let (slot, file) = S::descriptor(owner);
            let peers = returned::<S>(reply);
            assert(!peers.contains_key(slot));
            assert(io.table().contains_pair(slot,file));
            assert(io.table().remove(slot) =~= old(io).table().union_prefer_right(peers));
            assert forall|fd: u32| #[trigger] peers.contains_key(fd) implies
                fd >= 3 && !old(io).table().contains_key(fd) by {
                assert(fd != slot);
            }
        }
        io.release(owner);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        S::unroll(old(io),&held,&used,io,cut@,reply);
        if let Cut::Spawned(at,_) = cut@ {
            let before = old(io).table();
            let reserved = held.table();
            transitive_retention(before,reserved,at.table());
            assert forall|fd:u32| fd < 3 implies
                if #[trigger] before.contains_key(fd) {
                    at.table()[fd] == before[fd]
                } else { at.table()[fd].close_on_exec } by {
                if reservation is Some {
                    if fd == slot {
                        assert(reserved[fd].close_on_exec);
                        assert(at.table()[fd] == reserved[fd]);
                    } else {
                        assert(reserved.contains_key(fd) == before.contains_key(fd));
                        assert(reserved.contains_key(fd) ==> at.table()[fd] == reserved[fd]);
                    }
                }
            }
        }
    }
    reply
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn spawn(command: &mut Command) -> io::Result<Child> {
    protect(&mut Native, command, 0)
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok(child) ==> std_child::pid(&child) > 0 && std_child::spawned_from(&child,old(command)),
        std_child::observed_spawn(old(command),final(command),r),
        crate::std_command::callbacks(final(command)) == crate::std_command::callbacks(old(command)),
        crate::std_command::process_group(final(command)) == crate::std_command::process_group(old(command)),
))]
fn spawn_at_boundary(command: &mut Command) -> io::Result<Child> {
    command.spawn()
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(field =>
    ensures std_child::input_slot(*field) == std_child::pipes(old(child)).0,
        std_child::pipes(final(child)) == (
            std_child::input_slot(*final(field)),
            std_child::pipes(old(child)).1, std_child::pipes(old(child)).2),
        std_child::pid(final(child)) == std_child::pid(old(child)),
        std_child::fork_point(final(child)) == std_child::fork_point(old(child)),
        std_child::launch_configuration(final(child)) == std_child::launch_configuration(old(child)),
))]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
fn input_field(child: &mut Child) -> &mut Option<ChildStdin> {
    &mut child.stdin
}

pub(super) struct Supervised<M, E> {
    pub(super) handle: Child,
    #[cfg(verus_keep_ghost)]
    pub(super) receipt: Ghost<ChildReceipt>,
    pub(super) watched: M,
    pub(super) unrestored_stop: Option<UnrestoredStop<E>>,
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires receipt@.owns(&child),
    ensures r.receipt@ == receipt@.without_input(), r.receipt@.owns(&r.handle),
        std_child::launch_configuration(&r.handle) == std_child::launch_configuration(&child),
        r.watched == *watched, r.unrestored_stop is None,
))]
pub(super) fn admit<M: Copy, E>(
    mut child: Child,
    watched: &M,
    #[cfg(verus_keep_ghost)] receipt: Ghost<ChildReceipt>,
) -> Supervised<M, E> {
    proof_decl! { let ghost before = child; }
    drop(input_field(&mut child).take());
    proof! { receipt@.closed_input_of(&before,&child); }
    Supervised {
        handle: child,
        #[cfg(verus_keep_ghost)]
        receipt: verus_exec_expr!(Ghost(receipt@.without_input())),
        watched: *watched,
        unrestored_stop: None,
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(fields =>
    ensures (*fields.0 is Some) == (std_child::pipes(child).1 is Some),
        (*fields.1 is Some) == (std_child::pipes(child).2 is Some),
))]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
fn output_fields(child: &Child) -> (&Option<ChildStdout>, &Option<ChildStderr>) {
    (&child.stdout, &child.stderr)
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (std_child::pipes(child).1 is Some || std_child::pipes(child).2 is Some),
))]
pub(super) fn has_output(child: &Child) -> bool {
    let (out, err) = output_fields(child);
    out.is_some() || err.is_some()
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures std_child::number(r) == std_child::pid(child),
))]
pub(super) fn child_pid(child: &Child) -> Pid {
    Pid::from_child(child)
}

// Raw standard slots may be vacant and cannot be passed as borrowed owners.
#[inline]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires slot < 3,
    ensures match r {
        Ok(status) => known@ matches Some(cloexec) && status == if cloexec { 1u32 } else { 0u32 },
        Err(error) => io_errno(&error) matches Some(code)
            && 0 < code <= 4095 && (code == 9 ==> known@ is None),
    },
))]
pub(super) fn probe_slot(
    slot: u32,
    #[cfg(verus_keep_ghost)] known: Ghost<Option<bool>>,
) -> io::Result<u32> {
    let status = super::caller::descriptor_flags(slot as i32);
    if status >= 0 {
        Ok(status as u32)
    } else {
        Err(io::Error::last_os_error())
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires vacant@ < 3, !live@.contains(vacant@),
        forall|slot:u32| slot < vacant@ ==> live@.contains(slot),
    ensures match r {
        Ok(owner) => installed_open::slot(&owner) == vacant@,
        Err(error) => io_errno(&error) matches Some(code) && 0 < code <= 4095,
    },
))]
pub(super) fn open_placeholder(
    #[cfg(verus_keep_ghost)] live: Ghost<Set<u32>>,
    #[cfg(verus_keep_ghost)] vacant: Ghost<u32>,
) -> io::Result<OwnedFd> {
    Ok(open(c"/", OFlags::PATH | OFlags::CLOEXEC, Mode::empty())?)
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) fn retire_placeholder(owner: OwnedFd) {
    drop(owner);
}

#[cfg(not(verus_keep_ghost))]
const CONFLICT: &str = "standard descriptor table changed during launch";

#[cfg(not(verus_keep_ghost))]
struct Native;

#[cfg(not(verus_keep_ghost))]
impl Slots for Native {
    type Error = io::Error;
    type Owner = OwnedFd;
    type Child = Child;
    type Command = Command;

    fn reserve(&mut self, slot: u32) -> io::Result<Option<OwnedFd>> {
        reserve_slot(self, slot)
    }

    fn release(&mut self, owner: OwnedFd) {
        retire_placeholder(owner);
    }

    fn launch(&mut self, command: &mut Command) -> io::Result<Child> {
        spawn_at_boundary(command)
    }
}

#[cfg(not(verus_keep_ghost))]
impl Reservation for Native {
    type Owner = OwnedFd;
    type Error = io::Error;

    fn probe(&mut self, slot: u32) -> io::Result<()> {
        probe_slot(slot).map(drop)
    }

    fn open_root(&mut self) -> io::Result<OwnedFd> {
        open_placeholder()
    }

    fn number(owner: &OwnedFd) -> i32 {
        owner.as_raw_fd()
    }

    fn is_missing(error: &io::Error) -> bool {
        error.raw_os_error() == Some(libc::EBADF)
    }

    fn conflict(&mut self, owner: OwnedFd) -> io::Error {
        retire_placeholder(owner);
        io::Error::other(CONFLICT)
    }
}
