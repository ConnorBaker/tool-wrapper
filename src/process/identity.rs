//! Relate a live child session to the Linux PID namespace.
use super::supervision::{Target, address};
use vstd::prelude::*;

verus! {
    pub(super) struct Snapshot {
        pub slots: Map<i32, int>,
        pub groups: Map<int, i32>,
    }

    pub(super) open spec fn reserved(world: Snapshot, pid: i32, child: int) -> bool {
        world.slots.contains_key(pid) && world.slots[pid] == child
    }

    // The initial spawn establishes the reservation. Until access closes,
    // exclusive reaping and disabled auto-reap keep each earlier slot reserved.
    pub(super) open spec fn live_prefix(worlds: Seq<Snapshot>, pid: i32, child: int) -> bool {
        &&& worlds.len() > 0 && reserved(worlds[0], pid, child)
        &&& forall|i:int| 0 < i < worlds.len() && reserved(worlds[i-1],pid,child) ==>
            #[trigger] reserved(worlds[i],pid,child)
    }

    pub(super) open spec fn members(world: Snapshot, group: i32) -> Set<int> {
        world.groups.dom().filter(|child:int| world.groups[child] == group)
    }

    pub(super) open spec fn recipients(world: Snapshot, pid: i32, target: Target) -> Set<int> {
        match target {
            Target::Process => if world.slots.contains_key(pid) { set![world.slots[pid]] } else { Set::empty() },
            Target::Group => members(world,pid),
        }
    }

    pub(super) open spec fn protected(pid: i32, shared: bool) -> bool {
        forall|worlds:Seq<Snapshot>, child:int| #[trigger] live_prefix(worlds,pid,child) ==> {
            let world = worlds.last();
            &&& recipients(world,pid,Target::Process) =~= set![child]
            &&& recipients(world,pid,address(shared)) =~= if shared { set![child] } else { members(world,pid) }
        }
    }

    proof fn preserve(worlds: Seq<Snapshot>, pid: i32, child: int, i: int)
        requires live_prefix(worlds,pid,child), 0 <= i < worlds.len(),
        ensures reserved(worlds[i],pid,child),
        decreases i,
    {
        if i > 0 { preserve(worlds,pid,child,i-1); }
    }

    pub(super) proof fn protect(pid: i32, shared: bool)
        ensures protected(pid,shared),
    {
        assert forall|worlds:Seq<Snapshot>, child:int| #[trigger] live_prefix(worlds,pid,child) implies {
            let world = worlds.last();
            &&& recipients(world,pid,Target::Process) =~= set![child]
            &&& recipients(world,pid,address(shared)) =~= if shared { set![child] } else { members(world,pid) }
        } by {
            preserve(worlds,pid,child,worlds.len()-1);
        }
    }
}
