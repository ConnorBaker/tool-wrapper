//! Shared view of open descriptors and the objects they reference.

use crate::inheritance::{Descriptor, DescriptorTable};
use crate::native_dirstream::Bindings;
use vstd::prelude::*;

verus! {

#[verus::trusted]
pub(super) struct Slot {
    pub descriptor: Descriptor,
    pub directory: Option<nat>,
    // Only an exclusively held marker has a stable metadata view.
    pub stable_marker: Option<crate::prepare::MarkerFile>,
}

#[verus::trusted]
pub(super) type Slots = Map<u32, Slot>;
pub(super) type Allocations = Map<usize, i32>;

pub(super) open spec fn has_slot(slots: Slots, fd: i32) -> bool {
    fd>=0 && slots.contains_key(fd as u32)
}

pub(super) open spec fn descriptors(slots: Slots) -> DescriptorTable {
    Map::new(slots.dom(), |fd:u32| slots[fd].descriptor)
}

pub(super) open spec fn bindings(slots: Slots) -> Bindings {
    let directory_slots = slots.dom().filter(|fd:u32| fd <= i32::MAX as u32
        && slots[fd].directory is Some);
    Map::new(directory_slots.map(|fd:u32| fd as i32), |fd:i32| slots[fd as u32].directory.unwrap())
}

pub(super) proof fn binding_domain(slots:Slots, fd:i32)
    ensures bindings(slots).contains_key(fd) ==
        (has_slot(slots,fd) && slots[fd as u32].directory is Some),
{
    let keys = slots.dom().filter(|s:u32| s <= i32::MAX as u32 && slots[s].directory is Some);
    if bindings(slots).contains_key(fd) {
        let s = choose|s:u32| keys.contains(s) && s as i32 == fd;
        assert(fd >= 0 && s == fd as u32);
    } else if has_slot(slots,fd) && slots[fd as u32].directory is Some {
        assert(keys.contains(fd as u32) && (fd as u32) as i32 == fd);
    }
}

pub(super) open spec fn marked(slots: Slots, fd: i32, raw: i64) -> Slots {
    with_cloexec(slots,fd,true,raw)
}

pub(super) open spec fn with_cloexec(slots: Slots, fd: i32, close: bool, raw: i64) -> Slots {
    let at = fd as u32;
    if raw == 0 {
        slots.insert(at, Slot { descriptor: Descriptor { close_on_exec: close, ..slots[at].descriptor },
            ..slots[at] })
    } else { slots }
}

pub(super) trait Physical: crate::native_commit::Observations {
    type Frame;
    spec fn frame(&self) -> Self::Frame;
    spec fn returning_context(&self) -> bool;
    spec fn slots(&self) -> Slots;
    spec fn allocations(&self) -> Allocations;

    proof fn slots_at_current_cut(&self)
        ensures self.slots() == crate::native_commit::current_slots(self);
}

pub(super) proof fn project_close(slots: Slots, fd: i32)
    requires fd>=0,
    ensures bindings(slots.remove(fd as u32)) == bindings(slots).remove(fd),
        descriptors(slots.remove(fd as u32)) == descriptors(slots).remove(fd as u32),
{
    let after = slots.remove(fd as u32);
    assert(bindings(after) =~= bindings(slots).remove(fd)) by {
        assert forall|i:i32| bindings(after).contains_key(i) == bindings(slots).remove(fd).contains_key(i) by {
            binding_domain(slots,i);
            binding_domain(after,i);
            if i>=0 && i as u32 == fd as u32 { assert(i==fd); }
        }
    }
    assert(descriptors(after) =~= descriptors(slots).remove(fd as u32));
}

} // verus!
