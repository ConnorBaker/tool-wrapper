//! Refine the stdio reservation scope to native descriptor effects.

use super::inheritance::{Descriptor, DescriptorTable};
use super::stdio_guard::{Phase, Slots, occupied, protect, reported};
use vstd::prelude::*;

const F_GETFD: i32 = 1;
const EBADF: i32 = 9;
const PATH_FLAG: u32 = 0o10000000;
const CLOEXEC_FLAG: u32 = 0o2000000;
// Used solely if a syscall violates exclusive lowest-slot allocation.
const CONFLICT: i32 = -1;

verus! {

struct Holder {
    slot: u32,
    descriptor: Ghost<Descriptor>,
}

impl Holder {
    fn as_raw_fd(&self) -> (n: i32)
        requires self.slot <= i32::MAX,
        ensures n == self.slot,
    {
        self.slot as i32
    }
}

trait Linux {
    type Child;
    spec fn stdio(&self) -> DescriptorTable;
    spec fn error(&self) -> i32;

    fn getfd(&mut self, slot: u32, operation: i32) -> (r: i32)
        requires slot < 3, operation == F_GETFD,
        ensures final(self).stdio() == old(self).stdio(),
            r >= 0 ==> old(self).stdio().contains_key(slot),
            r < 0 && final(self).error() == EBADF ==> !old(self).stdio().contains_key(slot);

    fn errno(&self) -> (r: i32)
        ensures r == self.error();

    fn open_root(&mut self, flags: u32, mode: u32) -> (r: Result<Holder,i32>)
        requires flags == PATH_FLAG | CLOEXEC_FLAG, mode == 0,
            exists|slot: u32| slot < 3 && occupied(old(self).stdio(),slot)
                && !#[trigger] old(self).stdio().contains_key(slot),
        ensures match r {
            Ok(owner) => {
                &&& owner.slot < 3 && owner.descriptor@.close_on_exec
                &&& final(self).stdio() == old(self).stdio().insert(owner.slot,owner.descriptor@)
                &&& forall|slot: u32| slot < 3 && occupied(old(self).stdio(),slot)
                    && !#[trigger] old(self).stdio().contains_key(slot) ==> owner.slot == slot
            },
            Err(_) => final(self).stdio() == old(self).stdio(),
        };

    fn close(&mut self, owner: Holder)
        requires old(self).stdio().contains_pair(owner.slot,owner.descriptor@),
        ensures final(self).stdio() == old(self).stdio().remove(owner.slot);

    fn std_spawn(&mut self) -> (r: Result<Self::Child,i32>)
        requires occupied(old(self).stdio(),3),
        ensures final(self).stdio() == old(self).stdio();
}

struct Native<K: Linux> {
    kernel: K,
    phase: Ghost<Phase<K::Child,i32>>,
}

}

#[verus_spec(
    requires old(io).stdio().contains_pair(owner.slot,owner.descriptor@),
    ensures final(io).stdio() == old(io).stdio().remove(owner.slot),
)]
fn close_holder<K: Linux>(io: &mut K, owner: Holder) {
    // Same OwnedFd destructor as the captured ChildStdin handle.
    include!(concat!(env!("NATIVE_PIPES"), "/holder-drop.rs"))
}

#[verus_spec(r =>
    requires slot < 3, occupied(old(io).stdio(),slot),
    ensures match r {
        Ok(Some(owner)) => owner.slot == slot && owner.descriptor@.close_on_exec
            && !old(io).stdio().contains_key(slot)
            && final(io).stdio() == old(io).stdio().insert(slot,owner.descriptor@),
        Ok(None) => old(io).stdio().contains_key(slot) && final(io).stdio() == old(io).stdio(),
        Err(_) => final(io).stdio() == old(io).stdio(),
    },
)]
fn reserve<K: Linux>(io: &mut K, slot: u32) -> Result<Option<Holder>, i32> {
    include!(concat!(env!("NATIVE_PIPES"), "/reserve-stdio.rs"))
}

#[verus_spec(
    requires old(io).stdio().contains_pair(owner.slot,owner.descriptor@),
    ensures final(io).stdio() == old(io).stdio().remove(owner.slot),
)]
fn release<K: Linux>(io: &mut K, owner: Holder) {
    include!(concat!(env!("NATIVE_PIPES"), "/release-stdio.rs"))
}

verus! {

impl<K: Linux> Slots for Native<K> {
    type Error = i32;
    type Owner = Holder;
    type Child = K::Child;

    closed spec fn table(&self) -> DescriptorTable { self.kernel.stdio() }
    closed spec fn phase(&self) -> Phase<K::Child,i32> { self.phase@ }
    closed spec fn descriptor(owner: Holder) -> (u32,Descriptor) {
        (owner.slot,owner.descriptor@)
    }

    fn reserve(&mut self, slot: u32) -> (r: Result<Option<Holder>,i32>) {
        let result = reserve(&mut self.kernel,slot);
        if let Err(error) = result {
            proof { self.phase = Ghost(Phase::Failed(slot,error)); }
        }
        result
    }

    fn release(&mut self, owner: Holder) -> (r: ()) {
        release(&mut self.kernel,owner);
    }

    fn launch(&mut self) -> (r: Result<K::Child,i32>) {
        let ghost table = self.table();
        let result = self.kernel.std_spawn();
        proof { self.phase = Ghost(Phase::Started(table,result)); }
        result
    }
}

fn guarded_spawn<K: Linux>(kernel: K) -> (r: (Native<K>,Result<K::Child,i32>))
    ensures r.0.table() == kernel.stdio(), reported(kernel.stdio(),0,r.0.phase(),r.1),
{
    let mut io = Native {kernel,phase:Ghost(Phase::Preparing)};
    let reply = protect(&mut io,0);
    (io,reply)
}

}
