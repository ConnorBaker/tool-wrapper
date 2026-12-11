//! Refine the stdio reservation scope to native descriptor effects.

use super::inheritance::{Descriptor, DescriptorTable};
use super::native_pipes::{ChildPipes, FileDesc, Process};
use super::stdio_guard::occupied;
use vstd::prelude::*;

pub(super) const F_GETFD: i32 = 1;
pub(super) const EBADF: i32 = 9;
pub(super) const PATH_FLAG: u32 = 0o10000000;
pub(super) const CLOEXEC_FLAG: u32 = 0o2000000;
// Used solely if a syscall violates exclusive lowest-slot allocation.
pub(super) const CONFLICT: i32 = -1;

verus! {

pub(super) struct Holder {
    pub(super) slot: u32,
    pub(super) descriptor: Ghost<Descriptor>,
}

impl Holder {
    fn as_raw_fd(&self) -> (n: i32)
        requires self.slot <= i32::MAX,
        ensures n == self.slot,
    {
        self.slot as i32
    }
}

pub(super) struct PipeHistory<E> {
    pub(super) allocated: Seq<int>,
    pub(super) closed_input: Seq<FileDesc>,
    pub(super) launches: Seq<(ChildPipes,Result<Process,E>)>,
}

pub(super) trait Linux {
    type Error;
    spec fn raw_errno(error: Self::Error) -> i32;
    fn error_number(&self, error: &Self::Error) -> (r: i32)
        ensures r == Self::raw_errno(*error);
    spec fn stdio(&self) -> DescriptorTable;
    spec fn error(&self) -> i32;
    spec fn pipe_history(&self) -> PipeHistory<Self::Error>;

    fn getfd(&mut self, slot: u32, operation: i32) -> (r: i32)
        requires slot < 3, operation == F_GETFD,
        ensures final(self).stdio() == old(self).stdio(),
            final(self).pipe_history() == old(self).pipe_history(),
            r >= 0 ==> old(self).stdio().contains_key(slot),
            r < 0 && final(self).error() == EBADF ==> !old(self).stdio().contains_key(slot);

    fn last_error(&self) -> (r: Self::Error)
        ensures Self::raw_errno(r) == self.error();

    fn conflict(&self, message: i32) -> (r: Self::Error)
        requires message == CONFLICT;

    fn open_root(&mut self, flags: u32, mode: u32) -> (r: Result<Holder,Self::Error>)
        requires flags == PATH_FLAG | CLOEXEC_FLAG, mode == 0,
            exists|slot: u32| slot < 3 && occupied(old(self).stdio(),slot)
                && !#[trigger] old(self).stdio().contains_key(slot),
        ensures final(self).pipe_history() == old(self).pipe_history(), match r {
            Ok(owner) => {
                &&& owner.slot < 3 && owner.descriptor@.close_on_exec
                &&& final(self).stdio() == old(self).stdio().insert(owner.slot,owner.descriptor@)
                &&& forall|slot: u32| slot < 3 && occupied(old(self).stdio(),slot)
                    && !#[trigger] old(self).stdio().contains_key(slot) ==> owner.slot == slot
            },
            Err(_) => final(self).stdio() == old(self).stdio(),
        };

    fn close_holder(&mut self, owner: Holder)
        requires old(self).stdio().contains_pair(owner.slot,owner.descriptor@),
        ensures final(self).stdio() == old(self).stdio().remove(owner.slot),
            final(self).pipe_history() == old(self).pipe_history();

}

}

#[verus_spec(
    requires old(io).stdio().contains_pair(owner.slot,owner.descriptor@),
    ensures final(io).stdio() == old(io).stdio().remove(owner.slot),
        final(io).pipe_history() == old(io).pipe_history(),
)]
fn close_holder<K: Linux>(io: &mut K, owner: Holder) {
    // Same OwnedFd destructor as the captured ChildStdin handle.
    include!(concat!(env!("NATIVE_PIPES"), "/holder-drop.rs"))
}

#[verus_spec(r =>
    requires slot < 3, occupied(old(io).stdio(),slot),
    ensures final(io).pipe_history() == old(io).pipe_history(), match r {
        Ok(Some(owner)) => owner.slot == slot && owner.descriptor@.close_on_exec
            && !old(io).stdio().contains_key(slot)
            && final(io).stdio() == old(io).stdio().insert(slot,owner.descriptor@),
        Ok(None) => old(io).stdio().contains_key(slot) && final(io).stdio() == old(io).stdio(),
        Err(_) => final(io).stdio() == old(io).stdio(),
    },
)]
pub(super) fn reserve<K: Linux>(io: &mut K, slot: u32) -> Result<Option<Holder>, K::Error> {
    include!(concat!(env!("NATIVE_PIPES"), "/reserve-stdio.rs"))
}

#[verus_spec(
    requires old(io).stdio().contains_pair(owner.slot,owner.descriptor@),
    ensures final(io).stdio() == old(io).stdio().remove(owner.slot),
        final(io).pipe_history() == old(io).pipe_history(),
)]
pub(super) fn release<K: Linux>(io: &mut K, owner: Holder) {
    include!(concat!(env!("NATIVE_PIPES"), "/release-stdio.rs"))
}
