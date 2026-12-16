//! Returning close of a single owned descriptor.

use crate::native_commit::{self, Call};
use crate::native_direct_output::close_call;
use crate::native_directory::{Physical, has_slot};
use crate::native_fcntl::Target;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn observed_close<I:Physical + ?Sized>(before:&I, after:&I, call:Call, raw:i64)->bool {
    &&& call is Close
    &&& after.history()==before.history().push((call,native_commit::unit_word(raw)))
    &&& native_commit::carrying_close(before,after,call->Close_1,native_commit::unit_word(raw))
    &&& native_commit::current_slots(after)==after.slots()
}

pub(crate) trait FileClose: Physical {

    // File drop attempts one close of the live owner and discards the reply.
    // On Linux the slot is consumed even when close reports EINTR.
    fn drop_file(&mut self, target:Target, fd:i32) -> (raw:i64)
        requires has_slot(old(self).slots(),fd), old(self).returning_context(),
        ensures -4095 <= raw <= 0,
            observed_close(old(self),final(self),close_call(target.abi(),fd),raw),
            final(self).slots() == old(self).slots().remove(fd as u32),
            final(self).allocations() == old(self).allocations(),
            final(self).frame() == old(self).frame(),
            final(self).returning_context();
}

} // verus!
