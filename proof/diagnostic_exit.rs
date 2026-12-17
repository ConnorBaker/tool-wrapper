//! Guard a returning overlay diagnostic against SIGPIPE.

use crate::native_diagnostic::{self as diag, Error, Linux};
use crate::native_invocation::{Errno, guard_attempt, ignore_sigpipe, libc::SIG_ERR};
use vstd::prelude::*;

verus! {

pub(super) type WriteResult = (Result<(), Error>, Ghost<bool>);

// The cut records the kernel's accepted count or normalized EPIPE.
// It has no returned libc result or errno read.
pub(super) open spec fn pipe_end<K:Linux>(before:&K,call:diag::Call) -> bool {
    &&& diag::returning_ready(before) && diag::terminates_on_pipe(before)
    &&& diag::sink(call,before.image(),2) && call.broken_pipe
    &&& 0 < call.count <= call.offered.len()
    &&& call.raw < call.count
}

pub(super) proof fn pipe_end_excludes_return<K:Linux>(before:&K,call:diag::Call,claimed:&K)
    requires pipe_end(before,call), claimed.frame().1 == before.frame().1.push(call),
    ensures !diag::stderr_returned(before,claimed),
{
    assert(claimed.frame().1[before.frame().1.len() as int] == call);
}

pub(super) fn protect<K: Linux>(io: &mut K) -> (protected: bool)
    requires !(old(io).errno_state() is Pending), old(io).installed() is None, old(io).image().1 != SIG_ERR,
    ensures final(io).frame() == old(io).frame(), final(io).installed() == old(io).installed(),
        final(io).image().0 == old(io).image().0,
        guard_attempt(old(io),final(io),protected),
        protected ==> diag::ready(final(io)),
        !protected ==> final(io).image() == old(io).image(),
{ ignore_sigpipe(io).is_ok() }

} // verus!
