//! A terminating SIGPIPE and a returned diagnostic have distinct write histories.

use crate::native_diagnostic::{self as diag, Error, Linux};
use vstd::prelude::*;

verus! {

pub(super) type WriteResult = Result<(), Error>;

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

} // verus!
