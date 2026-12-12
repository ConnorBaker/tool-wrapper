//! Join returned overlay or startup failure to the native diagnostic receipt.

use crate::entry::LAUNCH_FAILED;
use crate::native_diagnostic::{self as diag, Error, Formatter, Linux};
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
{ include!(concat!(env!("NATIVE_DIAGNOSTIC"), "/protect.rs")) }

fn report_exec<K: Linux + Formatter>(io: &mut K, name: &[u8], program: &[u8], error: i32,
    Ghost(before): Ghost<K>) -> (receipt: WriteResult)
    requires diag::ready(old(io)), before.frame() == old(io).frame(),
        crate::native_invocation::same_activity(&before,old(io)),
        before.image().0 == old(io).image().0, before.installed() == old(io).installed(),
    ensures final(io).pipe_calls() == old(io).pipe_calls(), diag::stderr_after(&before,final(io)),
        diag::printed(&before,final(io),diag::message(K::spelling(),name@,Some(program@),Some(error)),receipt),
{
    let ghost guarded = *io;
    let receipt = diag::report_exec(io,name,program,error);
    proof { diag::through_guard(&before,&guarded,io,diag::message(K::spelling(),name@,Some(program@),Some(error)),receipt); }
    receipt
}

pub(super) fn exec_failure<K: Linux + Formatter>(io: &mut K, name: &[u8], program: &[u8], error: i32)
    -> (r: (i32, Option<WriteResult>))
    requires old(io).errno_state() == Errno::Read(error), old(io).installed() is None, old(io).image().1 != SIG_ERR,
    ensures r.0 == 127, final(io).frame().0 == old(io).frame().0,
        final(io).image().0 == old(io).image().0, final(io).installed() == old(io).installed(),
        guard_attempt(old(io),final(io),r.1 is Some),
        match r.1 {
            Some(receipt) => diag::stderr_after(old(io),final(io))
                && diag::printed(old(io),final(io),diag::message(K::spelling(),name@,Some(program@),Some(error)),receipt),
            None => final(io).image() == old(io).image() && final(io).frame() == old(io).frame(),
        },
{
    let mut report = None;
    let ghost before = *io;
    let code = include!(concat!(env!("NATIVE_DIAGNOSTIC"), "/overlay_exit.rs"));
    (code,report)
}

pub(super) fn startup_failure<K: Linux + Formatter>(io: &mut K, error: Option<i32>)
    -> (r: (u8, WriteResult))
    requires diag::ready(old(io)),
    ensures r.0 == 1, diag::stderr_after(old(io),final(io)), final(io).pipe_calls() == old(io).pipe_calls(),
        diag::printed(old(io),final(io),diag::message(K::spelling(),(b"tool")@,None,error),r.1),
{
    let name: &[u8] = include!(concat!(env!("NATIVE_DIAGNOSTIC"), "/startup_name.rs"));
    let receipt = diag::report_startup(io,name,error);
    (include!(concat!(env!("NATIVE_DIAGNOSTIC"), "/startup_exit.rs")),receipt)
}

} // verus!
