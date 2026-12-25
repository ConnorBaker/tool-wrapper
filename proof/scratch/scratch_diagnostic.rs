//! Route the scratch destructor's returning diagnostic through its parent's stderr.

use crate::cleanup::ScratchRelease;
use crate::diagnostic::Line;
use crate::diagnostic_exit::WriteResult;
use crate::native_diagnostic::{self as diag, WriteLine};
use std::io::Error;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn message<K:diag::Actor>(path:Seq<u8>, error:Error) -> Seq<u8> {
    diag::line_text::<K::Stderr,_>(Line::Scratch(path,error))
}

pub(crate) open spec fn warned<K:diag::Actor>(before:&K,after:&K,path:Seq<u8>,
    report:Option<ScratchRelease>,reply:Option<WriteResult>) -> bool
{
    match report {
        Some(ScratchRelease::RemovalFailed(error)) => reply matches Some(written)
            && diag::actor_frame(before,after)
            && diag::actor_message(before,after,message::<K>(path,error),written),
        _ => reply is None && *after == *before,
    }
}

pub(crate) fn after_cleanup<K:diag::Actor>(actor:&mut K,path:&[u8],report:&Option<ScratchRelease>)
    -> (r:Option<WriteResult>)
    ensures warned(old(actor),final(actor),path@,*report,r),
{
    let error = crate::cleanup::removal_error(report)?;
    let io = actor.stderr_mut();
    Some(io.write_line(Line::Scratch(path,error)))
}
}
