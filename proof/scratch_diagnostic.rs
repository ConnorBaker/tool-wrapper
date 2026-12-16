//! Route the scratch destructor's returning diagnostic through its parent's stderr.

use crate::cleanup::ScratchRelease;
use crate::diagnostic_exit::WriteResult;
use crate::exec_runtime::copy_word;
use crate::native_diagnostic as diag;
use crate::native_wait::Error;
use crate::public_exec::FormatError;
use crate::quoted_path as quote;
use vstd::prelude::*;

verus! {

pub(crate) trait Formatter: quote::Unicode + FormatError<Error> + Sized {
    // These are the original formatter fragments from Rust's escaping and
    // io::Error Display implementations. Their byte concatenation is visible
    // even when the underlying stderr writer accepts only a prefix.
    fn path_fragments(&self, path:&[u8]) -> (parts:Vec<Vec<u8>>)
        ensures diag::joined(parts@) == quote::spelling::<Self>(path@);
    fn error_fragments(&self, error:&Error) -> (parts:Vec<Vec<u8>>)
        ensures diag::joined(parts@) == Self::display(*error);
}

fn push(parts:&mut Vec<Vec<u8>>, bytes:&[u8])
    ensures diag::joined(final(parts)@) == diag::joined(old(parts)@)+bytes@,
{
    let piece = copy_word(bytes);
    let ghost prior = parts@;
    let ghost fragment = piece;
    proof { diag::joined_one(fragment); diag::joined_concat(prior,seq![fragment]); }
    parts.push(piece);
    assert(parts@ =~= prior+seq![fragment]);
}

fn append(parts:&mut Vec<Vec<u8>>, mut next:Vec<Vec<u8>>)
    ensures diag::joined(final(parts)@) == diag::joined(old(parts)@)+diag::joined(next@),
{
    proof { diag::joined_concat(parts@,next@); }
    parts.append(&mut next);
}

pub(crate) open spec fn message<F:Formatter>(path:Seq<u8>, errno:i32) -> Seq<u8> {
    b"tool wrapper: cannot remove "@ + quote::spelling::<F>(path) + b": "@
        + F::display(Error::Os(errno)) + b"\n"@
}

fn write_warning<K:diag::Actor>(actor:&mut K, path:&[u8], errno:&i32) -> (r:WriteResult)
    where K::Stderr: Formatter,
    ensures diag::actor_frame(old(actor),final(actor)),
        diag::actor_message(old(actor),final(actor),message::<K::Stderr>(path@,*errno),r),
{
    let io = actor.stderr_mut();
    let mut parts = Vec::new();
    proof { diag::joined_empty(); }
    push(&mut parts,b"tool wrapper: cannot remove ");
    append(&mut parts,io.path_fragments(path));
    push(&mut parts,b": ");
    append(&mut parts,io.error_fragments(&Error::Os(*errno)));
    push(&mut parts,b"\n");
    assert(diag::joined(parts@) =~= message::<K::Stderr>(path@,*errno));
    diag::write_fragments(io,parts.as_slice())
}

pub(crate) open spec fn warned<K:diag::Actor>(before:&K,after:&K,path:Seq<u8>,
    report:Option<ScratchRelease<i32>>,reply:Option<WriteResult>) -> bool
    where K::Stderr: Formatter,
{
    match report {
        Some(ScratchRelease::RemovalFailed(errno)) => reply matches Some(written)
            && diag::actor_frame(before,after)
            && diag::actor_message(before,after,message::<K::Stderr>(path,errno),written),
        _ => reply is None && *after == *before,
    }
}

pub(crate) fn after_cleanup<K:diag::Actor>(actor:&mut K,path:&[u8],report:&Option<ScratchRelease<i32>>)
    -> (r:Option<WriteResult>)
    where K::Stderr: Formatter,
    ensures warned(old(actor),final(actor),path@,*report,r),
{
    let errno = crate::cleanup::removal_error(report)?;
    Some(write_warning(actor,path,errno))
}
}
