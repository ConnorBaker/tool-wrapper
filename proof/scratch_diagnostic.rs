//! Route the scratch destructor's returning diagnostic through its parent's stderr.

use crate::cleanup::ScratchRelease;
use crate::diagnostic_exit::WriteResult;
use crate::exec_runtime::copy_word;
use crate::native_diagnostic as diag;
use crate::native_pipes::native_parent::{StderrActor, stderr_frame, stderr_message};
use crate::native_wait::Error;
use crate::public_exec::FormatError;
use crate::quoted_path as quote;
use vstd::prelude::*;

verus! {

pub(crate) trait Formatter: quote::Unicode + FormatError<Error> + Sized {
    // These are the original formatter fragments from Rust's escaping and
    // io::Error Display implementations. Their byte concatenation is visible
    // even when the underlying stderr writer accepts only a prefix.
    fn byte_fragments(&self, bytes:&[u8]) -> (parts:Vec<Vec<u8>>)
        ensures diag::joined(parts@) == bytes@;
    fn valid_fragments(&self, valid:&str) -> (parts:Vec<Vec<u8>>)
        ensures diag::joined(parts@) == quote::escaped::<Self>(valid@);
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

struct Fragments<'a,F> { formatter:&'a F, parts:Vec<Vec<u8>> }

impl<F:Formatter> quote::Writer<F> for Fragments<'_,F> {
    type Error = ();
    closed spec fn accepted(&self) -> Seq<u8> { diag::joined(self.parts@) }
    closed spec fn failure(&self) -> Option<()> { None }

    fn bytes(&mut self, bytes:&[u8]) -> Result<(),()> {
        let next = self.formatter.byte_fragments(bytes);
        append(&mut self.parts,next);
        Ok(())
    }

    fn valid(&mut self, valid:&str) -> Result<(),()> {
        let next = self.formatter.valid_fragments(valid);
        append(&mut self.parts,next);
        Ok(())
    }
}

pub(crate) open spec fn message<F:Formatter>(path:Seq<u8>, errno:i32) -> Seq<u8> {
    b"tool wrapper: cannot remove "@ + quote::spelling::<F>(path) + b": "@
        + F::display(Error::Os(errno)) + b"\n"@
}

fn write_warning<K:StderrActor>(actor:&mut K, path:&[u8], errno:&i32) -> (r:WriteResult)
    where K::Stderr: Formatter,
    ensures stderr_frame(old(actor),final(actor)),
        stderr_message(old(actor),final(actor),message::<K::Stderr>(path@,*errno),r),
{
    let io = actor.stderr_mut();
    let (prefix,suffix):(&[u8],&[u8]) = include!(concat!(env!("NATIVE_DIAGNOSTIC"),"/scratch-warning-text.rs"));
    let mut writer = Fragments { formatter:&*io, parts:Vec::new() };
    proof { diag::joined_empty(); }
    push(&mut writer.parts,prefix);
    assert(diag::joined(writer.parts@) =~= prefix@);
    let result = quote::quoted_path(&mut writer,&*io,path);
    assert(result is Ok);
    assert(diag::joined(writer.parts@) == prefix@ + quote::spelling::<K::Stderr>(path@));
    push(&mut writer.parts,suffix);
    let parts = io.error_fragments(&Error::Os(*errno));
    append(&mut writer.parts,parts);
    push(&mut writer.parts,b"\n");
    let Fragments { parts, .. } = writer;
    assert(diag::joined(parts@) =~= message::<K::Stderr>(path@,*errno));
    diag::write_fragments(io,parts.as_slice())
}

pub(crate) open spec fn warned<K:StderrActor>(before:&K,after:&K,path:Seq<u8>,
    report:Option<ScratchRelease<i32>>,reply:Option<WriteResult>) -> bool
    where K::Stderr: Formatter,
{
    match report {
        Some(ScratchRelease::RemovalFailed(errno)) => reply matches Some(written)
            && stderr_frame(before,after)
            && stderr_message(before,after,message::<K::Stderr>(path,errno),written),
        _ => reply is None && *after == *before,
    }
}

pub(crate) fn after_cleanup<K:StderrActor>(actor:&mut K,path:&[u8],report:&Option<ScratchRelease<i32>>)
    -> (r:Option<WriteResult>)
    where K::Stderr: Formatter,
    ensures warned(old(actor),final(actor),path@,*report,r),
{
    include!(concat!(env!("NATIVE_DIAGNOSTIC"),"/scratch-warning.rs"))
}
}
