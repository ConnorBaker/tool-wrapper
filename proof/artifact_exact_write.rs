//! Refine the pinned Unix FileExt loop to the artifact's positioned-write law.

#[path = "artifact_pwrite.rs"]
pub(crate) mod pwrite;

use crate::file_bytes::{overwrite, positioned_write};
use crate::staged::{OpenFile, same_descriptor};
use crate::transfers::{self, libc};
use vstd::prelude::*;

verus! {

#[derive(Copy, Clone)]
pub(crate) enum Error {
    Os(i32),
    WriteZero,
    // The public editor may return an arbitrary error with an opaque payload.
    Other(u64),
}

pub(crate) struct Write { bytes: Seq<u8>, attempted: usize }
pub(crate) type Call = transfers::Call<Write, Error>;

spec fn suffix(start: u64, bytes: Seq<u8>) -> spec_fn(Write,int) -> Option<usize> {
    |buf: Write,at: int| if start <= at < start + bytes.len() && buf.bytes == bytes.skip(at-start) && buf.attempted <= buf.bytes.len() {
        Some(buf.attempted)
    } else { None }
}

// The acknowledged prefix is exact. Only an unacknowledged direct-I/O attempt
// may change part of the remaining requested bytes.
pub(crate) open spec fn written(before: Seq<u8>, after: Seq<u8>, at: u64, bytes: Seq<u8>, done: int, uncertain: nat) -> bool {
    &&& 0 <= done <= done + uncertain <= bytes.len()
    &&& at <= before.len()
    &&& uncertain > 0 ==> at + bytes.len() <= before.len()
    &&& after.len() == if at + done <= before.len() { before.len() as int } else { at + done }
    &&& forall|i:int| 0 <= i < after.len() && (i < at + done || at + done + uncertain <= i)
        ==> #[trigger] after[i] == if at <= i < at + done { bytes[i - at] } else { before[i] }
}

// Linux regular-file effect contract on the same non-append descriptor.
// The current offset and suffix describe the logical call. The adapter supplies
// the length of the actual attempted interval.
trait Writer: OpenFile + transfers::History {
    type Frame;
    spec fn write_frame(&self) -> Self::Frame;
    spec fn calls(&self) -> Seq<Call>;
    spec fn buffered(&self) -> bool;
    // The returning FileExt::write_all_at boundary supplies one trace.
    fn write_all_at(&mut self, bytes: &[u8], start: u64) -> (r: Result<(), Error>)
        requires start + bytes.len() <= u64::MAX, start <= old(self).bytes().len(),
            !old(self).buffered() ==> start + bytes.len() <= old(self).bytes().len(),
        ensures final(self).follows(old(self)), same_descriptor(old(self), final(self)),
            final(self).write_frame()==old(self).write_frame(),
            final(self).buffered()==old(self).buffered(),
            old(self).calls().is_prefix_of(final(self).calls()),
            write_receipt((old(self).bytes(),final(self).bytes()),start,bytes@,
                (old(self).calls().len(),final(self).calls()),old(self).buffered(),r);
}

spec fn cursor(prior: nat, calls: Seq<Call>, start:u64, bytes:Seq<u8>, r:Result<(),Error>) -> Option<int> {
    match transfers::cursor(start as int,prior,calls,suffix(start,bytes),Error::Os(libc::EINTR),Error::WriteZero,r) {
        Some(at) => Some(at-start),
        None => None,
    }
}

spec fn stop<W: Writer>(before:&W,after:&W,start:u64,bytes:Seq<u8>,r:Result<(),Error>) -> Option<int> {
    cursor(before.calls().len(),after.calls(),start,bytes,r)
}

spec fn unknown(calls: Seq<Call>, buffered: bool, r:Result<(),Error>) -> nat {
    if r matches Err(Error::Os(_)) && !buffered { calls.last().buf.attempted as nat } else { 0 }
}

spec fn uncertain<W: Writer>(writer: &W, r: Result<(), Error>) -> nat {
    unknown(writer.calls(),writer.buffered(),r)
}

// The acknowledged prefix and the physical extent of a failed direct-I/O
// attempt determine all bytes observable outside that attempt.
pub(crate) closed spec fn write_receipt(images:(Seq<u8>,Seq<u8>),start:u64,bytes:Seq<u8>,trace:(nat,Seq<Call>),
    buffered:bool,r:Result<(),Error>) -> bool {
    &&& r == Err(Error::WriteZero) ==> trace.1.last().reply == Ok(0)
    &&& r matches Err(e) ==> !(e is Other)
    &&& cursor(trace.0,trace.1,start,bytes,r) matches Some(done)
    &&& r is Ok ==> done == bytes.len()
    &&& written(images.0,images.1,start,bytes,done,unknown(trace.1,buffered,r))
}

spec fn completed<W: Writer>(before: &W, after: &W, start: u64, bytes: Seq<u8>, r: Result<(), Error>) -> bool {
    &&& before.calls().is_prefix_of(after.calls())
    &&& after.follows(before)
    &&& before.write_frame() == after.write_frame()
    &&& after.buffered() == before.buffered() && same_descriptor(before, after)
    &&& write_receipt((before.bytes(),after.bytes()),start,bytes,(before.calls().len(),after.calls()),before.buffered(),r)
}

fn all<W: Writer>(writer: &mut W, bytes: &[u8], start: u64) -> (r: Result<(), Error>)
    requires start + bytes.len() <= u64::MAX, start + bytes.len() <= old(writer).bytes().len(),
    ensures completed(old(writer), final(writer), start, bytes@, r),
        positioned_write(old(writer).bytes(), start, bytes@, final(writer).bytes(), old(writer).buffered(), r),
{
    let ghost before = *writer;
    let r = writer.write_all_at(bytes,start);
    proof {
        assert forall|i:int| 0 <= i < before.bytes().len() && (i < start || start + bytes.len() <= i)
            implies #[trigger] writer.bytes()[i] == before.bytes()[i] by {}
        let count = stop(&before,writer,start,bytes@,r)->Some_0;
        if uncertain(writer,r) == 0 {
            assert(writer.bytes() =~= overwrite(before.bytes(),start as int,bytes@.take(count)));
        }
        if r is Ok {
            assert(bytes@.take(count) =~= bytes@);
        } else if before.buffered() {
            assert(exists|n:int| 0 <= n <= bytes.len() &&
                writer.bytes() == #[trigger] overwrite(before.bytes(), start as int, bytes@.take(n)));
        }
    }
    r
}

fn fill<W: Writer>(writer: &mut W, bytes: &[u8]) -> (r: Result<(), Error>)
    requires old(writer).bytes().len() == 0, old(writer).buffered(),
    ensures completed(old(writer), final(writer), 0, bytes@, r),
        r is Ok ==> final(writer).bytes() == bytes@,
        r is Err ==> final(writer).bytes() == bytes@.take(final(writer).bytes().len() as int),
{
    let ghost before = *writer;
    let r = writer.write_all_at(bytes,0);
    proof {
        let done = stop(&before, writer, 0, bytes@, r)->Some_0;
        assert(writer.bytes() =~= bytes@.take(done));
        if r is Ok { assert(bytes@.take(done) =~= bytes@); }
    }
    r
}

}
