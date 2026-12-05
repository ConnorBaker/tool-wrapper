//! Refine the pinned Unix FileExt loop to the artifact's positioned-write law.

#[path = "artifact_pwrite.rs"]
mod pwrite;

use crate::file_bytes::{overwrite, positioned_write};
use crate::transfers::{self, libc};
use vstd::prelude::*;

mod io {
    pub(super) use super::Error;
}

verus! {

#[derive(Copy, Clone)]
enum Error { Os(i32), WriteZero }

impl Error {
    const WRITE_ALL_EOF: Self = Self::WriteZero;

    fn is_interrupted(&self) -> (retry: bool)
        ensures retry == (*self == Error::Os(libc::EINTR)),
    {
        match *self {
            Self::Os(errno) => { include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/interrupted.rs")) }
            _ => false,
        }
    }
}

struct Write { bytes: Seq<u8>, attempted: usize }
type Call = transfers::Call<Write, Error>;

spec fn suffix(start: u64, bytes: Seq<u8>) -> spec_fn(Write,int) -> Option<usize> {
    |buf: Write,at: int| if start <= at < start + bytes.len() && buf.bytes == bytes.skip(at-start) && buf.attempted <= buf.bytes.len() {
        Some(buf.attempted)
    } else { None }
}

// The acknowledged prefix is exact. Only an unacknowledged direct-I/O attempt
// may change part of the remaining requested bytes.
spec fn written(before: Seq<u8>, after: Seq<u8>, at: u64, bytes: Seq<u8>, done: int, uncertain: nat) -> bool {
    &&& 0 <= done <= done + uncertain <= bytes.len()
    &&& at + bytes.len() <= before.len() == after.len()
    &&& forall|i:int| 0 <= i < before.len() && (i < at + done || at + done + uncertain <= i)
        ==> #[trigger] after[i] == if at <= i < at + done { bytes[i - at] } else { before[i] }
}

// Linux regular-file effect contract on the same non-append descriptor.
// The current offset and suffix describe the logical call. The adapter supplies
// the length of the actual attempted interval.
trait Writer {
    spec fn image(&self) -> Seq<u8>;
    spec fn calls(&self) -> Seq<Call>;
    spec fn buffered(&self) -> bool;

    fn write_at(&mut self, buf: &[u8], off: u64) -> (r: Result<usize, Error>)
        requires off + buf.len() <= old(self).image().len(),
        ensures final(self).buffered() == old(self).buffered(),
            final(self).calls().last().buf.attempted <= buf.len(),
            final(self).calls() == old(self).calls().push(Call {
                at: off, buf: Write { bytes: buf@, attempted: final(self).calls().last().buf.attempted }, reply: r,
            }),
            final(self).calls().drop_last() == old(self).calls(),
            match r {
                Ok(n) => n <= final(self).calls().last().buf.attempted &&
                    written(old(self).image(), final(self).image(), off, buf@, n as int, 0),
                Err(e) => e is Os && written(old(self).image(), final(self).image(), off, buf@, 0,
                    if old(self).buffered() || e == Error::Os(libc::EINTR) { 0 }
                    else { final(self).calls().last().buf.attempted as nat }),
            };
}

spec fn stop<W: Writer>(before: &W, after: &W, start: u64, bytes: Seq<u8>, r: Result<(), Error>) -> Option<int> {
    // Request offsets are absolute. The suffix law and the footprint use a relative count.
    let last = transfers::cursor(start as int,before.calls().len(),after.calls(),
        suffix(start,bytes),Error::Os(libc::EINTR),Error::WriteZero,r);
    match last { Some(at) => Some(at-start), None => None }
}

spec fn uncertain<W: Writer>(writer: &W, r: Result<(), Error>) -> nat {
    if r matches Err(Error::Os(_)) && !writer.buffered() { writer.calls().last().buf.attempted as nat } else { 0 }
}

spec fn completed<W: Writer>(before: &W, after: &W, start: u64, bytes: Seq<u8>, r: Result<(), Error>) -> bool {
    &&& before.calls().is_prefix_of(after.calls())
    &&& after.buffered() == before.buffered()
    &&& r == Err(Error::WriteZero) ==> after.calls().last().reply == Ok(0)
    &&& stop(before,after,start,bytes,r) matches Some(done)
    &&& r is Ok ==> done == bytes.len()
    &&& written(before.image(),after.image(),start,bytes,done,uncertain(after,r))
}

#[verifier::loop_isolation(false)]
#[verifier::exec_allows_no_decreases_clause]
fn write_loop<W: Writer>(writer: &mut W, bytes: &[u8], start: u64) -> (r: Result<(), Error>)
    requires start + bytes.len() <= u64::MAX, start + bytes.len() <= old(writer).image().len(),
    ensures completed(old(writer), final(writer), start, bytes@, r),
{
    let ghost before = *writer;
    let mut buf = bytes;
    let mut offset = start;
    while include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/write_remaining.rs"))
        invariant start <= offset, offset + buf.len() == start + bytes.len() <= u64::MAX,
            buf@ == bytes@.skip(offset - start),
            before.calls().is_prefix_of(writer.calls()), before.buffered() == writer.buffered(),
            stop(&before, writer, start, bytes@, Ok(())) == Some(offset - start),
            written(before.image(), writer.image(), start, bytes@, offset - start, 0),
    {
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/write_attempt.rs"))
    }
    include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/write_finish.rs"))
}

fn all<W: Writer>(writer: &mut W, bytes: &[u8], start: u64) -> (r: Result<(), Error>)
    requires start + bytes.len() <= u64::MAX, start + bytes.len() <= old(writer).image().len(),
    ensures completed(old(writer), final(writer), start, bytes@, r),
        positioned_write(old(writer).image(), start, bytes@, final(writer).image(), old(writer).buffered(), r),
{
    let ghost before = *writer;
    let r = write_loop(writer, bytes, start);
    proof {
        assert forall|i:int| 0 <= i < before.image().len() && (i < start || start + bytes.len() <= i)
            implies #[trigger] writer.image()[i] == before.image()[i] by {}
        let count = stop(&before,writer,start,bytes@,r)->Some_0;
        if uncertain(writer,r) == 0 {
            assert(writer.image() =~= overwrite(before.image(),start as int,bytes@.take(count)));
        }
        if r is Ok {
            assert(bytes@.take(count) =~= bytes@);
        } else if before.buffered() {
            assert(exists|n:int| 0 <= n <= bytes.len() &&
                writer.image() == #[trigger] overwrite(before.image(), start as int, bytes@.take(n)));
        }
    }
    r
}

}
