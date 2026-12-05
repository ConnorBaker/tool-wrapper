//! Refine the pinned Unix FileExt loop to the artifact's positioned-write law.

#[path = "artifact_pwrite.rs"]
mod pwrite;

use crate::file_bytes::{overwrite, positioned_write};
use vstd::prelude::*;

mod io {
    pub(super) use super::Error;
}

mod libc {
    // Linux aarch64 and x86_64 share this UAPI value.
    pub(super) const EINTR: i32 = 4;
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

struct Call { at: u64, bytes: Seq<u8>, attempted: nat, reply: Result<usize, Error> }

spec fn requested(call: Call, start: u64, bytes: Seq<u8>, done: int) -> bool {
    0 <= done < bytes.len() && call.at == start + done && call.bytes == bytes.skip(done) && call.attempted <= call.bytes.len()
}

spec fn progress(start: u64, bytes: Seq<u8>, prior: nat, calls: Seq<Call>) -> Option<int>
    decreases calls.len(),
{
    if calls.len() <= prior { Some(0) } else {
        match progress(start, bytes, prior, calls.drop_last()) {
            Some(done) if requested(calls.last(), start, bytes, done) => match calls.last().reply {
                Ok(n) if 0 < n <= calls.last().attempted => Some(done + n),
                Err(Error::Os(libc::EINTR)) => Some(done),
                _ => None,
            },
            _ => None,
        }
    }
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
            final(self).calls().last().attempted <= buf.len(),
            final(self).calls() == old(self).calls().push(Call {
                at: off, bytes: buf@, attempted: final(self).calls().last().attempted, reply: r,
            }),
            final(self).calls().drop_last() == old(self).calls(),
            match r {
                Ok(n) => n <= final(self).calls().last().attempted &&
                    written(old(self).image(), final(self).image(), off, buf@, n as int, 0),
                Err(e) => e is Os && written(old(self).image(), final(self).image(), off, buf@, 0,
                    if old(self).buffered() || e == Error::Os(libc::EINTR) { 0 }
                    else { final(self).calls().last().attempted }),
            };
}

spec fn completed<W: Writer>(before: &W, after: &W, start: u64, bytes: Seq<u8>, r: Result<(), Error>) -> bool {
    let calls = after.calls();
    let prior = before.calls().len();
    &&& before.calls().is_prefix_of(calls)
    &&& after.buffered() == before.buffered()
    &&& match r {
        Ok(()) => progress(start, bytes, prior, calls) == Some(bytes.len() as int)
            && written(before.image(), after.image(), start, bytes, bytes.len() as int, 0),
        Err(error) => calls.len() > prior && match progress(start, bytes, prior, calls.drop_last()) {
            Some(done) => requested(calls.last(), start, bytes, done) && match calls.last().reply {
                Ok(0) => error == Error::WriteZero && written(before.image(), after.image(), start, bytes, done, 0),
                Err(e) => e == error && e is Os && e != Error::Os(libc::EINTR)
                    && written(before.image(), after.image(), start, bytes, done, if before.buffered() { 0 } else { calls.last().attempted }),
                _ => false,
            },
            None => false,
        },
    }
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
            progress(start, bytes@, before.calls().len(), writer.calls()) == Some(offset - start),
            written(before.image(), writer.image(), start, bytes@, offset - start, 0),
    {
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/write_attempt.rs"))
    }
    include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/write_finish.rs"))
}

proof fn footprint(before: Seq<u8>, after: Seq<u8>, at: u64, bytes: Seq<u8>, done: int, uncertain: nat)
    requires written(before, after, at, bytes, done, uncertain),
    ensures uncertain == 0 ==> after == overwrite(before, at as int, bytes.take(done)),
{
    if uncertain == 0 {
        assert(after =~= overwrite(before, at as int, bytes.take(done)));
    }
}

fn all<W: Writer>(writer: &mut W, bytes: &[u8], start: u64) -> (r: Result<(), Error>)
    requires start + bytes.len() <= u64::MAX, start + bytes.len() <= old(writer).image().len(),
    ensures completed(old(writer), final(writer), start, bytes@, r),
        positioned_write(old(writer).image(), start, bytes@, final(writer).image(), old(writer).buffered(), r),
{
    let ghost before = *writer;
    let r = write_loop(writer, bytes, start);
    proof {
        let count = if r is Ok { bytes.len() as int } else {
            progress(start, bytes@, before.calls().len(), writer.calls().drop_last())->Some_0
        };
        let uncertain = if r matches Err(Error::Os(_)) && !before.buffered() {
            writer.calls().last().attempted
        } else { 0 };
        footprint(before.image(), writer.image(), start, bytes@, count, uncertain);
        assert forall|i:int| 0 <= i < before.image().len() && (i < start || start + bytes.len() <= i)
            implies #[trigger] writer.image()[i] == before.image()[i] by {}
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
