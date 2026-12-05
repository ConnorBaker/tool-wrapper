//! The shipping Unix FileExt loop and its fresh-Vec wrapper.
pub(super) use crate::metadata_cache::history::ReadFailure as Error;
use vstd::prelude::*;

// Linux aarch64 and x86_64 share this UAPI value.
pub(super) mod libc {
    pub(crate) const EINTR: i32 = 4;
}

mod io {
    pub(super) use super::Error;
}

verus! {

impl Error {
    const READ_EXACT_EOF: Self = Self::UnexpectedEof;

    fn is_interrupted(&self) -> (retry: bool)
        ensures retry == (*self == Error::Os(libc::EINTR)),
    {
        match *self {
            Self::Os(errno) => { include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/interrupted.rs")) }
            _ => false,
        }
    }
}

#[derive(Copy, Clone)]
pub(super) struct Call { pub(super) at: u64, pub(super) len: usize, pub(super) reply: Result<usize, Error> }

pub(super) open spec fn requested(call: Call, at: int, end: int) -> bool {
    at < end && call.at == at && call.len == end - at
}

// A trace of retries and positive short reads identifies the next file byte.
pub(super) open spec fn progress(start: int, end: int, prior: nat, trace: Seq<Call>) -> Option<int>
    decreases trace.len(),
{
    if trace.len() <= prior { Some(start) } else {
        match progress(start, end, prior, trace.drop_last()) {
            Some(at) if requested(trace.last(), at, end) => match trace.last().reply {
                Ok(n) if 0 < n <= trace.last().len => Some(at + n),
                Err(Error::Os(libc::EINTR)) => Some(at),
                _ => None,
            },
            _ => None,
        }
    }
}

pub(super) open spec fn ended(start: int, end: int, prior: nat, trace: Seq<Call>, result: Result<(), Error>) -> bool {
    match result {
        Ok(()) => progress(start, end, prior, trace) == Some(end),
        Err(error) => trace.len() > prior && match progress(start, end, prior, trace.drop_last()) {
            Some(at) => requested(trace.last(), at, end) && match trace.last().reply {
                Ok(0) => error == Error::UnexpectedEof,
                Err(e) => e == error && e != Error::Os(libc::EINTR),
                _ => false,
            },
            None => false,
        },
    }
}

pub(super) open spec fn error_prefix(
    start: int, end: int, prior: nat, trace: Seq<Call>, image: Seq<u8>, out: Seq<u8>,
) -> bool {
    match progress(start, end, prior, trace.drop_last()) {
        Some(at) => out.take(at - start) == image.subrange(start, at),
        None => false,
    }
}

// Kernel boundary of the pinned pread64 adapter. Its cap may produce a short
// read. Successful bytes belong to one stable image. An error leaves the
// current syscall's destination unspecified.
pub(super) trait Reader {
    spec fn image(&self) -> Seq<u8>;
    spec fn calls(&self) -> Seq<Call>;
    fn read_at(&mut self, buf: &mut [u8], off: u64) -> (r: Result<usize, Error>)
        ensures final(self).image() == old(self).image(),
            final(self).calls() == old(self).calls().push(Call { at: off, len: old(buf).len(), reply: r }),
            final(self).calls().drop_last() == old(self).calls(),
            final(buf).len() == old(buf).len(),
            match r {
                Ok(n) => n <= old(buf).len() && (n > 0 ==> off <= i64::MAX && off + n <= old(self).image().len()) &&
                    final(buf)@.take(n as int) == old(self).image().subrange(off as int, off + n),
                Err(e) => e is Os,
            };
}

// Infinite EINTR need never return. Every returned result has a finite trace.
#[verifier::loop_isolation(false)]
#[verifier::exec_allows_no_decreases_clause]
fn exact<R: Reader>(reader: &mut R, out: &mut [u8], start: u64) -> (r: Result<(), Error>)
    requires start + old(out).len() <= u64::MAX, start + old(out).len() <= old(reader).image().len(),
    ensures final(reader).image() == old(reader).image(), old(reader).calls().is_prefix_of(final(reader).calls()),
        r is Err ==> error_prefix(start as int, start + old(out).len(), old(reader).calls().len(), final(reader).calls(), old(reader).image(), final(out)@),
        ended(start as int, start + old(out).len(), old(reader).calls().len(), final(reader).calls(), r),
        r is Ok ==> final(out)@ == old(reader).image().subrange(start as int, start + old(out).len()),
{
    let size = out.len();
    let ghost image = reader.image();
    let ghost before = reader.calls();
    let mut buf = out;
    let mut offset = start;
    #[verifier::allow_complex_invariants]
    while include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/remaining.rs"))
        invariant_except_break progress(start as int, start + size, before.len(), reader.calls()) == Some(offset as int),
        invariant reader.image() == image, before.is_prefix_of(reader.calls()),
            start <= offset, offset + buf.len() == start + size <= u64::MAX, start + size <= image.len(),
            final(out)@ == image.subrange(start as int, offset as int) + final(buf)@,
        ensures before.is_prefix_of(reader.calls()),
            if buf.len() == 0 {
                ended(start as int, start + size, before.len(), reader.calls(), Ok(())) &&
                final(out)@ == image.subrange(start as int, start + size)
            } else {
                ended(start as int, start + size, before.len(), reader.calls(), Err(Error::UnexpectedEof)) &&
                error_prefix(start as int, start + size, before.len(), reader.calls(), image, final(out)@)
            },
    {
        proof {
            assert(final(out)@.take(offset - start) == image.subrange(start as int, offset as int));
        }
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/attempt.rs"))
    }
    include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/finish.rs"))
}

// try_reserve_exact preserves vector contents. On success its physical
// capacity permits the immediately following resize; Vec capacity, allocator
// internals and process-wide allocation failure are outside Verus's Vec view.
pub(super) trait Allocator {
    type Failure;
    fn try_reserve_exact(&mut self, bytes: &mut Vec<u8>, count: usize) -> (r: Result<(), Self::Failure>)
        ensures final(bytes)@ == old(bytes)@;
}

fn alloc_error<T>(_: T) -> (e: Error) ensures e == Error::Allocation { Error::Allocation }
fn address_error<T>(_: T) -> (e: Error) ensures e == Error::AddressRange { Error::AddressRange }

fn reserve_bytes<A: Allocator>(allocator: &mut A, count: usize) -> (r: Result<Vec<u8>, Error>)
    ensures match r {Ok(bytes) => bytes.len() == 0, Err(e) => e == Error::Allocation},
{ include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/reserve.rs")) }

pub(super) open spec fn read_result(
    image: Seq<u8>, before: Seq<Call>, after: Seq<Call>, offset: u64, count: u64, r: Result<Vec<u8>, Error>,
) -> bool {
    before.is_prefix_of(after) && match r {
        Ok(bytes) => bytes@ == image.subrange(offset as int, offset + count) &&
            ended(offset as int, offset + count, before.len(), after, Ok(())),
        Err(e) => ((e == Error::AddressRange || e == Error::Allocation) && after == before)
            || ended(offset as int, offset + count, before.len(), after, Err(e)),
    }
}

pub(super) fn read_file<R: Reader, A: Allocator>(file: &mut R, allocator: &mut A, offset: u64, count: u64)
    -> (r: Result<Vec<u8>, Error>)
    requires offset + count <= u64::MAX, offset + count <= old(file).image().len(),
    ensures final(file).image() == old(file).image(),
        read_result(old(file).image(), old(file).calls(), final(file).calls(), offset, count, r),
{ include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/read_file.rs")) }

// Give the cache a one-shot positioned reader. Its observation tokens enter
// the callback only on a miss. Each result has the native call history above.
pub(super) fn loader<R: Reader, A: Allocator>(file: R, allocator: A)
    -> (f: impl FnOnce(u64, u64) -> Result<Vec<u8>, Error>)
    ensures
        forall|at:u64, n:u64| at + n <= u64::MAX && at + n <= file.image().len() ==>
            crate::metadata_cache::positioned(f, file.image(), at, n),
        forall|at:u64, n:u64, r:Result<Vec<u8>,Error>| #[trigger] f.ensures((at,n),r) ==>
            exists|after:Seq<Call>| read_result(file.image(), file.calls(), after, at, n, r),
{
    let ghost image = file.image();
    let ghost before = file.calls();
    move |at:u64, n:u64| -> (r:Result<Vec<u8>,Error>)
        requires at + n <= u64::MAX, at + n <= image.len(),
        ensures r matches Ok(bytes) ==> bytes@ == image.subrange(at as int, at + n),
            exists|after:Seq<Call>| read_result(image, before, after, at, n, r),
    {
        let mut file = file;
        let mut allocator = allocator;
        let reply = read_file(&mut file, &mut allocator, at, n);
        proof { assert(read_result(image, before, file.calls(), at, n, reply)); }
        reply
    }
}


}
