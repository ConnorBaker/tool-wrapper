//! The shipping Unix FileExt loop and its fresh-Vec wrapper.
#[path = "elf_pread.rs"]
pub(super) mod pread;

use crate::metadata_cache::{self as cache, CacheState, Slot};
use crate::transfers::{self, libc};
pub(super) use cache::history::ReadFailure as Error;
use vstd::iset::ISet;
use vstd::prelude::*;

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

pub(super) type Call = transfers::Call<usize, Error>;

pub(super) open spec fn read_cursor(start: int, end: int, prior: nat, trace: Seq<Call>, result: Result<(), Error>) -> Option<int> {
    transfers::cursor(start,prior,trace,
        |len: usize,at: int| if at < end && len == end - at { Some(len) } else { None },
        Error::Os(libc::EINTR),Error::UnexpectedEof,result)
}

pub(super) open spec fn ended(start: int, end: int, prior: nat, trace: Seq<Call>, result: Result<(), Error>) -> bool {
    let last = read_cursor(start,end,prior,trace,result);
    if result is Ok { last == Some(end) } else { last is Some }
}

pub(super) open spec fn error_prefix(
    start: int, end: int, prior: nat, trace: Seq<Call>, image: Seq<u8>, out: Seq<u8>,
) -> bool {
    match read_cursor(start,end,prior,trace.drop_last(),Ok(())) {
        Some(at) => out.take(at - start) == image.subrange(start, at),
        None => false,
    }
}

// One logical positioned read. The pinned Unix adapter implements this contract
// over a stable descriptor image and raw syscall outcomes in the pread module.
pub(super) trait Reader {
    spec fn image(&self) -> Seq<u8>;
    spec fn calls(&self) -> Seq<Call>;
    open spec fn permitted_calls(&self) -> ISet<Seq<Call>> { ISet::full() }
    fn read_at(&mut self, buf: &mut [u8], off: u64) -> (r: Result<usize, Error>)
        ensures final(self).permitted_calls() == old(self).permitted_calls(),
            final(self).permitted_calls().contains(final(self).calls()), final(self).image() == old(self).image(),
            final(self).calls() == old(self).calls().push(Call { at: off, buf: old(buf).len(), reply: r }),
            final(self).calls().drop_last() == old(self).calls(),
            final(buf).len() == old(buf).len(),
            match r {
                Ok(n) => n <= old(buf).len() && (n > 0 ==> off <= i64::MAX && off + n <= old(self).image().len() &&
                    final(buf)@.take(n as int) == old(self).image().subrange(off as int, off + n)),
                Err(e) => e is Os,
            };
}

// Infinite EINTR need never return. Every returned result has a finite trace.
#[verifier::loop_isolation(false)]
#[verifier::exec_allows_no_decreases_clause]
fn exact<R: Reader>(reader: &mut R, out: &mut [u8], start: u64) -> (r: Result<(), Error>)
    requires old(reader).permitted_calls().contains(old(reader).calls()), start + old(out).len() <= u64::MAX, start + old(out).len() <= old(reader).image().len(),
    ensures final(reader).permitted_calls() == old(reader).permitted_calls(),
        final(reader).permitted_calls().contains(final(reader).calls()),
        r matches Err(e) ==> e is Os || e == Error::UnexpectedEof,
        final(reader).image() == old(reader).image(), old(reader).calls().is_prefix_of(final(reader).calls()),
        r is Err ==> error_prefix(start as int, start + old(out).len(), old(reader).calls().len(), final(reader).calls(), old(reader).image(), final(out)@),
        ended(start as int, start + old(out).len(), old(reader).calls().len(), final(reader).calls(), r),
        r is Ok ==> final(out)@ == old(reader).image().subrange(start as int, start + old(out).len()),
{
    let size = out.len();
    let ghost image = reader.image();
    let ghost before = reader.calls();
    let ghost permitted = reader.permitted_calls();
    let mut buf = out;
    let mut offset = start;
    #[verifier::allow_complex_invariants]
    while include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/remaining.rs"))
        invariant_except_break read_cursor(start as int, start + size, before.len(), reader.calls(), Ok(())) == Some(offset as int),
        invariant reader.permitted_calls() == permitted, permitted.contains(reader.calls()),
            reader.image() == image, before.is_prefix_of(reader.calls()),
            start <= offset, offset + buf.len() == start + size <= u64::MAX, start + size <= image.len(),
            final(out)@ == image.subrange(start as int, offset as int) + final(buf)@,
        ensures reader.permitted_calls() == permitted, permitted.contains(reader.calls()),
            before.is_prefix_of(reader.calls()),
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
    spec fn reservations(&self) -> Seq<(usize,bool)>;
    open spec fn permitted_reservations(&self) -> ISet<Seq<(usize,bool)>> { ISet::full() }
    fn try_reserve_exact(&mut self, bytes: &mut Vec<u8>, count: usize) -> (r: Result<(), Self::Failure>)
        ensures final(bytes)@ == old(bytes)@,
            final(self).reservations() == old(self).reservations().push((count, r.is_ok())),
            final(self).permitted_reservations() == old(self).permitted_reservations(),
            final(self).permitted_reservations().contains(final(self).reservations());
}

fn alloc_error<T>(_: T) -> (e: Error) ensures e == Error::Allocation { Error::Allocation }
fn address_error<T>(_: T) -> (e: Error) ensures e == Error::AddressRange { Error::AddressRange }

fn reserve_bytes<A: Allocator>(allocator: &mut A, count: usize) -> (r: Result<Vec<u8>, Error>)
    ensures final(allocator).reservations() == old(allocator).reservations().push((count, r.is_ok())),
        final(allocator).permitted_reservations() == old(allocator).permitted_reservations(),
        final(allocator).permitted_reservations().contains(final(allocator).reservations()),
        match r {Ok(bytes) => bytes.len() == 0, Err(e) => e == Error::Allocation},
{ include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/reserve.rs")) }

pub(super) open spec fn failure<T>(r: Result<T, Error>) -> Option<Error> {
    match r { Ok(_) => None, Err(e) => Some(e) }
}

pub(super) open spec fn compatible<R: Reader, A: Allocator>(file:R, allocator:A) -> bool {
    file.permitted_calls().contains(file.calls()) &&
        allocator.permitted_reservations().contains(allocator.reservations())
}

pub(super) open spec fn exact_effect<R:Reader,A:Allocator>(
    entry:(R,A), exit:(R,A), request:(u64,u64), error:Option<Error>,
) -> bool {
    let (before,initial) = entry;
    let (after,final_alloc) = exit;
    let (at,n) = request;
    &&& after.image() == before.image()
    &&& after.permitted_calls() == before.permitted_calls()
    &&& final_alloc.permitted_reservations() == initial.permitted_reservations()
    &&& compatible(after,final_alloc)
    &&& (error == Some(Error::AddressRange)) == (n as int > usize::MAX)
    &&& before.calls().is_prefix_of(after.calls())
    &&& match error {
        Some(Error::AddressRange | Error::Allocation) => after.calls() == before.calls(),
        _ => ended(at as int,at+n,before.calls().len(),after.calls(),match error { Some(e) => Err(e), None => Ok(()) }),
    }
    &&& final_alloc.reservations() == if error == Some(Error::AddressRange) {
        initial.reservations()
    } else {
        initial.reservations().push((n as usize, error != Some(Error::Allocation)))
    }
}

pub(super) fn read_file<R: Reader, A: Allocator>(file: &mut R, allocator: &mut A, offset: u64, count: u64)
    -> (r: Result<Vec<u8>, Error>)
    requires compatible(*old(file),*old(allocator)), offset + count <= u64::MAX, offset + count <= old(file).image().len(),
    ensures exact_effect((*old(file),*old(allocator)),(*final(file),*final(allocator)),(offset,count),failure(r)),
        r matches Ok(bytes) ==> bytes@ == old(file).image().subrange(offset as int, offset + count),
{ include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/read_file.rs")) }

pub(super) fn cached<'a, C: Slot, R: Reader, A: Allocator>(
    io: &mut (R, A), slots: &'a [C], size: u64, at: u64, n: u64,
    pending: &mut Option<Error>, state: &mut Tracked<CacheState>,
) -> (reply: Result<&'a [u8], ()>)
    requires compatible(old(io).0,old(io).1), size == old(io).0.image().len(),
        cache::owns(slots@,old(state)@@), cache::snapshot(old(io).0.image(),old(state)@@.blocks),
    ensures ({
        let before = old(state)@@;
        let after = final(state)@@;
        let image = old(io).0.image();
        let bounded = at + n <= size;
        let fetch = bounded && n > 0 && (*old(pending)) is None &&
            cache::needs_load(before,slots.len() as nat,at,n);
        &&& final(io).0.image() == image
        &&& final(io).0.permitted_calls() == old(io).0.permitted_calls()
        &&& final(io).1.permitted_reservations() == old(io).1.permitted_reservations()
        &&& compatible(final(io).0,final(io).1)
        &&& old(io).0.calls().is_prefix_of(final(io).0.calls())
        &&& old(io).1.reservations().is_prefix_of(final(io).1.reservations())
        &&& after.owner == before.owner && cache::owns(slots@,after) && cache::snapshot(image,after.blocks)
        &&& after.loads == if fetch { before.loads.push((at,n)) } else { before.loads }
        &&& reply matches Ok(part) ==> part.len() == n && crate::file_bytes::located(image,at as int,part@)
            && (n > 0 ==> cache::retained(before.blocks,after.blocks,at,n,part@))
        &&& if fetch {
            &&& exact_effect(*old(io),*final(io),(at,n),*final(pending))
            &&& match reply {
                Ok(part) => (*final(pending)) is None && after.blocks == before.blocks.push((at,part@)),
                Err(()) => after.blocks == before.blocks && (*final(pending)) is Some,
            }
        } else {
            &&& *final(io) == *old(io)
            &&& after.blocks == before.blocks && *final(pending) == *old(pending)
            &&& reply.is_ok() == (bounded && (n == 0 || ((*old(pending)) is None &&
                !cache::misses(before.blocks,before.blocks.len() as int,at,n))))
        }
    }),
{
    let ghost image = io.0.image();
    let load = |actual:&mut (R,A), p:u64, count:u64| -> (r:Result<Vec<u8>,Error>)
        requires compatible(old(actual).0,old(actual).1), p + count <= u64::MAX,
            p + count <= old(actual).0.image().len(),
        ensures exact_effect(*old(actual),*final(actual),(p,count),failure(r)),
            r matches Ok(bytes) ==> bytes@ == old(actual).0.image().subrange(p as int,p+count),
    { read_file(&mut actual.0,&mut actual.1,p,count) };
    cache::bytes_at(size,at,n,slots,pending,io,load,Ghost(image),state)
}

// An inhabited environment admits only successful preads (zero denotes EOF)
// and successful reservations. A nonempty in-bounds exact read must succeed.
struct OneByte { byte:u8, reads:Ghost<Seq<Call>>, allocations:Ghost<Seq<(usize,bool)>> }

spec fn clean_reads(s:Seq<Call>) -> bool {
    forall|i:int| 0<=i<s.len() ==> (#[trigger] s[i]).reply ==
        Ok(if s[i].at==0 && s[i].buf>0 { 1usize } else { 0usize })
}

spec fn clean_allocations(s:Seq<(usize,bool)>) -> bool {
    forall|i:int| 0<=i<s.len() ==> (#[trigger] s[i]).1
}

impl OneByte {
    #[verifier::type_invariant]
    spec fn clean(&self) -> bool { clean_reads(self.reads@) && clean_allocations(self.allocations@) }
}

impl Reader for OneByte {
    closed spec fn image(&self) -> Seq<u8> { seq![self.byte] }
    closed spec fn calls(&self) -> Seq<Call> { self.reads@ }
    closed spec fn permitted_calls(&self) -> ISet<Seq<Call>> { ISet::new(|s| clean_reads(s)) }

    fn read_at(&mut self, buf:&mut [u8], at:u64) -> Result<usize,Error> {
        proof { use_type_invariant(&*self); }
        let n=if at==0 && !buf.is_empty() {buf[0]=self.byte; 1} else {0};
        let ghost next=self.reads@.push(Call{at,buf:buf.len(),reply:Ok(n)});
        proof { assert(clean_reads(next)); }
        self.reads=Ghost(next);
        Ok(n)
    }
}

impl Allocator for OneByte {
    type Failure=();
    closed spec fn reservations(&self) -> Seq<(usize,bool)> {self.allocations@}
    closed spec fn permitted_reservations(&self)->ISet<Seq<(usize,bool)>> { ISet::new(|s|clean_allocations(s)) }

    fn try_reserve_exact(&mut self, _bytes: &mut Vec<u8>, count:usize) -> Result<(),()> {
        proof { use_type_invariant(&*self); }
        let ghost next=self.allocations@.push((count,true));
        proof { assert(clean_allocations(next)); }
        self.allocations=Ghost(next);
        Ok(())
    }
}

fn successful_read(byte: u8) {
    let mut file = OneByte { byte, reads:Ghost(Seq::empty()), allocations:Ghost(Seq::empty()) };
    let mut allocator = OneByte { byte, reads:Ghost(Seq::empty()), allocations:Ghost(Seq::empty()) };
    let ghost initial_file = file;
    let ghost initial_allocator = allocator;
    proof {
        assert forall|after:OneByte, final_allocator:OneByte, error:Option<Error>|
            #[trigger] exact_effect((initial_file,initial_allocator),(after,final_allocator),(0,1),error)
            implies error is None by {
            if let Some(e) = error {
                if e == Error::Allocation { assert(!final_allocator.reservations().last().1); }
                else if e != Error::AddressRange {
                    assert(ended(0,1,0,after.calls(),Err(e)));
                    let last = after.calls().last();
                    assert(last.at == 0 && last.buf == 1);
                    assert(last.reply == Ok(1usize));
                }
            }
        }
    }
    let result = read_file(&mut file, &mut allocator, 0, 1);
    assert(result matches Ok(bytes) && bytes@ == seq![byte]);
}

}
