//! Positioned read and reservation laws for the artifact cache.
#[path = "elf_pread.rs"]
pub(super) mod pread;
use crate::metadata_cache::{self as cache, Placement};
use crate::owned_read;
use crate::transfers::{self, libc};
pub(super) use cache::history::ReadFailure as Error;
use vstd::iset::ISet;
use vstd::prelude::*;

verus! {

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

// FileExt returns either the requested stable range or an error. The trace
// preserves the identity of each attempt and the prefix written before error.
pub(super) trait Reader: transfers::History {
    spec fn image(&self) -> Seq<u8>;
    spec fn descriptor(&self) -> i32;
    type Frame;
    spec fn descriptor_frame(&self) -> Self::Frame;
    spec fn calls(&self) -> Seq<Call>;
    open spec fn permitted_calls(&self) -> ISet<Seq<Call>> { ISet::full() }

    fn read_exact_at(&mut self, out:&mut [u8], start:u64) -> (r:Result<(),Error>)
        requires old(self).permitted_calls().contains(old(self).calls()),
            start + old(out).len() <= u64::MAX, start + old(out).len() <= old(self).image().len(),
        ensures final(out).len()==old(out).len(), final(self).follows(old(self)),
            final(self).descriptor()==old(self).descriptor(),
            final(self).descriptor_frame()==old(self).descriptor_frame(),
            final(self).permitted_calls()==old(self).permitted_calls(),
            final(self).permitted_calls().contains(final(self).calls()),
            final(self).image()==old(self).image(), old(self).calls().is_prefix_of(final(self).calls()),
            read_receipt(start as int,old(self).calls().len(),final(self).calls(),old(self).image(),final(out)@,r);
}

pub(super) open spec fn read_receipt(start:int, prior:nat, trace:Seq<Call>, image:Seq<u8>,
    out:Seq<u8>, r:Result<(),Error>) -> bool {
    let end=start+out.len();
    &&& ended(start,end,prior,trace,r)
    &&& r matches Err(e) ==> (e is Os || e == Error::UnexpectedEof) &&
        error_prefix(start,end,prior,trace,image,out)
    &&& r is Ok ==> out == image.subrange(start,end)
}

pub(super) fn exact<R: Reader>(reader:&mut R,out:&mut [u8],start:u64) -> (r:Result<(),Error>)
    requires old(reader).permitted_calls().contains(old(reader).calls()),
        start + old(out).len() <= u64::MAX, start + old(out).len() <= old(reader).image().len(),
    ensures final(out).len()==old(out).len(), final(reader).follows(old(reader)),
        final(reader).descriptor()==old(reader).descriptor(),
        final(reader).descriptor_frame()==old(reader).descriptor_frame(),
        final(reader).permitted_calls()==old(reader).permitted_calls(),
        final(reader).permitted_calls().contains(final(reader).calls()),
        r matches Err(e) ==> e is Os || e == Error::UnexpectedEof,
        final(reader).image()==old(reader).image(), old(reader).calls().is_prefix_of(final(reader).calls()),
        r is Err ==> error_prefix(start as int,start+old(out).len(),old(reader).calls().len(),
            final(reader).calls(),old(reader).image(),final(out)@),
        ended(start as int,start+old(out).len(),old(reader).calls().len(),final(reader).calls(),r),
        r is Ok ==> final(out)@==old(reader).image().subrange(start as int,start+old(out).len()),
{
    reader.read_exact_at(out,start)
}

pub(super) type Reservation = (usize, Option<*const u8>);

// The retained cache observes the same allocation as the reservation.
pub(super) trait Allocator {
    type Failure;
    type Placement: Placement;
    spec fn capacity(bytes: &Vec<u8>) -> usize;
    open spec fn is_fresh(bytes: &Vec<u8>) -> bool { bytes.len() == 0 }
    fn fresh() -> (bytes: Vec<u8>) ensures Self::is_fresh(&bytes), bytes.len() == 0;
    spec fn reservations(&self) -> Seq<Reservation>;
    open spec fn permitted_reservations(&self) -> ISet<Seq<Reservation>> { ISet::full() }
    fn try_reserve_exact(&mut self, bytes: &mut Vec<u8>, count: usize) -> (r: Result<(), Self::Failure>)
        requires Self::is_fresh(old(bytes)),
        ensures final(bytes)@ == old(bytes)@,
            r is Ok ==> count <= Self::capacity(final(bytes)),
            final(self).reservations() == old(self).reservations().push((
                count, if r is Ok { Some(Self::Placement::allocation(final(bytes))) } else { None },
            )),
            final(self).permitted_reservations() == old(self).permitted_reservations(),
            final(self).permitted_reservations().contains(final(self).reservations());

    // Pinned Vec::resize on a reserved empty byte buffer initializes storage
    // in place. The raw reserve growth check sees sufficient capacity.
    fn resize(bytes: &mut Vec<u8>, count: usize)
        requires old(bytes).len() == 0, count <= Self::capacity(old(bytes)),
        ensures final(bytes).len() == count,
            Self::Placement::allocation(final(bytes)) == Self::Placement::allocation(old(bytes));

    // DerefMut exposes elements. The borrower cannot alter the Vec header.
    fn destination(bytes: &mut Vec<u8>) -> (r: &mut [u8])
        ensures r@ == old(bytes)@, final(r)@ == final(bytes)@,
            Self::Placement::allocation(final(bytes)) == Self::Placement::allocation(old(bytes));
}

fn alloc_error<T>(_: T) -> (e: Error) ensures e == Error::Allocation { Error::Allocation }

pub(super) fn reserve_bytes<A: Allocator>(allocator: &mut A, count: usize) -> (r: Result<Vec<u8>, Error>)
    ensures final(allocator).reservations() == old(allocator).reservations().push((
            count, match r { Ok(bytes) => Some(A::Placement::allocation(&bytes)), Err(_) => None },
        )),
        final(allocator).permitted_reservations() == old(allocator).permitted_reservations(),
        final(allocator).permitted_reservations().contains(final(allocator).reservations()),
        match r {Ok(bytes) => bytes.len() == 0 && count <= A::capacity(&bytes), Err(e) => e == Error::Allocation},
{
    owned_read::reserve_empty!(
        A::fresh(),
        |bytes| allocator.try_reserve_exact(&mut bytes,count).map_err(alloc_error)
    )
}

pub(super) open spec fn compatible<R: Reader, A: Allocator>(file:R, allocator:A) -> bool {
    file.permitted_calls().contains(file.calls()) &&
        allocator.permitted_reservations().contains(allocator.reservations())
}

pub(super) open spec fn exact_effect<R:Reader,A:Allocator>(
    entry:(R,A), exit:(R,A), request:(u64,u64), result:Result<Vec<u8>,Error>,
) -> bool {
    let (before,initial) = entry;
    let (after,final_alloc) = exit;
    let (at,n) = request;
    let error = match result { Ok(_) => None, Err(e) => Some(e) };
    &&& after.image() == before.image()
    &&& after.follows(&before)
    &&& after.descriptor() == before.descriptor()
    &&& after.descriptor_frame() == before.descriptor_frame()
    &&& after.permitted_calls() == before.permitted_calls()
    &&& final_alloc.permitted_reservations() == initial.permitted_reservations()
    &&& compatible(after,final_alloc)
    &&& (error == Some(Error::AddressRange)) == (n as int > usize::MAX)
    &&& before.calls().is_prefix_of(after.calls())
    &&& match error {
        Some(Error::AddressRange | Error::Allocation) => after.calls() == before.calls(),
        _ => ended(at as int,at+n,before.calls().len(),after.calls(),match error { Some(e) => Err(e), None => Ok(()) }),
    }
    &&& if error == Some(Error::AddressRange) {
        final_alloc.reservations() == initial.reservations()
    } else {
        let event = final_alloc.reservations().last();
        &&& final_alloc.reservations() == initial.reservations().push(event)
        &&& event.0 == n
        &&& match result {
            Ok(bytes) => event.1 == Some(A::Placement::allocation(&bytes)) &&
                bytes@ == before.image().subrange(at as int, at+n),
            Err(e) => (event.1 is None) == (e == Error::Allocation),
        }
    }
}

pub(super) fn read_file<R: Reader, A: Allocator>(file: &mut R, allocator: &mut A, offset: u64, count: u64)
    -> (r: Result<Vec<u8>, Error>)
    requires compatible(*old(file),*old(allocator)), offset + count <= u64::MAX, offset + count <= old(file).image().len(),
    ensures exact_effect((*old(file),*old(allocator)),(*final(file),*final(allocator)),(offset,count),r),
{
    proof { file.initial(); }
    owned_read::read_owned!(
        count,
        Error::AddressRange,
        |len| reserve_bytes(allocator,len),
        |bytes| {
            A::resize(&mut bytes,len);
            exact(file,A::destination(&mut bytes),offset)
        }
    )
}

}
