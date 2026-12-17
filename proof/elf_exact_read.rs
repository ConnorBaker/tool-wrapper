//! Positioned read and reservation laws for the artifact cache.
use crate::metadata_cache::{self as cache, Placement};
use crate::owned_read;
use crate::staged::{OpenFile, same_descriptor};
use crate::transfers;
pub(super) use cache::history::ReadFailure as Error;
use vstd::iset::ISet;
use vstd::prelude::*;

verus! {

#[verus::trusted]
pub(crate) type Call = transfers::Raw<usize>;

pub(super) open spec fn read_cursor(start: int, end: int, prior: nat, trace: Seq<Call>, result: Result<(), Error>) -> Option<int> {
    transfers::cursor(start,prior,trace,
        |call: Call,at: int| if at < end && call.buf == end - at { Some(call.buf) } else { None },
        |e| Error::Os(e),Error::UnexpectedEof,result)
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

// The returning FileExt contract and its read law use the same physical history.
pub(crate) trait Reader: OpenFile + Sized {
    spec fn fd(&self) -> i32;
    type ReadFrame;
    spec fn read_frame(&self) -> Self::ReadFrame;
    spec fn calls(&self) -> Seq<Call>;
    spec fn errno_reads(&self) -> nat;

    fn read_exact_at(&mut self, out:&mut [u8], start:u64) -> (r:Result<(),Error>)
        requires start + old(out).len() <= u64::MAX, start + old(out).len() <= old(self).bytes().len(),
        ensures final(out).len()==old(out).len(), final(self).fd()==old(self).fd(),
            transfers::recorded((old(self).calls(),old(self).errno_reads()),(final(self).calls(),final(self).errno_reads()),
                old(self).fd() as int,|count:usize| count as nat),
            same_descriptor(old(self),final(self)),
            final(self).read_frame()==old(self).read_frame(),
            final(self).bytes()==old(self).bytes(),
            read_receipt(start as int,old(self).calls().len(),final(self).calls(),old(self).bytes(),final(out)@,r);
}

pub(crate) open spec fn observed<R:Reader>(before:&R, after:&R) -> bool {
    &&& after.fd() == before.fd()
    &&& transfers::recorded((before.calls(),before.errno_reads()),(after.calls(),after.errno_reads()),
        before.fd() as int,|count:usize| count as nat)
}

#[verus::trusted(spec)]
pub(crate) open spec fn read_receipt(start:int, prior:nat, trace:Seq<Call>, image:Seq<u8>,
    out:Seq<u8>, r:Result<(),Error>) -> bool {
    let end=start+out.len();
    &&& ended(start,end,prior,trace,r)
    &&& r matches Err(e) ==> (e is Os || e == Error::UnexpectedEof) &&
        error_prefix(start,end,prior,trace,image,out)
    &&& r is Ok ==> out == image.subrange(start,end)
}

pub(crate) proof fn progress(prior:nat, trace:Seq<Call>, start:int, end:int, r:Result<(),Error>)
    requires ended(start,end,prior,trace,r), transfers::advancing(prior,trace),
    ensures r is Ok,
{
    if r is Err {
        reveal_with_fuel(transfers::cursor,2);
        assert(trace.len() > prior);
        assert(trace.last() == trace[trace.len()-1]);
    }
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

pub(super) open spec fn exact_effect<R:Reader,A:Allocator>(
    entry:(R,A), exit:(R,A), request:(u64,u64), result:Result<Vec<u8>,Error>,
) -> bool {
    let (before,initial) = entry;
    let (after,final_alloc) = exit;
    let (at,n) = request;
    let error = match result { Ok(_) => None, Err(e) => Some(e) };
    &&& after.bytes() == before.bytes()
    &&& observed(&before,&after)
    &&& same_descriptor(&before,&after) && after.read_frame() == before.read_frame()
    &&& final_alloc.permitted_reservations() == initial.permitted_reservations()
    &&& final_alloc.permitted_reservations().contains(final_alloc.reservations())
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
                bytes@ == before.bytes().subrange(at as int, at+n),
            Err(e) => (event.1 is None) == (e == Error::Allocation),
        }
    }
}

pub(super) fn read_file<R: Reader, A: Allocator>(file: &mut R, allocator: &mut A, offset: u64, count: u64)
    -> (r: Result<Vec<u8>, Error>)
    requires old(allocator).permitted_reservations().contains(old(allocator).reservations()),
        offset + count <= u64::MAX, offset + count <= old(file).bytes().len(),
    ensures exact_effect((*old(file),*old(allocator)),(*final(file),*final(allocator)),(offset,count),r),
{
    proof {
        transfers::unchanged((file.calls(),file.errno_reads()),file.fd() as int,|count:usize| count as nat);
    }
    owned_read::read_owned!(
        count,
        Error::AddressRange,
        |len| reserve_bytes(allocator,len),
        |bytes| {
            A::resize(&mut bytes,len);
            file.read_exact_at(A::destination(&mut bytes),offset)
        }
    )
}

}
