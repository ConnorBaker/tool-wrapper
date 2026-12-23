//! Positioned read and reservation laws for owned artifact ranges.
use crate::bytes::borrowed::allocation;
pub(crate) use crate::native_artifact::Error;
use crate::staged::{OpenFile, same_descriptor};
use crate::transfers;
use crate::{
    artifact_positioned_file::{Reads, read_at, stable_image},
    installed_open::slot,
    owned_read,
};
use std::fs::File;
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

    // Lend the exact descriptor and the log into which FileExt records
    // its observations. The loan does not prescribe any result or bytes.
    fn lend_read(&mut self) -> (parts:(&File,&mut Ghost<Reads>))
        ensures slot(parts.0) == old(self).fd(), stable_image(parts.0,old(self).bytes()),
            parts.1@ == (old(self).calls(),old(self).errno_reads()),
            final(parts.1)@ == (final(self).calls(),final(self).errno_reads()),
            final(self).fd() == old(self).fd(), same_descriptor(old(self),final(self)),
            final(self).read_frame() == old(self).read_frame(), final(self).bytes() == old(self).bytes();
}

pub(crate) fn read_exact_at<R:Reader>(reader:&mut R, out:&mut [u8], start:u64) -> (r:Result<(),Error>)
    requires start + old(out).len() <= u64::MAX, start + old(out).len() <= old(reader).bytes().len(),
    ensures final(out).len() == old(out).len(), observed(old(reader),final(reader)),
        same_descriptor(old(reader),final(reader)),
        final(reader).read_frame() == old(reader).read_frame(), final(reader).bytes() == old(reader).bytes(),
        read_receipt(start as int,old(reader).calls().len(),final(reader).calls(),old(reader).bytes(),final(out)@,r),
{
    let image = Ghost(reader.bytes());
    let (file,log) = reader.lend_read();
    match read_at(file,start,out,image,log) {
        Ok(()) => Ok(()),
        Err(error) => match error.raw_os_error() {
            Some(raw) => Err(Error::Os(raw)),
            None => Err(Error::UnexpectedEof),
        }
    }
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

// The reader returns the same allocation as the reservation.
pub(super) trait Allocator {
    type Failure;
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
                count, if r is Ok { Some(allocation(final(bytes))) } else { None },
            )),
            final(self).permitted_reservations() == old(self).permitted_reservations(),
            final(self).permitted_reservations().contains(final(self).reservations());

    // Pinned Vec::resize on a reserved empty byte buffer initializes storage
    // in place. The raw reserve growth check sees sufficient capacity.
    fn resize(bytes: &mut Vec<u8>, count: usize)
        requires old(bytes).len() == 0, count <= Self::capacity(old(bytes)),
        ensures final(bytes).len() == count,
            allocation(final(bytes)) == allocation(old(bytes));

    // DerefMut exposes elements. The borrower cannot alter the Vec header.
    fn destination(bytes: &mut Vec<u8>) -> (r: &mut [u8])
        ensures r@ == old(bytes)@, final(r)@ == final(bytes)@,
            allocation(final(bytes)) == allocation(old(bytes));
}

fn alloc_error<T>(_: T) -> (e: Error) ensures e == Error::Allocation { Error::Allocation }

pub(super) fn reserve_bytes<A: Allocator>(allocator: &mut A, count: usize) -> (r: Result<Vec<u8>, Error>)
    ensures final(allocator).reservations() == old(allocator).reservations().push((
            count, match r { Ok(bytes) => Some(allocation(&bytes)), Err(_) => None },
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
    &&& error matches Some(e) ==> e is Os || e is UnexpectedEof || e is Allocation || e is AddressRange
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
            Ok(bytes) => event.1 == Some(allocation(&bytes)) &&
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
            read_exact_at(file,A::destination(&mut bytes),offset)
        }
    )
}

}
