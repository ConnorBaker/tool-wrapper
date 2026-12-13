//! The shipping Unix FileExt loop and its fresh-Vec wrapper.
#[path = "elf_pread.rs"]
pub(super) mod pread;
#[path = "byte_reservation.rs"]
pub(super) mod reservation;

use crate::metadata_cache::{self as cache, Placement};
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
pub(super) trait Reader: transfers::History {
    spec fn image(&self) -> Seq<u8>;
    open spec fn descriptor(&self) -> i32 { 0 }
    type Frame;
    spec fn descriptor_frame(&self) -> Self::Frame;
    spec fn calls(&self) -> Seq<Call>;
    spec fn read_interruptions(&self) -> nat;
    open spec fn permitted_calls(&self) -> ISet<Seq<Call>> { ISet::full() }
    fn read_at(&mut self, buf: &mut [u8], off: u64) -> (r: Result<usize, Error>)
        ensures forall|start:&Self| old(self).follows(start) ==> #[trigger] final(self).follows(start),
            final(self).descriptor() == old(self).descriptor(),
            final(self).descriptor_frame() == old(self).descriptor_frame(),
            final(self).permitted_calls() == old(self).permitted_calls(),
            final(self).permitted_calls().contains(final(self).calls()), final(self).image() == old(self).image(),
            final(self).calls() == old(self).calls().push(Call { at: off, buf: old(buf).len(), reply: r }),
            final(self).calls().drop_last() == old(self).calls(),
            r == Err(Error::Os(libc::EINTR)) ==> final(self).read_interruptions() < old(self).read_interruptions(),
            final(buf).len() == old(buf).len(),
            match r {
                Ok(n) => n <= old(buf).len() && (n > 0 ==> off <= i64::MAX && off + n <= old(self).image().len() &&
                    final(buf)@.take(n as int) == old(self).image().subrange(off as int, off + n)),
                Err(e) => e is Os,
            };
}

#[verifier::loop_isolation(false)]
pub(super) fn exact<R: Reader>(reader: &mut R, out: &mut [u8], start: u64) -> (r: Result<(), Error>)
    requires old(reader).permitted_calls().contains(old(reader).calls()), start + old(out).len() <= u64::MAX, start + old(out).len() <= old(reader).image().len(),
    ensures final(out)@.len() == old(out)@.len(),
        final(reader).follows(old(reader)), final(reader).descriptor() == old(reader).descriptor(),
        final(reader).descriptor_frame() == old(reader).descriptor_frame(),
        final(reader).permitted_calls() == old(reader).permitted_calls(),
        final(reader).permitted_calls().contains(final(reader).calls()),
        r matches Err(e) ==> e is Os || e == Error::UnexpectedEof,
        final(reader).image() == old(reader).image(), old(reader).calls().is_prefix_of(final(reader).calls()),
        r is Err ==> error_prefix(start as int, start + old(out).len(), old(reader).calls().len(), final(reader).calls(), old(reader).image(), final(out)@),
        ended(start as int, start + old(out).len(), old(reader).calls().len(), final(reader).calls(), r),
        r is Ok ==> final(out)@ == old(reader).image().subrange(start as int, start + old(out).len()),
{
    proof { reader.initial(); }
    let size = out.len();
    let ghost image = reader.image();
    let ghost before = reader.calls();
    let ghost permitted = reader.permitted_calls();
    let mut buf = out;
    let mut offset = start;
    #[verifier::allow_complex_invariants]
    while include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/remaining.rs"))
        invariant_except_break read_cursor(start as int, start + size, before.len(), reader.calls(), Ok(())) == Some(offset as int),
        invariant reader.follows(old(reader)), reader.permitted_calls() == permitted, permitted.contains(reader.calls()),
            reader.image() == image, reader.descriptor() == old(reader).descriptor(),
            reader.descriptor_frame() == old(reader).descriptor_frame(),
            before.is_prefix_of(reader.calls()),
            start <= offset, offset + buf.len() == start + size <= u64::MAX, start + size <= image.len(),
            final(out)@ == image.subrange(start as int, offset as int) + final(buf)@,
        ensures reader.permitted_calls() == permitted, permitted.contains(reader.calls()),
            reader.descriptor() == old(reader).descriptor(),
            before.is_prefix_of(reader.calls()),
            if buf.len() == 0 {
                ended(start as int, start + size, before.len(), reader.calls(), Ok(())) &&
                final(out)@ == image.subrange(start as int, start + size)
            } else {
                ended(start as int, start + size, before.len(), reader.calls(), Err(Error::UnexpectedEof)) &&
                error_prefix(start as int, start + size, before.len(), reader.calls(), image, final(out)@)
            },
        decreases buf.len(), reader.read_interruptions(),
    {
        proof {
            assert(final(out)@.take(offset - start) == image.subrange(start as int, offset as int));
        }
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/attempt.rs"))
    }
    include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/finish.rs"))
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
fn address_error<T>(_: T) -> (e: Error) ensures e == Error::AddressRange { Error::AddressRange }

pub(super) fn reserve_bytes<A: Allocator>(allocator: &mut A, count: usize) -> (r: Result<Vec<u8>, Error>)
    ensures final(allocator).reservations() == old(allocator).reservations().push((
            count, match r { Ok(bytes) => Some(A::Placement::allocation(&bytes)), Err(_) => None },
        )),
        final(allocator).permitted_reservations() == old(allocator).permitted_reservations(),
        final(allocator).permitted_reservations().contains(final(allocator).reservations()),
        match r {Ok(bytes) => bytes.len() == 0 && count <= A::capacity(&bytes), Err(e) => e == Error::Allocation},
{ include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/reserve.rs")) }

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
{ proof { file.initial(); } include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/read_file.rs")) }

// An inhabited environment admits only successful preads (zero denotes EOF)
// and successful reservations. A nonempty in-bounds exact read must succeed.
struct OneByte { byte:u8, reads:Ghost<Seq<Call>>, allocations:Ghost<Seq<Reservation>> }

spec fn clean_reads(s:Seq<Call>) -> bool {
    forall|i:int| 0<=i<s.len() ==> (#[trigger] s[i]).reply ==
        Ok(if s[i].at==0 && s[i].buf>0 { 1usize } else { 0usize })
}

spec fn clean_allocations(s:Seq<Reservation>) -> bool {
    forall|i:int| 0<=i<s.len() ==> (#[trigger] s[i]).1 is Some
}

impl OneByte {
    #[verifier::type_invariant]
    spec fn clean(&self) -> bool { clean_reads(self.reads@) && clean_allocations(self.allocations@) }
}

impl transfers::History for OneByte {
    closed spec fn follows(&self, earlier:&Self) -> bool { earlier.reads@.is_prefix_of(self.reads@) }
    proof fn initial(&self) {}
}

impl Reader for OneByte {
    type Frame = ();
    closed spec fn descriptor_frame(&self) -> Self::Frame { () }
    closed spec fn image(&self) -> Seq<u8> { seq![self.byte] }
    closed spec fn calls(&self) -> Seq<Call> { self.reads@ }
    closed spec fn read_interruptions(&self) -> nat { 0 }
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

// This success witness interprets contents only.
impl Placement for OneByte {
    closed spec fn allocation(_: &Vec<u8>) -> *const u8 { arbitrary() }
}

impl Allocator for OneByte {
    type Failure=();
    type Placement=Self;
    closed spec fn capacity(_: &Vec<u8>) -> usize { usize::MAX }
    fn fresh() -> Vec<u8> { Vec::new() }
    closed spec fn reservations(&self) -> Seq<Reservation> {self.allocations@}
    closed spec fn permitted_reservations(&self)->ISet<Seq<Reservation>> { ISet::new(|s|clean_allocations(s)) }

    fn try_reserve_exact(&mut self, _bytes: &mut Vec<u8>, count:usize) -> Result<(),()> {
        proof { use_type_invariant(&*self); }
        let ghost next=self.allocations@.push((count,Some(Self::allocation(_bytes))));
        proof { assert(clean_allocations(next)); }
        self.allocations=Ghost(next);
        Ok(())
    }

    fn resize(bytes: &mut Vec<u8>, count: usize) { bytes.resize(count,0); }
    fn destination(bytes: &mut Vec<u8>) -> &mut [u8] { bytes.as_mut_slice() }
}

fn successful_read(byte: u8) {
    let mut file = OneByte { byte, reads:Ghost(Seq::empty()), allocations:Ghost(Seq::empty()) };
    let mut allocator = OneByte { byte, reads:Ghost(Seq::empty()), allocations:Ghost(Seq::empty()) };
    let result = read_file(&mut file, &mut allocator, 0, 1);
    proof {
        if let Err(e) = result {
            if e == Error::Allocation { assert(allocator.reservations().last().1 is None); }
            else if e != Error::AddressRange {
                assert(ended(0,1,0,file.calls(),Err(e)));
                let last = file.calls().last();
                assert(last.at == 0 && last.buf == 1);
                assert(last.reply == Ok(1usize));
            }
        }
    }
    assert(result matches Ok(bytes) && bytes@ == seq![byte]);
}

}
