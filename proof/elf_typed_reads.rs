//! Positioned requests made by the locked ReadRef defaults.

use crate::{
    metadata_cache::history::ReadFailure,
    table_driver::{self, Trace},
};
use vstd::prelude::*;

verus! {

pub(super) open spec fn extent<const WIDTH: usize>(count: usize) -> Option<u64> {
    if count * WIDTH <= usize::MAX && count * WIDTH <= u64::MAX {
        Some((count * WIDTH) as u64)
    } else {
        None
    }
}

// A typed borrow carries the exact byte window supplied by ReadRef.
pub(super) struct Borrow<'a, const WIDTH: usize> { pub(super) bytes: &'a [u8], pub(super) count: usize }

pub(super) trait Bytes<'a> {
    type Error;
    spec fn image(&self) -> Seq<u8>;
    spec fn size(&self) -> u64;
    type State: Trace;
    spec fn ready(&self, state: &Self::State) -> bool;
    spec fn permitted(&self, at: u64, len: u64) -> bool;
    spec fn read_failure(error: Self::Error) -> Option<ReadFailure>;
    spec fn format_error() -> Self::Error;
    // The base delivered by native [u8]::as_ptr on this invocation.
    fn byte_base(bytes: &[u8]) -> *const u8;
    fn overflow() -> (r: Self::Error) ensures r == Self::format_error();

    fn read_bytes_at(&self, at: u64, len: u64, state: &mut Self::State) -> (r: Result<&'a [u8], Self::Error>)
        requires self.ready(old(state)), self.permitted(at,len), old(state).terminal() is None,
        ensures self.ready(final(state)),
            final(state).calls() == old(state).calls().push((at, len)),
            single(byte_reply(self.image(),self.size(),at,len,Self::format_error()), (at,len),
                table_driver::map_ok(r, |bytes:&[u8]| bytes@), final(state), |e| Self::read_failure(e)),
            r matches Ok(bytes) ==> at + len <= self.image().len() <= u64::MAX &&
                bytes@ == self.image().subrange(at as int, at + len);
}

pub(super) open spec fn single<T,E,S: Trace>(
    expected: Result<T,E>, key: table_driver::Request, actual: Result<T,E>, state: &S,
    read_failure: spec_fn(E) -> Option<ReadFailure>,
) -> bool {
    table_driver::refines((expected,seq![key]),actual,seq![key],state.terminal(),read_failure)
}

pub(super) open spec fn byte_reply<E>(image: Seq<u8>, size: u64, at: u64, len: u64, error: E) -> Result<Seq<u8>,E> {
    if at + len <= size { Ok(image.subrange(at as int,at+len)) } else { Err(error) }
}

pub(super) open spec fn issued<'a, R: Bytes<'a>, const WIDTH: usize>(
    before: &R, offset: u64, count: usize, r: Result<Borrow<'a, WIDTH>, R::Error>,
    old_state: &R::State, new_state: &R::State,
) -> bool {
    &&& before.ready(new_state)
    &&& match extent::<WIDTH>(count) {
        Some(len) => {
            &&& single(table_driver::map_ok(byte_reply(before.image(),before.size(),offset,len,R::format_error()), |bytes:Seq<u8>| (bytes,count)),
                (offset,len), table_driver::map_ok(r, |b:Borrow<'a,WIDTH>| (b.bytes@,b.count)), new_state, |e| R::read_failure(e))
            &&& new_state.calls() == old_state.calls().push((offset, len))
            &&& r matches Ok(b) ==> offset + len <= before.image().len() &&
                b.bytes@ == before.image().subrange(offset as int, offset + len)
        },
        None => r == Err(R::format_error()) && new_state.calls() == old_state.calls() && new_state.terminal() is None,
    }
}

// Observe the arguments to the final unsafe reference construction. An
// as-cast preserves provenance up to that point. Creating the Rust reference
// can reborrow with a fresh tag, and remains a native operation.
struct Operand<const WIDTH: usize> { ptr: *const [u8; WIDTH], count: usize }

spec fn guarded<const WIDTH: usize, const ALIGN: usize>(input: &[u8], base: *const u8, count: usize,
    result: Result<(Operand<WIDTH>, &[u8]), ()>) -> bool {
    &&& result.is_ok() == (count * WIDTH <= input.len() && base@.addr % ALIGN == 0)
    &&& result matches Ok((typed, tail)) ==> {
        &&& typed.count == count && typed.ptr@.addr == base@.addr && typed.ptr@.provenance == base@.provenance
        &&& tail@ == input@.skip(count * WIDTH)
    }
}

fn pod_single<const WIDTH: usize, const ALIGN: usize>(data: &[u8], base: *const u8)
    -> (r: Result<(Operand<WIDTH>, &[u8]), ()>)
    requires ALIGN > 0,
    ensures guarded::<WIDTH,ALIGN>(data,base,1,r),
{ include!(concat!(env!("OBJECT_ELF_FIELDS"), "/pod_single.rs")) }

fn pod_slice<const WIDTH: usize, const ALIGN: usize>(data: &[u8], base: *const u8, count: usize)
    -> (r: Result<(Operand<WIDTH>, &[u8]), ()>)
    requires ALIGN > 0,
    ensures guarded::<WIDTH,ALIGN>(data,base,count,r),
{ include!(concat!(env!("OBJECT_ELF_FIELDS"), "/pod_slice.rs")) }

pub(super) struct Positioned<R, const WIDTH: usize>(pub(super) R);

impl<'a, R: Bytes<'a>, const WIDTH: usize> Positioned<R, WIDTH> {
    fn read_bytes(&self, offset: &mut u64, size: u64, state: &mut R::State) -> (r: Result<&'a [u8], R::Error>)
        requires self.0.ready(old(state)), self.0.permitted(*old(offset),size), old(state).terminal() is None,
        ensures self.0.ready(final(state)),
            single(byte_reply(self.0.image(),self.0.size(),*old(offset),size,R::format_error()), (*old(offset),size),
                table_driver::map_ok(r, |bytes:&[u8]| bytes@), final(state), |e| R::read_failure(e)),
            final(state).calls() == old(state).calls().push((*old(offset), size)),
            r matches Ok(bytes) ==> bytes@ == self.0.image().subrange(*old(offset) as int, *old(offset) + size)
                && *old(offset) + size <= self.0.image().len()
                && *final(offset) == *old(offset) + size,
            r.is_err() ==> *final(offset) == *old(offset),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/typed_read_bytes.rs")) }

    fn cast_one(bytes: &'a [u8]) -> (r: Result<(Borrow<'a, WIDTH>, ()), R::Error>)
        requires bytes.len() == WIDTH,
        ensures r == Ok((Borrow { bytes, count: 1 }, ())),
    {
        let (typed, _) = pod_single::<WIDTH,1>(bytes, R::byte_base(bytes)).map_err(|_| R::overflow())?;
        Ok((Borrow { bytes, count: typed.count }, ()))
    }

    fn cast_slice(bytes: &'a [u8], count: usize) -> (r: Result<(Borrow<'a, WIDTH>, ()), R::Error>)
        requires bytes.len() == count * WIDTH,
        ensures r == Ok((Borrow { bytes, count }, ())),
    {
        let (typed, _) = pod_slice::<WIDTH,1>(bytes, R::byte_base(bytes), count).map_err(|_| R::overflow())?;
        Ok((Borrow { bytes, count: typed.count }, ()))
    }

    fn read(&self, offset: &mut u64, state: &mut R::State) -> (r: Result<Borrow<'a, WIDTH>, R::Error>)
        requires self.0.ready(old(state)), old(state).terminal() is None,
            extent::<WIDTH>(1) matches Some(len) ==> self.0.permitted(*old(offset),len),
        ensures issued::<R, WIDTH>(&self.0, *old(offset), 1, r, old(state), final(state)),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/typed_read.rs")) }

    pub(super) fn read_at(&self, mut offset: u64, state: &mut R::State) -> (r: Result<Borrow<'a, WIDTH>, R::Error>)
        requires self.0.ready(old(state)), old(state).terminal() is None,
            extent::<WIDTH>(1) matches Some(len) ==> self.0.permitted(offset,len),
        ensures issued::<R, WIDTH>(&self.0, offset, 1, r, old(state), final(state)),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/typed_read_at.rs")) }

    fn read_slice(&self, offset: &mut u64, count: usize, state: &mut R::State) -> (r: Result<Borrow<'a, WIDTH>, R::Error>)
        requires self.0.ready(old(state)), old(state).terminal() is None,
            extent::<WIDTH>(count) matches Some(len) ==> self.0.permitted(*old(offset),len),
        ensures issued::<R, WIDTH>(&self.0, *old(offset), count, r, old(state), final(state)),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/typed_read_slice.rs")) }

    pub(super) fn read_slice_at(&self, mut offset: u64, count: usize, state: &mut R::State) -> (r: Result<Borrow<'a, WIDTH>, R::Error>)
        requires self.0.ready(old(state)), old(state).terminal() is None,
            extent::<WIDTH>(count) matches Some(len) ==> self.0.permitted(offset,len),
        ensures issued::<R, WIDTH>(&self.0, offset, count, r, old(state), final(state)),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/typed_read_slice_at.rs")) }
}

}
