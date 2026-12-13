//! Positioned requests made by the locked ReadRef defaults.

use crate::{
    elf_wire_tables::{Error, ImageData, Slices, available, read_failure},
    metadata_cache::Slice,
    slice::MemoryViews,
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
pub(super) struct Borrow<'a, const WIDTH: usize> { pub(super) bytes: Slice<'a>, pub(super) count: usize }

pub(super) open spec fn single<T,S: Trace>(
    expected: Result<T,Error>, key: table_driver::Request, actual: Result<T,Error>, state: &S,
) -> bool {
    table_driver::refines((expected,seq![key]),actual,seq![key],state.terminal(),|e| read_failure(e))
}

pub(super) open spec fn byte_reply<R: ImageData>(data: R, at: u64, len: u64) -> Result<Seq<u8>,Error> {
    if available(data,at,len) { Ok(data.image().subrange(at as int,at+len)) } else { Err(Error::Malformed) }
}

pub(super) open spec fn issued<'a, R: Slices<'a>, const WIDTH: usize>(
    before: &R, offset: u64, count: usize, r: Result<Borrow<'a, WIDTH>, Error>,
    old_state: &R::State, new_state: &R::State,
) -> bool {
    &&& before.ready(new_state)
    &&& match extent::<WIDTH>(count) {
        Some(len) => {
            &&& single(table_driver::map_ok(byte_reply(*before,offset,len), |bytes:Seq<u8>| (bytes,count)),
                (offset,len), table_driver::map_ok(r, |b:Borrow<'a,WIDTH>| (b.bytes@,b.count)), new_state)
            &&& new_state.calls() == old_state.calls().push((offset, len))
            &&& r matches Ok(b) ==> offset + len <= before.image().len() &&
                b.bytes@ == before.image().subrange(offset as int, offset + len) &&
                before.borrowed(new_state,offset,len,b.bytes.pointer())
        },
        None => r == Err(Error::Malformed) && new_state.calls() == old_state.calls() && new_state.terminal() is None,
    }
}

// Pass the pinned cast operands to the Rust reference constructor model.
spec fn guarded<'a, const WIDTH: usize, const ALIGN: usize>(
    input: Slice<'a>, base: *const u8, count: usize,
    result: Result<(Borrow<'a, WIDTH>, &[u8]), ()>) -> bool {
    &&& result.is_ok() == (count * WIDTH <= input@.len() && base@.addr % ALIGN == 0)
    &&& result matches Ok((typed, tail)) ==> {
        &&& typed.count == count
        &&& typed.bytes.pointer() == base
        &&& typed.bytes@ == input@.take(count * WIDTH)
        &&& tail@ == input@.skip(count * WIDTH)
    }
}

// A typed pointer retains the live byte window.
fn borrow_prefix<'a,V:MemoryViews<'a>,const WIDTH:usize,const ALIGN:usize>(
    source:Slice<'a>, ptr:*const [u8;WIDTH], count:usize,
) -> (r:Borrow<'a,WIDTH>)
    requires ALIGN > 0, ptr@.addr % ALIGN == 0, ptr@.addr != 0,
        count * WIDTH <= source@.len(), count * WIDTH <= isize::MAX,
        ptr@.addr + count * WIDTH <= usize::MAX,
        ptr@.addr == source.pointer()@.addr,
        ptr@.provenance == source.pointer()@.provenance,
    ensures r.count == count, r.bytes@ == source@.take(count * WIDTH),
        r.bytes.pointer() == source.pointer(),
{
    let bytes = V::shared(source,ptr as *const u8,count * WIDTH);
    Borrow { bytes,count }
}

fn pod_single<'a, V: MemoryViews<'a>, const WIDTH: usize, const ALIGN: usize>(source: Slice<'a>)
    -> (r: Result<(Borrow<'a, WIDTH>, &'a [u8]), ()>)
    requires ALIGN > 0,
    ensures guarded::<WIDTH,ALIGN>(source,source.pointer(),1,r),
{ include!(concat!(env!("OBJECT_ELF_FIELDS"), "/pod_single.rs")) }

fn pod_slice<'a, V: MemoryViews<'a>, const WIDTH: usize, const ALIGN: usize>(source: Slice<'a>, count: usize)
    -> (r: Result<(Borrow<'a, WIDTH>, &'a [u8]), ()>)
    requires ALIGN > 0,
    ensures guarded::<WIDTH,ALIGN>(source,source.pointer(),count,r),
{ include!(concat!(env!("OBJECT_ELF_FIELDS"), "/pod_slice.rs")) }

pub(super) struct Positioned<R, const WIDTH: usize>(pub(super) R);

impl<'a, R: Slices<'a>, const WIDTH: usize> Positioned<R, WIDTH> {
    fn read_bytes(&self, offset: &mut u64, size: u64, state: &mut R::State) -> (r: Result<Slice<'a>, Error>)
        requires self.0.ready(old(state)), old(state).terminal() is None,
        ensures self.0.ready(final(state)),
            single(byte_reply(self.0,*old(offset),size), (*old(offset),size),
                table_driver::map_ok(r, |bytes:Slice| bytes@), final(state)),
            final(state).calls() == old(state).calls().push((*old(offset), size)),
            r matches Ok(bytes) ==> bytes@ == self.0.image().subrange(*old(offset) as int, *old(offset) + size)
                && *old(offset) + size <= self.0.image().len()
                && *final(offset) == *old(offset) + size
                && self.0.borrowed(final(state),*old(offset),size,bytes.pointer()),
            r.is_err() ==> *final(offset) == *old(offset),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/typed_read_bytes.rs")) }

    fn cast_one(bytes: Slice<'a>) -> (r: Result<(Borrow<'a, WIDTH>, &'a [u8]), Error>)
        requires bytes@.len() == WIDTH,
        ensures r matches Ok((b, _)) && b.count == 1 && b.bytes@ == bytes@ &&
            b.bytes.pointer() == bytes.pointer(),
    { pod_single::<R::View,WIDTH,1>(bytes).map_err(|_| Error::Malformed) }

    fn cast_slice(bytes: Slice<'a>, count: usize) -> (r: Result<(Borrow<'a, WIDTH>, &'a [u8]), Error>)
        requires bytes@.len() == count * WIDTH,
        ensures r matches Ok((b, _)) && b.count == count && b.bytes@ == bytes@ &&
            b.bytes.pointer() == bytes.pointer(),
    { pod_slice::<R::View,WIDTH,1>(bytes,count).map_err(|_| Error::Malformed) }

    fn read(&self, offset: &mut u64, state: &mut R::State) -> (r: Result<Borrow<'a, WIDTH>, Error>)
        requires self.0.ready(old(state)), old(state).terminal() is None,
        ensures issued::<R, WIDTH>(&self.0, *old(offset), 1, r, old(state), final(state)),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/typed_read.rs")) }

    pub(super) fn read_at(&self, mut offset: u64, state: &mut R::State) -> (r: Result<Borrow<'a, WIDTH>, Error>)
        requires self.0.ready(old(state)), old(state).terminal() is None,
        ensures issued::<R, WIDTH>(&self.0, offset, 1, r, old(state), final(state)),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/typed_read_at.rs")) }

    fn read_slice(&self, offset: &mut u64, count: usize, state: &mut R::State) -> (r: Result<Borrow<'a, WIDTH>, Error>)
        requires self.0.ready(old(state)), old(state).terminal() is None,
        ensures issued::<R, WIDTH>(&self.0, *old(offset), count, r, old(state), final(state)),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/typed_read_slice.rs")) }

    pub(super) fn read_slice_at(&self, mut offset: u64, count: usize, state: &mut R::State) -> (r: Result<Borrow<'a, WIDTH>, Error>)
        requires self.0.ready(old(state)), old(state).terminal() is None,
        ensures issued::<R, WIDTH>(&self.0, offset, count, r, old(state), final(state)),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/typed_read_slice_at.rs")) }
}

}
