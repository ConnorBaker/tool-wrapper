//! Positioned requests made by the locked ReadRef defaults.

use vstd::prelude::*;

verus! {

pub(super) open spec fn extent<const WIDTH: usize>(count: usize) -> Option<u64> {
    if count * WIDTH <= usize::MAX && count * WIDTH <= u64::MAX {
        Some((count * WIDTH) as u64)
    } else {
        None
    }
}

// The safe dependency seam is the alignment-one POD reinterpretation. Carry
// its input borrow unmodified, with the shape given to the cast.
pub(super) struct Borrow<'a> { pub(super) bytes: &'a [u8], pub(super) count: usize }

pub(super) trait Bytes<'a> {
    type Error;
    spec fn image(&self) -> Seq<u8>;
    spec fn calls(&self) -> Seq<(u64, u64)>;
    spec fn reply(&self, at: u64, len: u64) -> Result<&'a [u8], Self::Error>;
    spec fn overflow_error() -> Self::Error;
    fn overflow() -> (r: Self::Error) ensures r == Self::overflow_error();

    fn read_bytes_at(&mut self, at: u64, len: u64) -> (r: Result<&'a [u8], Self::Error>)
        ensures r == old(self).reply(at, len),
            final(self).image() == old(self).image(),
            final(self).calls() == old(self).calls().push((at, len)),
            r matches Ok(bytes) ==> at + len <= old(self).image().len() <= u64::MAX &&
                bytes@ == old(self).image().subrange(at as int, at + len);
}

pub(super) open spec fn view<'a, E>(reply: Result<&'a [u8], E>, count: usize) -> Result<Borrow<'a>, E> {
    match reply {
        Ok(bytes) => Ok(Borrow { bytes, count }),
        Err(e) => Err(e),
    }
}

pub(super) open spec fn issued<'a, R: Bytes<'a>, const WIDTH: usize>(
    before: &R, after: &R, offset: u64, count: usize, r: Result<Borrow<'a>, R::Error>,
) -> bool {
    &&& after.image() == before.image()
    &&& match extent::<WIDTH>(count) {
        Some(len) => {
            &&& r == view(before.reply(offset, len), count)
            &&& after.calls() == before.calls().push((offset, len))
            &&& r matches Ok(b) ==> offset + len <= before.image().len() &&
                b.bytes@ == before.image().subrange(offset as int, offset + len)
        },
        None => r == Err(R::overflow_error()) && after.calls() == before.calls(),
    }
}

pub(super) struct Positioned<R, const WIDTH: usize>(pub(super) R);

impl<'a, R: Bytes<'a>, const WIDTH: usize> Positioned<R, WIDTH> {
    fn read_bytes(&mut self, offset: &mut u64, size: u64) -> (r: Result<&'a [u8], R::Error>)
        ensures r == old(self).0.reply(*old(offset), size),
            final(self).0.image() == old(self).0.image(),
            final(self).0.calls() == old(self).0.calls().push((*old(offset), size)),
            r matches Ok(bytes) ==> bytes@ == old(self).0.image().subrange(*old(offset) as int, *old(offset) + size)
                && *old(offset) + size <= old(self).0.image().len()
                && *final(offset) == *old(offset) + size,
            r.is_err() ==> *final(offset) == *old(offset),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/typed_read_bytes.rs")) }

    fn cast_one(bytes: &'a [u8]) -> (r: Result<(Borrow<'a>, ()), R::Error>)
        requires bytes.len() == WIDTH,
        ensures r == Ok((Borrow { bytes, count: 1 }, ())),
    { Self::cast_slice(bytes, 1) }

    fn cast_slice(bytes: &'a [u8], count: usize) -> (r: Result<(Borrow<'a>, ()), R::Error>)
        requires bytes.len() == count * WIDTH,
        ensures r == Ok((Borrow { bytes, count }, ())),
    { Ok((Borrow { bytes, count }, ())) }

    fn read(&mut self, offset: &mut u64) -> (r: Result<Borrow<'a>, R::Error>)
        ensures issued::<R, WIDTH>(&old(self).0, &final(self).0, *old(offset), 1, r),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/typed_read.rs")) }

    pub(super) fn read_at(&mut self, mut offset: u64) -> (r: Result<Borrow<'a>, R::Error>)
        ensures issued::<R, WIDTH>(&old(self).0, &final(self).0, offset, 1, r),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/typed_read_at.rs")) }

    fn read_slice(&mut self, offset: &mut u64, count: usize) -> (r: Result<Borrow<'a>, R::Error>)
        ensures issued::<R, WIDTH>(&old(self).0, &final(self).0, *old(offset), count, r),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/typed_read_slice.rs")) }

    pub(super) fn read_slice_at(&mut self, mut offset: u64, count: usize) -> (r: Result<Borrow<'a>, R::Error>)
        ensures issued::<R, WIDTH>(&old(self).0, &final(self).0, offset, count, r),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/typed_read_slice_at.rs")) }
}

}
