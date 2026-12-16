//! Typed positioned windows under object’s unaligned POD and ReadRef contracts.

use crate::{
    elf_wire_tables::{Error, ImageData, Slices, available, read_failure},
    metadata_cache::Slice,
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

pub(super) struct Positioned<R, const WIDTH: usize>(pub(super) R);

impl<'a, R: Slices<'a>, const WIDTH: usize> Positioned<R, WIDTH> {
    pub(super) fn read_at(&self, offset: u64, state: &mut R::State) -> (r: Result<Borrow<'a, WIDTH>, Error>)
        requires self.0.ready(old(state)), old(state).terminal() is None,
        ensures issued::<R, WIDTH>(&self.0, offset, 1, r, old(state), final(state)),
    {
        self.read_slice_at(offset, 1, state)
    }

    // The supported record types have alignment one. The typed view keeps
    // the same byte borrow that satisfied the positioned request.
    pub(super) fn read_slice_at(&self, offset: u64, count: usize, state: &mut R::State)
        -> (r: Result<Borrow<'a, WIDTH>, Error>)
        requires self.0.ready(old(state)), old(state).terminal() is None,
        ensures issued::<R, WIDTH>(&self.0, offset, count, r, old(state), final(state)),
    {
        let width = count.checked_mul(WIDTH).ok_or(Error::Malformed)?;
        let size = u64::try_from(width).map_err(|_| Error::Malformed)?;
        match self.0.read_bytes_at(offset, size, state) {
            Ok(bytes) => Ok(Borrow { bytes, count }),
            Err(error) => Err(error),
        }
    }
}

}
