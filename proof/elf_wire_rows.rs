//! One original 64-byte section header and its observation in a selected string table.

#[cfg(verus_keep_ghost)]
use crate::{
    bytes, elf,
    file_bytes::{located, subregion},
    table_driver::RowKind,
};
use std::marker::PhantomData;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Interpret fixed wire fields in the independent byte equations.
#[cfg(verus_keep_ghost)]
#[allow(unused_macros)] // The second Verus pass erases its specification calls.
macro_rules! wire_value {
    ($raw:expr, $field:ident, $at:literal, $ty:ident) => {
        wire_value!($raw, $at, $ty)
    };
    ($raw:expr, $at:literal, u8) => {
        verus_proof_expr!($raw[$at])
    };
    ($raw:expr, $at:literal, u16) => {
        verus_proof_expr!(vstd::bytes::spec_u16_from_le_bytes(
            $raw.subrange($at, $at as int + 2)
        ))
    };
    ($raw:expr, $at:literal, u32) => {
        verus_proof_expr!(vstd::bytes::spec_u32_from_le_bytes(
            $raw.subrange($at, $at as int + 4)
        ))
    };
    ($raw:expr, $at:literal, u64) => {
        verus_proof_expr!(vstd::bytes::spec_u64_from_le_bytes(
            $raw.subrange($at, $at as int + 8)
        ))
    };
}
#[cfg(verus_keep_ghost)]
pub(super) use wire_value;

verus! {
pub(crate) type Observation = Result<Option<(Seq<u8>, Option<(u64, u64)>, bool)>, ()>;

pub(crate) struct WireRow<C>(pub(crate) [u8; 64], pub(crate) PhantomData<C>);

// The pinned object accessors supply these receipts. The native harnesses
// check the observations and borrow offsets against the underlying bytes.
pub(super) trait RowRead {
    fn kind(raw: &[u8; 64]) -> (r: RowKind)
        ensures r == row_kind(raw@);

    fn index(raw: &[u8; 64]) -> (r: u32)
        ensures r == name_index(raw@);

    fn range(raw: &[u8; 64]) -> (r: Option<(u64, u64)>)
        ensures r == file_range(raw@);

    fn name<'a>(raw: &[u8; 64], names: &'a [u8]) -> (r: Result<&'a [u8], ()>)
        ensures name_in(names@, name_index(raw@) as int, names@.len() as int) == match r {
            Ok(name) => Some(name@),
            Err(()) => None,
        };
}

impl<C: RowRead> elf::ObjectRow for WireRow<C> {
    open spec fn observation(&self, names: Seq<u8>) -> Observation { observation(self.0@, names) }

    fn read<'a>(&self, names: &'a [u8]) -> (r: Result<Option<elf::Row<'a>>, ()>) {
        assert(names@.len() == 0 ==> names@ =~= Seq::<u8>::empty());
        let kind = C::kind(&self.0);
        elf::read_row!(
            names,
            kind.kind == 0,
            C::index(&self.0),
            C::name(&self.0, names),
            C::range(&self.0),
            kind.compressed,
        )
    }
}

pub(crate) open spec fn row_at(image: Seq<u8>, shoff: u64, i: int) -> Seq<u8> {
    image.subrange(shoff + 64 * i, shoff + 64 * i + 64)
}

pub(crate) open spec fn name_index(raw: Seq<u8>) -> u32 {
    vstd::bytes::spec_u32_from_le_bytes(raw.subrange(0, 4))
}

pub(super) open spec fn row_kind(raw: Seq<u8>) -> RowKind {
    RowKind {
        kind: vstd::bytes::spec_u32_from_le_bytes(raw.subrange(4, 8)),
        compressed: vstd::bytes::spec_u64_from_le_bytes(raw.subrange(8, 16)) & 0x800 != 0,
    }
}

pub(crate) open spec fn file_range(raw: Seq<u8>) -> Option<(u64, u64)> {
    if row_kind(raw).kind == 8 { None } else {
        Some((vstd::bytes::spec_u64_from_le_bytes(raw.subrange(24, 32)),
              vstd::bytes::spec_u64_from_le_bytes(raw.subrange(32, 40))))
    }
}

pub(crate) open spec fn name_in(table: Seq<u8>, start: int, end: int) -> Option<Seq<u8>> {
    let window = table.subrange(start, end);
    if 0 <= start <= end <= table.len() && window.contains(0) {
        Some(window.take(bytes::position(window, 0)))
    } else { None }
}

pub(crate) open spec fn observation(raw: Seq<u8>, names: Seq<u8>) -> Observation {
    let kind = row_kind(raw);
    if kind.kind == 0 { Ok(None) } else {
        let index = name_index(raw);
        let name = if names.len() == 0 && index == 0 { Some(Seq::empty()) }
            else { name_in(names, index as int, names.len() as int) };
        match name {
            None => Err(()),
            Some(s) => Ok(Some((s, file_range(raw), kind.compressed))),
        }
    }
}

/// A successful row carries the exact byte interval of its name in the original file.
pub(crate) proof fn name_origin(image: Seq<u8>, shoff: u64, i: int, names_at: u64, names: Seq<u8>)
    requires 0 <= i, shoff + 64 * i + 64 <= image.len(), located(image, names_at as int, names),
    ensures ({
        let raw = row_at(image, shoff, i);
        let start = names_at + name_index(raw);
        &&& located(image, shoff + 64 * i, raw)
        &&& match observation(raw, names) {
            Ok(Some((name, _, _))) => located(image, start, name) && !name.contains(0)
                && (names.len() == 0 || (start + name.len() < names_at + names.len()
                    && image[start + name.len()] == 0)),
            _ => true,
        }
    }),
{
    let raw = row_at(image, shoff, i);
    let index = name_index(raw) as int;
    if let Ok(Some((name, _, _))) = observation(raw, names) {
        if names.len() > 0 {
            let window = names.subrange(index, names.len() as int);
            let n = bytes::position(window, 0);
            window.index_of_first_ensures(0);
            assert(name =~= names.subrange(index, index + n));
            if name.contains(0) {
                let k = choose|k: int| 0 <= k < name.len() && name[k] == 0;
                assert(window[k] == 0);
            }
            assert(image[names_at + index + n] == names[index + n]);
            assert(located(names, index, name));
        } else {
            assert(index == 0);
            assert(name =~= names);
            assert(names.subrange(0, 0) =~= name);
        }
        subregion(image, names_at as int, names, index, name);
    }
}
}
