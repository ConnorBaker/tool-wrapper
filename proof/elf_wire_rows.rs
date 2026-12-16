//! One original 64-byte section header and its observation in a selected string table.

#[cfg(verus_keep_ghost)]
use crate::{
    bytes, elf,
    file_bytes::{located, subregion},
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(crate) struct WireRow(pub(crate) [u8; 64]);
#[derive(Clone, Copy)]
pub(crate) struct LittleEndian;

#[cfg(verus_keep_ghost)]
#[path = "../src/artifact/object_layout.rs"]
mod object_layout;

#[cfg(verus_keep_ghost)]
#[allow(non_upper_case_globals)]
pub(super) mod layout {
    use super::object_layout;
    use vstd::prelude::*;

    macro_rules! offsets {
        ($record:ty, $($field:ident: $at:literal,)+) => {
            verus! { $(pub const $field: usize = $at;)+ }
        };
    }
    macro_rules! codes {
        ($($name:ident = $value:literal),+) => {
            verus! { $(pub const $name: u8 = $value;)+ }
        };
    }
    object_layout::fields!(offsets, (), (), ());
    object_layout::identification!(codes);
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires at as int + N <= bytes.len(), ensures r@ == bytes@.subrange(at as int, at + N),
))]
pub(super) fn word<const N: usize>(bytes: &[u8], at: usize) -> [u8; N] {
    let mut result = [0u8; N];
    result.copy_from_slice(&bytes[at..at + N]);
    result
}

// Interpret a fixed wire field in the proof or in the instrumented reader.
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

#[cfg(verus_keep_ghost)]
macro_rules! read_value {
    ($bytes:expr, $at:expr, u8) => {
        $bytes[$at]
    };
    ($bytes:expr, $at:expr, u16) => {
        u16::from_le_bytes(crate::elf_wire_rows::word($bytes, $at))
    };
    ($bytes:expr, $at:expr, u32) => {
        u32::from_le_bytes(crate::elf_wire_rows::word($bytes, $at))
    };
    ($bytes:expr, $at:expr, u64) => {
        u64::from_le_bytes(crate::elf_wire_rows::word($bytes, $at))
    };
}
#[cfg(verus_keep_ghost)]
pub(super) use read_value;

#[cfg(verus_keep_ghost)]
macro_rules! native_value {
    ($bytes:expr, $field:ident, $at:literal, $ty:ident) => {
        crate::elf_wire_rows::read_value!($bytes, crate::elf_wire_rows::layout::$field, $ty)
    };
}
#[cfg(verus_keep_ghost)]
pub(super) use native_value;

macro_rules! field {
    ($name:ident, $width:ident, $at:literal, $len:literal, $decode:ident) => {
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            ensures r == vstd::bytes::$decode(self.0@.subrange($at as int, $at as int + $len as int)),
        ))]
        pub(crate) fn $name(&self, _endian: LittleEndian) -> $width {
            $width::from_le_bytes(word(&self.0, $at))
        }
    };
}

impl WireRow {
    field!(sh_name, u32, 0, 4, spec_u32_from_le_bytes);
    field!(sh_type, u32, 4, 4, spec_u32_from_le_bytes);
    field!(sh_flags, u64, 8, 8, spec_u64_from_le_bytes);
    field!(sh_offset, u64, 24, 8, spec_u64_from_le_bytes);
    field!(sh_size, u64, 32, 8, spec_u64_from_le_bytes);
}

#[cfg(verus_keep_ghost)]
mod abi {
    use vstd::prelude::*;
    verus! {
        pub(super) const SHT_NULL: u32 = 0;
        pub(super) const SHT_NOBITS: u32 = 8;
        pub(super) const SHF_COMPRESSED: u64 = 0x800;
    }
}

verus! {
pub(crate) type Observation = Result<Option<(Seq<u8>, Option<(u64, u64)>, bool)>, ()>;

pub(crate) open spec fn row_at(image: Seq<u8>, shoff: u64, i: int) -> Seq<u8> {
    image.subrange(shoff + 64 * i, shoff + 64 * i + 64)
}

pub(crate) open spec fn name_index(raw: Seq<u8>) -> u32 {
    vstd::bytes::spec_u32_from_le_bytes(raw.subrange(0, 4))
}

pub(crate) open spec fn file_range(raw: Seq<u8>) -> Option<(u64, u64)> {
    if vstd::bytes::spec_u32_from_le_bytes(raw.subrange(4, 8)) == 8 { None } else {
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
    if vstd::bytes::spec_u32_from_le_bytes(raw.subrange(4, 8)) == 0 { Ok(None) } else {
        let index = name_index(raw);
        let name = if names.len() == 0 && index == 0 { Some(Seq::empty()) }
            else { name_in(names, index as int, names.len() as int) };
        match name {
            None => Err(()),
            Some(s) => Ok(Some((s, file_range(raw),
                vstd::bytes::spec_u64_from_le_bytes(raw.subrange(8, 16)) & 0x800 != 0))),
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

// The object reader's slice contract selects the prefix at the first
// delimiter. The model uses the existing verified byte-search law.
fn read_slice_until(data:&[u8], range:core::ops::Range<u64>, delimiter:u8) -> (r:Result<&[u8],()>)
    requires delimiter == 0,
    ensures match r {
        Ok(s) => name_in(data@, range.start as int, range.end as int) == Some(s@),
        Err(()) => name_in(data@, range.start as int, range.end as int) is None,
    },
{
    assert(data@.len() == data.len());
    assert(data@.len() <= usize::MAX);
    let start: usize = range.start.try_into().map_err(|_| ())?;
    let end: usize = range.end.try_into().map_err(|_| ())?;
    let window = data.get(start..end).ok_or(())?;
    let len = bytes::first(window, delimiter);
    proof { window@.index_of_first_ensures(delimiter); }
    if len < window.len() {
        window.get(..len).ok_or(())
    } else {
        Err(())
    }
}

struct StringTable<'a> { data: &'a [u8], start: u64, end: u64 }

impl<'a> StringTable<'a> {
    fn lazy(data: &'a [u8], start: u64, end: u64) -> (r: Self)
        ensures r.data == data && r.start == start && r.end == end,
    { Self { data, start, end } }

    fn get(self, offset: u32) -> (r: Result<&'a [u8], ()>)
        ensures match r {
            Ok(s) => name_in(self.data@, self.start + offset, self.end as int) == Some(s@),
            Err(()) => name_in(self.data@, self.start + offset, self.end as int) is None,
        },
    {
        let start = self.start.checked_add(u64::from(offset)).ok_or(())?;
        read_slice_until(self.data, start..self.end, 0)
    }
}

trait Contains { fn contains(self, bits: u64) -> bool; }
impl Contains for u64 {
    fn contains(self, bits: u64) -> (r: bool) ensures r == (self & bits == bits) { self & bits == bits }
}

impl WireRow {
    pub(super) fn file_range(&self, endian: LittleEndian) -> (r: Option<(u64, u64)>)
        ensures r == file_range(self.0@),
    {
        if self.sh_type(endian) == abi::SHT_NOBITS {
            None
        } else {
            Some((self.sh_offset(endian), self.sh_size(endian)))
        }
    }

    fn name<'a>(&self, endian: LittleEndian, strings: StringTable<'a>) -> (r: Result<&'a [u8], ()>)
        ensures match r {
            Ok(s) => name_in(strings.data@, strings.start + name_index(self.0@), strings.end as int) == Some(s@),
            Err(()) => name_in(strings.data@, strings.start + name_index(self.0@), strings.end as int) is None,
        },
    { strings.get(self.sh_name(endian)) }
}

impl elf::ObjectRow for WireRow {
    open spec fn observation(&self, names: Seq<u8>) -> Observation { observation(self.0@, names) }

    fn read<'a>(&self, names: &'a [u8]) -> (r: Result<Option<elf::Row<'a>>, ()>) {
        let ghost flags = vstd::bytes::spec_u64_from_le_bytes(self.0@.subrange(8, 16));
        assert((flags & 0x800 != 0) == (flags & 0x800 == 0x800)) by(bit_vector);
        assert(names@.len() == 0 ==> names@ =~= Seq::<u8>::empty());
        elf::read_row!(self,names)
    }
}
}
