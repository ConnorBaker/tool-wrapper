//! One original 64-byte section header and its observation in a selected string table.

#[cfg(verus_keep_ghost)]
use crate::{
    bytes, elf,
    file_bytes::{located, read_until, subregion},
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(crate) struct WireRow(pub(crate) [u8; 64]);
#[derive(Clone, Copy)]
pub(crate) struct LittleEndian;

#[cfg(verus_keep_ghost)]
include!(concat!(env!("OBJECT_ELF_FIELDS"), "/layout.rs"));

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
        crate::elf_wire_rows::LittleEndian.get_u16(crate::elf_wire_rows::word($bytes, $at))
    };
    ($bytes:expr, $at:expr, u32) => {
        crate::elf_wire_rows::LittleEndian.get_u32(crate::elf_wire_rows::word($bytes, $at))
    };
    ($bytes:expr, $at:expr, u64) => {
        crate::elf_wire_rows::LittleEndian.get_u64(crate::elf_wire_rows::word($bytes, $at))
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

#[cfg(verus_keep_ghost)]
include!(concat!(env!("OBJECT_ELF_FIELDS"), "/scalars.rs"));
#[cfg(verus_keep_ghost)]
include!(concat!(env!("OBJECT_ELF_FIELDS"), "/row_fields.rs"));

// Kani independently compares the wire oracle with native object.
#[cfg(not(verus_keep_ghost))]
macro_rules! field {
    ($name:ident, $width:ident, $at:literal) => {
        pub(crate) fn $name(&self, _endian: LittleEndian) -> $width {
            $width::from_le_bytes(word(&self.0, $at))
        }
    };
}

#[cfg(not(verus_keep_ghost))]
impl WireRow {
    field!(sh_name, u32, 0);
    field!(sh_type, u32, 4);
    field!(sh_flags, u64, 8);
    field!(sh_offset, u64, 24);
    field!(sh_size, u64, 32);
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
impl LittleEndian {
    pub(super) fn from_big_endian(big_endian: bool) -> (endian: Option<Self>)
        ensures endian.is_some() == !big_endian,
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/little_endian.rs")) }

    fn is_big_endian(self) -> (r: bool)
        ensures !r,
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/little_endian_is_big.rs")) }
}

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

// The native NameBytes adapter supplies this operation to object::read::StringTable.
struct NameBytes<'a>(&'a [u8]);

fn checked_name(bytes: &[u8], start: u64, end: u64, delimiter: u8) -> (r: Option<&[u8]>)
    requires delimiter == 0,
    ensures match r {
        Some(name) => name_in(bytes@, start as int, end as int) == Some(name@),
        None => name_in(bytes@, start as int, end as int) is None,
    },
{
    let got = read_until(bytes, start, end, delimiter);
    proof {
        if let Some(s) = got {
            let window = bytes@.subrange(start as int, end as int);
            window.index_of_first_ensures(0);
            let n = bytes::position(window, 0);
            if n < s.len() { assert(s@[n] == 0); assert(s@.contains(0)); }
            if n > s.len() { assert(window[s.len() as int] == 0); }
            assert(s@ =~= window.take(n));
        }
    }
    got
}

impl<'a> NameBytes<'a> {
    fn read_bytes_at_until(self, range: core::ops::Range<u64>, delimiter: u8) -> (r: Result<&'a [u8], ()>)
        requires delimiter == 0,
        ensures match r {
            Ok(s) => name_in(self.0@, range.start as int, range.end as int) == Some(s@),
            Err(()) => name_in(self.0@, range.start as int, range.end as int) is None,
        },
    {
        include!(concat!(env!("NATIVE_ELF_EDITOR"), "/name_bytes.rs"))
    }
}

struct StringTable<'a> { data: NameBytes<'a>, start: u64, end: u64 }

impl<'a> StringTable<'a> {
    fn lazy(data: NameBytes<'a>, start: u64, end: u64) -> (r: Self)
        ensures r.data == data && r.start == start && r.end == end,
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/string_table_lazy.rs")) }

    fn get(self, offset: u32) -> (r: Result<&'a [u8], ()>)
        ensures match r {
            Ok(s) => name_in(self.data.0@, self.start + offset, self.end as int) == Some(s@),
            Err(()) => name_in(self.data.0@, self.start + offset, self.end as int) is None,
        },
    {
        let Self { data, start, end } = self;
        include!(concat!(env!("OBJECT_ELF_FIELDS"), "/lazy_name.rs"))
    }
}

// The adapter discards the reader's annotation on an invalid name.
trait ReadError<'a> {
    fn read_error(self, message: &'static str) -> Result<&'a [u8], ()>;
}

impl<'a> ReadError<'a> for Result<&'a [u8], ()> {
    fn read_error(self, _message: &'static str) -> (r: Self) ensures r == self { self }
}

trait Contains { fn contains(self, bits: u64) -> bool; }
impl Contains for u64 {
    fn contains(self, bits: u64) -> (r: bool) ensures r == (self & bits == bits) { self & bits == bits }
}

impl WireRow {
    pub(super) fn file_range(&self, endian: LittleEndian) -> (r: Option<(u64, u64)>)
        ensures r == file_range(self.0@),
    {
        use self::abi as elf;
        include!(concat!(env!("OBJECT_ELF_FIELDS"), "/row_file_range.rs"))
    }

    fn name<'a>(&self, endian: LittleEndian, strings: StringTable<'a>) -> (r: Result<&'a [u8], ()>)
        ensures match r {
            Ok(s) => name_in(strings.data.0@, strings.start + name_index(self.0@), strings.end as int) == Some(s@),
            Err(()) => name_in(strings.data.0@, strings.start + name_index(self.0@), strings.end as int) is None,
        },
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/row_name.rs")) }
}

impl elf::ObjectRow for WireRow {
    open spec fn observation(&self, names: Seq<u8>) -> Observation { observation(self.0@, names) }

    fn read<'a>(&self, names: &'a [u8]) -> (r: Result<Option<elf::Row<'a>>, ()>) {
        let ghost flags = vstd::bytes::spec_u64_from_le_bytes(self.0@.subrange(8, 16));
        assert((flags & 0x800 != 0) == (flags & 0x800 == 0x800)) by(bit_vector);
        assert(names@.len() == 0 ==> names@ =~= Seq::<u8>::empty());
        include!(concat!(env!("NATIVE_ELF_EDITOR"), "/read_row.rs"))
    }
}
}
