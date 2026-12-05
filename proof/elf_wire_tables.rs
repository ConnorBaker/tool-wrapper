//! Resolve the locked ELF reader's table coordinates over a positioned source.

use crate::{
    elf::Tables,
    elf_wire_rows::{self, WireRow},
    file_bytes::located,
    table_driver::{self, Declared, RowKind, Source},
};
use vstd::bytes::{spec_u16_from_le_bytes, spec_u32_from_le_bytes, spec_u64_from_le_bytes};
use vstd::prelude::*;

macro_rules! fields {
    ($ty:ty, $($name:ident: $out:ty),* $(,)?) => {
        verus! { impl $ty { $(fn $name(&self, _: LittleEndian) -> (r: $out)
            ensures r == self.$name,
        { self.$name })* } }
    };
}

verus! {

#[derive(Clone, Copy)]
struct LittleEndian;

mod elf {
    use super::*;
    pub(super) const PN_XNUM: u16 = 0xffff;
    pub(super) const SHN_UNDEF: u16 = 0;
    pub(super) const SHN_XINDEX: u16 = 0xffff;
    pub(super) const SHN_LORESERVE: u16 = 0xff00;
    pub(super) const SHN_HIRESERVE: u16 = 0xffff;
}
use elf::{SHN_UNDEF, SHN_LORESERVE, SHN_HIRESERVE};

#[derive(Clone, Copy)]
struct Header {
    e_shoff: u64,
    e_phoff: u64,
    e_shentsize: u16,
    e_phentsize: u16,
    e_shnum: u16,
    e_phnum: u16,
    e_shstrndx: u16,
}

#[derive(Clone, Copy)]
struct Zero { sh_size: u64, sh_link: u32, sh_info: u32 }

const SECTION_WIDTH: usize = 64;
const PROGRAM_WIDTH: usize = 56;

#[derive(Clone, Copy)]
struct Window<const WIDTH: usize> { offset: u64, count: usize }

#[derive(Clone, Copy)]
struct Error(&'static str);

trait ReadError<T> {
    spec fn value(self) -> Option<T>;
    fn read_error(self, message: &'static str) -> (r: Result<T, Error>)
        ensures r == match self.value() { Some(value) => Ok(value), None => Err(Error(message)) };
}

impl<T> ReadError<T> for Option<T> {
    spec fn value(self) -> Option<T> { self }
    fn read_error(self, message: &'static str) -> Result<T, Error> { self.ok_or(Error(message)) }
}

impl<T> ReadError<T> for Result<T, ()> {
    spec fn value(self) -> Option<T> { as_option(self) }
    fn read_error(self, message: &'static str) -> Result<T, Error> {
        match self { Ok(value) => Ok(value), Err(()) => Err(Error(message)) }
    }
}

spec fn as_option<T, E>(r: Result<T, E>) -> Option<T> {
    match r { Ok(value) => Some(value), Err(_) => None }
}

fn some<T>(value: T) -> (r: Option<T>) ensures r == Some(value) { Some(value) }

// The native POD bridge supplies typed values at these exact wire offsets.
// Faults and the logical file length are supplied independently of the header.
trait Reader: Copy {
    spec fn size(self) -> u64;
    spec fn image(self) -> Seq<u8>;
    spec fn fault(self, offset: u64, len: u64) -> bool;

    fn read_at(self, offset: u64) -> (r: Result<Zero, ()>)
        ensures r == if offset + 64 <= self.size() && !self.fault(offset, 64) {
            Ok(zero(self.image(), offset))
        } else { Err(()) };

    fn read_slice_at<const WIDTH: usize>(self, offset: u64, count: usize) -> (r: Result<Option<Window<WIDTH>>, ()>)
        ensures as_option(r) == if count * WIDTH <= usize::MAX && count * WIDTH <= u64::MAX &&
            offset + count * WIDTH <= self.size() && !self.fault(offset, (count * WIDTH) as u64)
        { Some(Some(Window {offset, count})) } else { None };
}

spec fn available<R: Reader>(data: R, offset: u64, len: u64) -> bool {
    offset + len <= data.size() && !data.fault(offset, len)
}

spec fn zero(image: Seq<u8>, offset: u64) -> Zero {
    let row = image.subrange(offset as int, offset + 64);
    Zero {
        sh_size: spec_u64_from_le_bytes(row.subrange(32, 40)),
        sh_link: spec_u32_from_le_bytes(row.subrange(40, 44)),
        sh_info: spec_u32_from_le_bytes(row.subrange(44, 48)),
    }
}

// The native Kani table and payload checks establish the typed borrow bridge.
// These contracts carry coordinates, not just equality of equally spelled bytes.
trait Slices<'a>: Reader {
    spec fn rows(self, w: Window<64>) -> &'a [WireRow];
    spec fn bytes(self, at: u64, len: u64) -> &'a [u8];

    proof fn rows_at(self, w: Window<64>)
        requires available(self, w.offset, (64 * w.count) as u64),
            w.offset + 64 * w.count <= self.image().len(),
        ensures self.rows(w).len() == w.count,
            forall|i: int| 0 <= i < w.count ==>
                (#[trigger] self.rows(w)@[i]).0@ == elf_wire_rows::row_at(self.image(), w.offset, i);

    proof fn bytes_at(self, at: u64, len: u64)
        requires available(self, at, len), at + len <= self.image().len(),
        ensures self.bytes(at, len).len() == len, located(self.image(), at as int, self.bytes(at, len)@);

    fn borrow_rows(self, w: Window<64>) -> (r: &'a [WireRow])
        requires available(self, w.offset, (64 * w.count) as u64), w.count * 64 <= u64::MAX,
        ensures r == self.rows(w), r.len() == w.count;

    fn read_bytes_at(self, at: u64, len: u64) -> (r: Result<&'a [u8], ()>)
        ensures as_option(r) == if available(self, at, len) { Some(self.bytes(at, len)) } else { None };
}

trait SectionIndex {
    spec fn number(self) -> u16;

    fn index(self) -> (r: Option<u16>)
        ensures r == if 1 <= self.number() < 0xff00 { Some(self.number()) } else { None };

    fn is_special(self) -> (r: bool)
        ensures r == (self.number() == 0 || self.number() >= 0xff00);

    fn is_reserved(self) -> (r: bool)
        ensures r == (self.number() >= 0xff00);
}

impl SectionIndex for u16 {
    spec fn number(self) -> u16 { self }

    fn index(self) -> Option<u16>
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/direct_index.rs")) }

    fn is_special(self) -> bool
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/special_index.rs")) }

    fn is_reserved(self) -> bool
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/reserved_index.rs")) }
}

impl Header {
    spec fn first<R: Reader>(self, data: R) -> Option<Option<Zero>> {
        if self.e_shoff == 0 { Some(None) }
        else if self.e_shentsize == 64 && available(data, self.e_shoff, 64) {
            Some(Some(zero(data.image(), self.e_shoff)))
        } else { None }
    }

    spec fn program_count<R: Reader>(self, data: R) -> Option<u32> {
        if self.e_phnum == 0xffff {
            match self.first(data) { Some(Some(row)) => Some(row.sh_info), _ => None }
        } else { Some(self.e_phnum as u32) }
    }

    spec fn section_count<R: Reader>(self, data: R) -> Option<u32> {
        if self.e_shnum != 0 || self.e_shoff == 0 { Some(self.e_shnum as u32) }
        else { match self.first(data) {
            Some(Some(row)) if row.sh_size <= u32::MAX => Some(row.sh_size as u32),
            _ => None,
        } }
    }

    spec fn name_index<R: Reader>(self, data: R) -> Option<u32> {
        match self.e_shstrndx {
            1..=0xfeff => Some(self.e_shstrndx as u32),
            0xffff => match self.first(data) { Some(Some(row)) => Some(row.sh_link), _ => None },
            _ => None,
        }
    }

    fn section_0<R: Reader>(&self, endian: LittleEndian, data: R) -> (r: Result<Option<Zero>, Error>)
        ensures as_option(r) == self.first(data),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/section_zero.rs")) }

    fn phnum<R: Reader>(&self, endian: LittleEndian, data: R) -> (r: Result<u32, Error>)
        ensures as_option(r) == self.program_count(data),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/program_count.rs")) }

    fn shnum<R: Reader>(&self, endian: LittleEndian, data: R) -> (r: Result<u32, Error>)
        ensures as_option(r) == self.section_count(data),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/section_count.rs")) }

    fn shstrndx<R: Reader>(&self, endian: LittleEndian, data: R) -> (r: Result<u32, Error>)
        ensures as_option(r) == self.name_index(data),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/name_index.rs")) }

    fn program_headers<R: Reader>(&self, endian: LittleEndian, data: R) -> (r: Result<Option<Window<56>>, Error>)
        ensures as_option(r) == window(data, self.e_phoff, self.program_count(data), self.e_phentsize),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/program_table.rs")) }

    fn section_headers<R: Reader>(&self, endian: LittleEndian, data: R) -> (r: Result<Option<Window<64>>, Error>)
        ensures as_option(r) == window(data, self.e_shoff, self.section_count(data), self.e_shentsize),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/section_table.rs")) }
}

// Empty tables make no positioned request. Every other table has exactly the
// declared count at its declared offset, with the wire stride of its type.
spec fn window<R: Reader, const WIDTH: usize>(
    data: R, offset: u64, count: Option<u32>, stride: u16,
) -> Option<Option<Window<WIDTH>>> {
    if offset == 0 || count == Some(0) { Some(None) }
    else { match count {
        Some(n) if stride == WIDTH && n * WIDTH <= usize::MAX && n * WIDTH <= u64::MAX &&
            available(data, offset, (n * WIDTH) as u64) => Some(Some(Window {offset, count:n as usize})),
        _ => None,
    } }
}

spec fn header_fields(raw: Seq<u8>) -> Header {
    Header {
        e_phoff: spec_u64_from_le_bytes(raw.subrange(32, 40)),
        e_shoff: spec_u64_from_le_bytes(raw.subrange(40, 48)),
        e_phentsize: spec_u16_from_le_bytes(raw.subrange(54, 56)),
        e_phnum: spec_u16_from_le_bytes(raw.subrange(56, 58)),
        e_shentsize: spec_u16_from_le_bytes(raw.subrange(58, 60)),
        e_shnum: spec_u16_from_le_bytes(raw.subrange(60, 62)),
        e_shstrndx: spec_u16_from_le_bytes(raw.subrange(62, 64)),
    }
}

spec fn declared(size: u64, raw: Seq<u8>) -> Declared {
    let header = header_fields(raw);
    Declared {file_size:size, header_size:spec_u16_from_le_bytes(raw.subrange(52, 54)) as u64,
        section_offset:header.e_shoff, direct_sections:header.e_shnum, program_offset:header.e_phoff}
}

struct WireTables<R> { header: Header, data: R }

impl<'a, R: Slices<'a>> table_driver::Source<'a> for WireTables<R> {
    type Error = Error;
    type Raw = WireRow;

    closed spec fn section_rows(&self) -> Result<&'a [WireRow], Error> {
        match window::<R,64>(self.data, self.header.e_shoff, self.header.section_count(self.data), self.header.e_shentsize) {
            Some(None) => Ok(&[]),
            Some(Some(w)) => Ok(self.data.rows(w)),
            None => Err(Self::format_error()),
        }
    }

    closed spec fn index(&self) -> Result<usize, Error> {
        match self.header.name_index(self.data) { Some(i) => Ok(i as usize), None => Err(Self::format_error()) }
    }

    closed spec fn row_kind(&self, row: &WireRow) -> RowKind {
        RowKind {kind:spec_u32_from_le_bytes(row.0@.subrange(4, 8)),
            compressed: spec_u64_from_le_bytes(row.0@.subrange(8, 16)) & 0x800 != 0}
    }

    closed spec fn string_bytes(&self, row: &WireRow) -> Result<&'a [u8], Error> {
        match elf_wire_rows::file_range(row.0@) {
            None => Ok(&[]),
            Some((at, len)) if available(self.data, at, len) => Ok(self.data.bytes(at, len)),
            _ => Err(Self::format_error()),
        }
    }

    closed spec fn resolved_program_count(&self) -> Result<u32, Error> {
        match self.header.program_count(self.data) { Some(n) => Ok(n), None => Err(Self::format_error()) }
    }

    closed spec fn program_bytes(&self) -> Result<u64, Error> {
        match window::<R,56>(self.data, self.header.e_phoff, self.header.program_count(self.data), self.header.e_phentsize) {
            Some(None) => Ok(0),
            Some(Some(w)) => Ok((56 * w.count) as u64),
            None => Err(Self::format_error()),
        }
    }

    closed spec fn format_error() -> Error { Error("malformed ELF") }
    closed spec fn compressed_names_error() -> Error { Error("compressed ELF section names") }

    fn sections(&self) -> Result<&'a [WireRow], Error> {
        match self.header.section_headers(LittleEndian, self.data) {
            Ok(None) => Ok(&[]),
            Ok(Some(w)) => Ok(self.data.borrow_rows(w)),
            Err(_) => Err(self.malformed()),
        }
    }

    fn name_index(&self) -> Result<usize, Error> {
        match self.header.shstrndx(LittleEndian, self.data) {
            Ok(i) => Ok(i as usize),
            Err(_) => Err(self.malformed()),
        }
    }

    fn kind(&self, row: &WireRow) -> RowKind {
        RowKind {kind:row.sh_type(elf_wire_rows::LittleEndian),
            compressed:row.sh_flags(elf_wire_rows::LittleEndian) & 0x800 != 0}
    }

    fn strings(&self, row: &WireRow) -> Result<&'a [u8], Error> {
        let endian = elf_wire_rows::LittleEndian;
        if row.sh_type(endian) == 8 { return Ok(&[]); }
        match self.data.read_bytes_at(row.sh_offset(endian), row.sh_size(endian)) {
            Ok(bytes) => Ok(bytes),
            Err(()) => Err(self.malformed()),
        }
    }

    fn program_count(&self) -> Result<u32, Error> {
        match self.header.phnum(LittleEndian, self.data) {
            Ok(n) => Ok(n),
            Err(_) => Err(self.malformed()),
        }
    }

    fn programs(&self) -> Result<u64, Error> {
        match self.header.program_headers(LittleEndian, self.data) {
            Ok(None) => Ok(0),
            Ok(Some(w)) => Ok(56 * w.count as u64),
            Err(_) => Err(self.malformed()),
        }
    }

    fn malformed(&self) -> Error { Error("malformed ELF") }
    fn compressed_names(&self) -> Error { Error("compressed ELF section names") }
}

// The native identification and version leaves produce this header observation.
// This call runs the same remaining driver the public editor invokes.
fn wire_tables<'a, R: Slices<'a>>(data: R, header: Header, shape: Declared)
    -> (r: Result<Tables<'a, WireRow>, Error>)
    requires header == header_fields(data.image().take(64)),
        shape == declared(data.size(), data.image().take(64)),
        64 <= data.size(), data.size() == data.image().len(),
    ensures r == table_driver::inspect(&WireTables { header:header_fields(data.image().take(64)), data },
        declared(data.size(), data.image().take(64))),
        r matches Ok(t) ==> from_image(data.image(), header, data, t),
{
    let source = WireTables { header, data };
    let result = table_driver::tables(&source, shape);
    proof {
        if let Ok(t) = &result {
            table_driver::admitted(&source, shape, t);
            let w = window::<R,64>(data, header.e_shoff, header.section_count(data), header.e_shentsize)->Some_0->Some_0;
            data.rows_at(w);
            let index = source.index()->Ok_0 as int;
            let names = elf_wire_rows::file_range(t.rows@[index].0@)->Some_0;
            data.bytes_at(names.0, names.1);
        }
    }
    result
}

spec fn from_image<'a, R: Slices<'a>>(image: Seq<u8>, header: Header, data: R, t: Tables<'a, WireRow>) -> bool {
    let (offset, len) = t.headers.section_headers;
    let index = header.name_index(data)->Some_0 as int;
    let (at, size) = elf_wire_rows::file_range(t.rows@[index].0@)->Some_0;
    &&& offset == header.e_shoff && len == 64 * t.rows.len() && offset + len <= image.len()
    &&& t.headers.program_headers.0 == header.e_phoff
    &&& t.headers.program_headers.0 + t.headers.program_headers.1 <= image.len()
    &&& forall|i: int| 0 <= i < t.rows.len() ==>
        (#[trigger] t.rows@[i]).0@ == elf_wire_rows::row_at(image, offset, i)
    &&& 0 < index < t.rows.len() && t.names.len() == size && located(image, at as int, t.names@)
}

proof fn admitted_name<'a, R: Slices<'a>>(image: Seq<u8>, header: Header, data: R, t: Tables<'a, WireRow>, i: int)
    requires from_image(image, header, data, t), 0 <= i < t.rows.len(),
    ensures ({
        let index = header.name_index(data)->Some_0 as int;
        let table_at = elf_wire_rows::file_range(t.rows@[index].0@)->Some_0.0;
        let start = table_at + elf_wire_rows::name_index(t.rows@[i].0@);
        match elf_wire_rows::observation(t.rows@[i].0@, t.names@) {
            Ok(Some((name, _, _))) => located(image, start, name),
            _ => true,
        }
    }),
{
    let index = header.name_index(data)->Some_0 as int;
    let table_at = elf_wire_rows::file_range(t.rows@[index].0@)->Some_0.0;
    elf_wire_rows::name_origin(image, header.e_shoff, i, table_at, t.names@);
}

}

fields!(Header, e_shoff: u64, e_phoff: u64, e_shentsize: u16, e_phentsize: u16,
    e_shnum: u16, e_phnum: u16, e_shstrndx: u16);
fields!(Zero, sh_size: u64, sh_link: u32, sh_info: u32);
