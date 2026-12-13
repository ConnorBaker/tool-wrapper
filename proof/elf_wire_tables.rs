//! Resolve the locked ELF reader's table coordinates over a positioned source.

use crate::{
    elf::Tables,
    elf_typed_reads::{self, Borrow, Positioned, byte_reply},
    elf_wire_rows::{self, LittleEndian, WireRow, native_value, wire_value},
    file_bytes::located,
    metadata_cache::{Slice, history::ReadFailure},
    slice::MemoryViews,
    table_driver::{
        self, Declared, Observation, Request, RowKind, Source, TableValues, Terminal, Trace, map_ok,
    },
};
use vstd::bytes::{spec_u32_from_le_bytes, spec_u64_from_le_bytes};
use vstd::prelude::*;

macro_rules! section_zero {
    ($get:ident, $bytes:expr) => {
        Zero {
            sh_size: $get!($bytes, sh_size, 32, u64),
            sh_link: $get!($bytes, sh_link, 40, u32),
            sh_info: $get!($bytes, sh_info, 44, u32),
        }
    };
}

macro_rules! section_slice {
    ($reader:ty, $result:expr) => {
        match $result {
            Ok(None) => {
                let empty: &[WireRow] = &[];
                Ok(empty)
            }
            Ok(Some(view)) => Ok(section_rows::<<$reader as Slices>::View>(view)),
            Err(error) => Err(error),
        }
    };
}

verus! {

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
pub(super) struct Header {
    pub(super) e_shoff: u64,
    pub(super) e_phoff: u64,
    pub(super) e_shentsize: u16,
    pub(super) e_phentsize: u16,
    pub(super) e_shnum: u16,
    pub(super) e_phnum: u16,
    pub(super) e_shstrndx: u16,
}

#[derive(Clone, Copy)]
pub(super) struct Zero { pub(super) sh_size: u64, pub(super) sh_link: u32, pub(super) sh_info: u32 }

const SECTION_WIDTH: usize = 64;

/// Errors observable at the editor boundary. Object's private diagnostics
/// are discarded by the native cache adapter, while positioned failures keep their cause.
#[derive(Clone, Copy)]
pub(super) enum Error { Malformed, Identification, UnsupportedVersion, CompressedNames, Io(ReadFailure),
    CompressedSection, Reserve, Native(crate::native_artifact::Error) }

// Only the corresponding Rust io::Error constructor is lowered to each tag.
pub(super) fn diagnostic(tag: Error, message: &[u8]) -> (r: Error)
    requires match tag {
        Error::Malformed => message@ == b"the output is a malformed ELF file"@,
        Error::Identification => message@ == b"the output isn't a 64-bit little-endian ELF file"@,
        Error::UnsupportedVersion => message@ == b"unsupported ELF object-file version"@,
        Error::CompressedNames => message@ == b"cannot read compressed ELF section names"@,
        Error::CompressedSection => message@ == b"cannot edit a compressed ELF section in place"@,
        _ => false,
    },
    ensures r == tag,
{ tag }

pub(super) fn malformed_elf() -> (r: Error) ensures r == Error::Malformed,
{ include!(concat!(env!("NATIVE_ELF_EDITOR"), "/malformed_elf.rs")) }

#[allow(non_snake_case)]
pub(super) fn Error(_message: &'static str) -> (r: Error) ensures r == Error::Malformed { Error::Malformed }

pub(super) open spec fn read_failure(error: Error) -> Option<ReadFailure> {
    match error { Error::Io(e) => Some(e), _ => None }
}

pub(super) trait ReadError<T>: Sized {
    spec fn outcome(self) -> Result<T,Error>;
    fn read_error(self, message: &'static str) -> (r: Result<T,Error>)
        ensures r == self.outcome();
}

impl<T> ReadError<T> for Option<T> {
    open spec fn outcome(self) -> Result<T,Error> { structural(self) }
    fn read_error(self, _message: &'static str) -> Result<T,Error> {
        assert(self.outcome() == structural(self));
        self.ok_or(Error::Malformed)
    }
}

impl<T> ReadError<T> for Result<T, Error> {
    open spec fn outcome(self) -> Result<T,Error> { self }
    fn read_error(self, _message: &'static str) -> Result<T,Error> {
        assert(self.outcome() == self);
        self
    }
}

pub(super) open spec fn as_option<T, E>(r: Result<T, E>) -> Option<T> {
    match r { Ok(value) => Some(value), Err(_) => None }
}

fn some<T>(value: T) -> (r: Option<T>) ensures r == Some(value) { Some(value) }

// The native POD bridge supplies typed values at these exact wire offsets.
// The logical file length is supplied independently of the header.
pub(super) trait ImageData: Copy {
    spec fn size(self) -> u64;
    spec fn image(self) -> Seq<u8>;
}

pub(super) open spec fn available<R: ImageData>(data: R, at: u64, len: u64) -> bool {
    at + len <= data.size()
}

pub(super) open spec fn zero(image: Seq<u8>, offset: u64) -> Zero {
    let row = image.subrange(offset as int, offset + 64);
    section_zero!(wire_value, row)
}

// Partition the table independently of how it was read.
closed spec fn rows(bytes:Seq<u8>, count:usize) -> Seq<WireRow> {
    Seq::new(count as nat, |i:int| WireRow(choose|a:[u8;64]| a@ == elf_wire_rows::row_at(bytes,0,i)))
}

// Every byte string of the row width has a fixed-size representation.
proof fn array(bytes:Seq<u8>) -> (a:[u8;64])
    requires bytes.len() <= 64,
    ensures a@.take(bytes.len() as int) == bytes,
    decreases bytes.len(),
{
    if bytes.len() == 0 { return arbitrary(); }
    let prefix = array(bytes.drop_last());
    let last = bytes.len()-1;
    let a = vstd::array::spec_array_update(prefix,last,bytes.last());
    assert forall|i:int| 0 <= i < bytes.len() implies #[trigger] a@[i] == bytes[i] by {
        if i < last { assert(prefix@.take(last)[i] == bytes.drop_last()[i]); }
    }
    assert(a@.take(bytes.len() as int) =~= bytes);
    a
}

pub(super) closed spec fn contiguous(bytes:Seq<u8>, count:usize, table:Seq<WireRow>) -> bool {
    &&& table.len() == count
    &&& forall|i:int| 0 <= i < count ==>
        (#[trigger] table[i]).0@ == bytes.subrange(64*i,64*(i+1))
}

// This holds before admission, even for a table that can never be accepted.
proof fn partition(bytes:Seq<u8>, count:usize)
    requires bytes.len() == 64 * count,
    ensures contiguous(bytes,count,rows(bytes,count)),
{
    assert forall|i:int| 0 <= i < count implies
        (#[trigger] rows(bytes,count)[i]).0@ == bytes.subrange(64*i,64*(i+1)) by {
        let raw = elf_wire_rows::row_at(bytes,0,i);
        let word = array(raw);
        assert(word@ == raw);
    }
}

pub(super) trait Views<'a>: MemoryViews<'a> {
    // The native POD cast preserves the contiguous initialized bytes.
    fn cast_rows(table: Borrow<'a,64>) -> (r: &'a [WireRow])
        requires table.bytes@.len() == 64 * table.count,
        ensures contiguous(table.bytes@,table.count,r@);
}

fn section_rows<'a,V:Views<'a>>(table:Borrow<'a,64>) -> (r:&'a [WireRow])
    requires table.bytes@.len() == 64 * table.count,
    ensures r@ == rows(table.bytes@,table.count),
{
    let slice = V::cast_rows(table);
    proof {
        let expected = rows(table.bytes@,table.count);
        partition(table.bytes@,table.count);
        assert forall|i:int| 0 <= i < table.count implies #[trigger] slice@[i] == expected[i] by {
            assert(slice@[i].0 =~= expected[i].0);
        }
        assert(slice@ =~= expected);
    }
    slice
}

pub(super) trait Slices<'a>: ImageData {
    type View: Views<'a>;
    type State: Trace;
    spec fn ready(self, state: &Self::State) -> bool;
    spec fn borrowed(self, state: &Self::State, at:u64, len:u64, ptr:*const u8) -> bool;

    fn read_bytes_at(self, at: u64, len: u64, state: &mut Self::State) -> (r: Result<Slice<'a>, Error>)
        requires self.ready(old(state)), old(state).terminal() is None,
        ensures self.ready(final(state)),
            final(state).calls() == old(state).calls().push((at,len)),
            elf_typed_reads::single(byte_reply(self,at,len), (at,len),
                map_ok(r, |bytes:Slice| bytes@), final(state)),
            final(state).terminal() is Some ==> len > 0 && available(self,at,len),
            r matches Ok(bytes) ==> self.image().len() <= u64::MAX &&
                bytes@.len() == len && located(self.image(), at as int, bytes@)
                && self.borrowed(final(state),at,len,bytes.pointer());

}

spec fn maybe(key: Option<Request>) -> Seq<Request> {
    match key { Some(q) => seq![q], None => Seq::empty() }
}

spec fn on(enabled: bool, at: u64, len: u64) -> Seq<Request> {
    if enabled { seq![(at, len)] } else { Seq::empty() }
}

broadcast proof fn append_assoc(a: Seq<Request>, b: Seq<Request>, c: Seq<Request>)
    ensures #[trigger] ((a + b) + c) == a + (b + c),
{ assert((a + b) + c =~= a + (b + c)); }

broadcast proof fn append_empty(a: Seq<Request>)
    ensures #[trigger] (a + Seq::<Request>::empty()) == a,
{ assert(a + Seq::<Request>::empty() =~= a); }

broadcast proof fn append_one(a: Seq<Request>, key: Request)
    ensures #[trigger] a.push(key) == a + seq![key], a.is_prefix_of(a.push(key)), a.push(key).last() == key,
{
    assert(a.push(key) =~= a + seq![key]);
    assert(a =~= a.push(key).take(a.len() as int));
}

pub(super) open spec fn structural<T>(value: Option<T>) -> Result<T,Error> {
    match value { Some(v) => Ok(v), None => Err(Error::Malformed) }
}

// Reconcile each pinned method with its pure value and whole request list.
// A read error can end the method at any nonempty prefix of that list.
spec fn finished<'a,R: Slices<'a>,T>(
    input: &R, expected: Option<T>, result: Result<T,Error>, planned: Seq<Request>,
    before: &R::State, after: &R::State,
) -> bool {
    &&& Slices::ready(*input,after)
    &&& table_driver::step_refines((structural(expected),planned),result,
        before, after, |e| read_failure(e))
}

trait TypedSlices<'a>: Slices<'a> {
    fn read_at(&self, at: u64, state: &mut Self::State) -> (r: Result<Zero, Error>)
        requires old(state).terminal() is None, Slices::ready(*self,old(state)),
        ensures finished(self, if available(*self, at, 64) { Some(zero(ImageData::image(*self), at)) } else { None },
            r, seq![(at,64u64)], old(state), final(state)),
    {
        broadcast use append_one;
        let reader = Positioned::<Self,64>(*self);
        let view = reader.read_at(at, state)?;
        proof { assert(view.bytes@.len() == 64); }
        Ok(section_zero!(native_value, view.bytes.bytes()))
    }

    fn read_slice_at<const WIDTH: usize>(&self, at: u64, count: usize, state: &mut Self::State)
        -> (r: Result<Option<Borrow<'a, WIDTH>>, Error>)
        requires old(state).terminal() is None, Slices::ready(*self,old(state)),
            count * WIDTH <= u64::MAX,
        ensures finished(self, if count * WIDTH <= usize::MAX && available(*self, at, (count * WIDTH) as u64)
            { Some(Some(count)) } else { None },
            map_ok(r, |w| count_of(w)), on(count * WIDTH <= usize::MAX, at, (count * WIDTH) as u64), old(state), final(state)),
            r matches Ok(Some(w)) ==> w.count == count && w.bytes@.len() == count * WIDTH &&
                located(ImageData::image(*self),at as int,w.bytes@) &&
                self.borrowed(final(state),at,(count * WIDTH) as u64,w.bytes.pointer()),
    {
        broadcast use append_empty, append_one;
        let reader = Positioned::<Self,WIDTH>(*self);
        Ok(Some(reader.read_slice_at(at, count, state)?))
    }

}

impl<'a,R: Slices<'a>> TypedSlices<'a> for R {}

struct SectionIndex(usize);
fn to_section_index(index: u32) -> (r: SectionIndex) ensures r == SectionIndex(index as usize) { SectionIndex(index as usize) }

trait SectionIndexExt {
    spec fn number(self) -> u16;

    fn index(self) -> (r: Option<u16>)
        ensures r == if 1 <= self.number() < 0xff00 { Some(self.number()) } else { None };

    fn is_special(self) -> (r: bool)
        ensures r == (self.number() == 0 || self.number() >= 0xff00);

    fn is_reserved(self) -> (r: bool)
        ensures r == (self.number() >= 0xff00);
}

impl SectionIndexExt for u16 {
    spec fn number(self) -> u16 { self }

    fn index(self) -> Option<u16>
    {
        assert(self.number() == self);
        include!(concat!(env!("OBJECT_ELF_FIELDS"), "/direct_index.rs"))
    }

    fn is_special(self) -> bool
    {
        assert(self.number() == self);
        include!(concat!(env!("OBJECT_ELF_FIELDS"), "/special_index.rs"))
    }

    fn is_reserved(self) -> bool
    {
        assert(self.number() == self);
        include!(concat!(env!("OBJECT_ELF_FIELDS"), "/reserved_index.rs"))
    }
}

impl Header {
    spec fn first<R: ImageData>(self, data: R) -> Option<Option<Zero>> {
        if self.e_shoff == 0 { Some(None) }
        else if self.e_shentsize == 64 && available(data, self.e_shoff, 64) {
            Some(Some(zero(data.image(), self.e_shoff)))
        } else { None }
    }

    spec fn program_count<R: ImageData>(self, data: R) -> Option<u32> {
        if self.e_phnum == 0xffff {
            match self.first(data) { Some(Some(row)) => Some(row.sh_info), _ => None }
        } else { Some(self.e_phnum as u32) }
    }

    spec fn section_count<R: ImageData>(self, data: R) -> Option<u32> {
        if self.e_shnum != 0 || self.e_shoff == 0 { Some(self.e_shnum as u32) }
        else { match self.first(data) {
            Some(Some(row)) if row.sh_size <= u32::MAX => Some(row.sh_size as u32),
            _ => None,
        } }
    }

    spec fn name_index<R: ImageData>(self, data: R) -> Option<u32> {
        match self.e_shstrndx {
            1..=0xfeff => Some(self.e_shstrndx as u32),
            0xffff => match self.first(data) { Some(Some(row)) => Some(row.sh_link), _ => None },
            _ => None,
        }
    }

    spec fn zero_read(self, extended: bool) -> Seq<Request> {
        on(extended && self.e_shoff != 0 && self.e_shentsize == 64, self.e_shoff, 64)
    }

    spec fn section_table<R:ImageData>(self, data:R) -> (Option<Option<usize>>,Seq<Request>) {
        table::<R,SECTION_WIDTH>(data,self.e_shoff,self.section_count(data),self.e_shentsize,self.zero_read(self.e_shnum == 0))
    }

    fn section_0<'a, R: Slices<'a>>(&self, endian: LittleEndian, data: &R, state: &mut R::State)
        -> (r: Result<Option<Zero>, Error>)
        requires old(state).terminal() is None, Slices::ready(*data,old(state)),
        ensures finished(data, self.first(*data), r, self.zero_read(true), old(state), final(state)),
    {
        broadcast use append_empty;
        include!(concat!(env!("OBJECT_ELF_FIELDS"), "/section_zero.rs"))
    }

    fn phnum<'a, R: Slices<'a>>(&self, endian: LittleEndian, data: &R, state: &mut R::State)
        -> (r: Result<u32, Error>)
        requires old(state).terminal() is None, Slices::ready(*data,old(state)),
        ensures finished(data, self.program_count(*data), r, self.zero_read(self.e_phnum == 0xffff),
            old(state), final(state)),
    {
        broadcast use append_empty;
        include!(concat!(env!("OBJECT_ELF_FIELDS"), "/program_count.rs"))
    }

    fn shnum<'a, R: Slices<'a>>(&self, endian: LittleEndian, data: &R, state: &mut R::State)
        -> (r: Result<u32, Error>)
        requires old(state).terminal() is None, Slices::ready(*data,old(state)),
        ensures finished(data, self.section_count(*data), r, self.zero_read(self.e_shnum == 0),
            old(state), final(state)),
    {
        broadcast use append_empty;
        include!(concat!(env!("OBJECT_ELF_FIELDS"), "/section_count.rs"))
    }

    fn shstrndx<'a, R: Slices<'a>>(&self, endian: LittleEndian, data: &R, state: &mut R::State)
        -> (r: Result<u32, Error>)
        requires old(state).terminal() is None, Slices::ready(*data,old(state)),
        ensures finished(data, self.name_index(*data), r, self.zero_read(self.e_shstrndx == 0xffff),
            old(state), final(state)),
    {
        broadcast use append_empty;
        include!(concat!(env!("OBJECT_ELF_FIELDS"), "/name_index.rs"))
    }

    fn section_strings_index<'a, R: Slices<'a>>(&self, endian: LittleEndian, data: &R, state: &mut R::State)
        -> (r: Result<SectionIndex, Error>)
        requires old(state).terminal() is None, Slices::ready(*data,old(state)),
        ensures finished(data, match self.name_index(*data) { Some(i) => Some(SectionIndex(i as usize)), None => None },
            r, self.zero_read(self.e_shstrndx == 0xffff), old(state), final(state)),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/section_strings_index.rs")) }

    fn section_headers<'a, R: Slices<'a>>(&self, endian: LittleEndian, data: &R, state: &mut R::State)
        -> (r: Result<Option<Borrow<'a, 64>>, Error>)
        requires old(state).terminal() is None, Slices::ready(*data,old(state)),
        ensures finished(data,self.section_table(*data).0,map_ok(r, |w| count_of(w)),self.section_table(*data).1,old(state),final(state)),
            r matches Ok(Some(w)) ==> w.bytes@.len() == 64 * w.count &&
                located(ImageData::image(*data),self.e_shoff as int,w.bytes@) &&
                data.borrowed(final(state),self.e_shoff,(64*w.count) as u64,w.bytes.pointer()),
    {
        broadcast use append_assoc, append_empty;
        include!(concat!(env!("OBJECT_ELF_FIELDS"), "/section_table.rs"))
    }
}

spec fn count_of<const WIDTH:usize>(borrowed: Option<Borrow<'_,WIDTH>>) -> Option<usize> {
    match borrowed { Some(w) => Some(w.count), None => None }
}

// An absent table issues nothing. Otherwise resolve its count first, then
// request the nonempty table at the validated wire stride and byte length.
spec fn table<R:ImageData,const WIDTH:usize>(data:R, at:u64, count:Option<u32>, stride:u16, prefix:Seq<Request>)
    -> (Option<Option<usize>>,Seq<Request>)
{
    if at == 0 { (Some(None),Seq::empty()) }
    else { match count {
        Some(0) => (Some(None),prefix),
        Some(n) if stride == WIDTH && n * WIDTH <= usize::MAX && n * WIDTH <= u64::MAX => {
            let len = (n * WIDTH) as u64;
            let found = if available(data,at,len) {
                Some(Some(n as usize))
            } else { None };
            (found,prefix + seq![(at,len)])
        },
        _ => (None,prefix),
    } }
}

pub(super) struct WireTables<R> { pub(super) header: Header, pub(super) data: R }

spec fn name_payload<'a, R: Slices<'a>>(s: &WireTables<R>) -> Option<Request> {
    match (s.section_rows().0, s.index().0) {
        (Ok(rows), Ok(i)) if i < rows.len() => elf_wire_rows::file_range(rows[i as int].0@),
        _ => None,
    }
}

// The possible windows include only the selected name table. Rejection can
// stop before a window is reached, and equal coordinates count once.
pub(super) closed spec fn requests<'a, R: Slices<'a>>(s: &WireTables<R>) -> Set<Request> {
    let h = s.header;
    let sections = match h.section_count(s.data) { Some(n) => n, None => 0u32 };
    let fixed = set![(0u64, 64u64), (h.e_shoff, 64u64), (h.e_shoff, (64 * sections) as u64)];
    match name_payload(s) { Some(key) => fixed.insert(key), None => fixed }
}

pub(super) proof fn request_bound<'a, R: Slices<'a>>(source: &WireTables<R>)
    ensures requests(source).len() <= 4, requests(source).contains((0u64,64u64)),
{}

impl WireRow {
    fn data<'a, R: Slices<'a>>(&self, endian: elf_wire_rows::LittleEndian, data: &R, state: &mut R::State)
        -> (r: Result<&'a [u8], Error>)
        requires old(state).terminal() is None, Slices::ready(*data,old(state)),
        ensures finished(data, match elf_wire_rows::file_range(self.0@) {
            None => { let nothing:&[u8] = &[]; Some(nothing@) },
            Some((at, len)) => as_option(byte_reply(*data,at,len)),
        }, map_ok(r, |bytes:&[u8]| bytes@), maybe(elf_wire_rows::file_range(self.0@)), old(state), final(state)),
    {
        broadcast use append_empty;
        broadcast use append_one;
        include!(concat!(env!("OBJECT_ELF_FIELDS"), "/row_data.rs"))
    }
}

impl<'a, R: Slices<'a>> table_driver::Source<'a> for WireTables<R> {
    type Error = Error;
    type Raw = WireRow;
    type State = R::State;

    open spec fn ready(&self, state: &Self::State) -> bool {
        Slices::ready(self.data,state)
    }

    closed spec fn section_rows(&self) -> Observation<Seq<WireRow>,Error> {
        let (table,reads) = self.header.section_table(self.data);
        let rows = match table {
            Some(None) => { let no_rows:&[WireRow] = &[]; Ok(no_rows@) },
            Some(Some(n)) => Ok(rows(self.data.image().subrange(self.header.e_shoff as int,self.header.e_shoff + 64 * n), n)),
            None => structural(None),
        };
        (rows,reads)
    }

    closed spec fn index(&self) -> Observation<usize,Error> {
        let index = self.header.name_index(self.data);
        (structural(match index { Some(i) => Some(i as usize), None => None }),
            self.header.zero_read(self.header.e_shstrndx == 0xffff))
    }

    closed spec fn row_kind(&self, row: WireRow) -> RowKind {
        RowKind {kind:spec_u32_from_le_bytes(row.0@.subrange(4, 8)),
            compressed: spec_u64_from_le_bytes(row.0@.subrange(8, 16)) & 0x800 != 0}
    }

    closed spec fn string_bytes(&self, row: WireRow) -> Observation<Seq<u8>,Error> {
        let region = elf_wire_rows::file_range(row.0@);
        let bytes = match region {
            None => { let nothing:&[u8] = &[]; Ok(nothing@) },
            Some((at,len)) => byte_reply(self.data,at,len),
        };
        (bytes,maybe(region))
    }

    closed spec fn resolved_program_count(&self) -> Observation<u32,Error> {
        let header = self.header;
        (structural(header.program_count(self.data)), header.zero_read(header.e_phnum == 0xffff))
    }

    open spec fn read_failure(error: Error) -> Option<ReadFailure> { read_failure(error) }
    closed spec fn format_error() -> Error { Error::Malformed }
    closed spec fn compressed_names_error() -> Error { Error::CompressedNames }

    fn sections(&self, state: &mut Self::State) -> Result<&'a [WireRow], Error> {
        include!(concat!(env!("NATIVE_ELF_EDITOR"), "/sections.rs"))
    }

    fn name_index(&self, state: &mut Self::State) -> Result<usize, Error> {
        include!(concat!(env!("NATIVE_ELF_EDITOR"), "/name_index.rs"))
    }

    fn kind(&self, row: &WireRow) -> RowKind {
        include!(concat!(env!("NATIVE_ELF_EDITOR"), "/kind.rs"))
    }

    fn strings(&self, row: &WireRow, state: &mut Self::State) -> Result<&'a [u8], Error> {
        include!(concat!(env!("NATIVE_ELF_EDITOR"), "/strings.rs"))
    }

    fn program_count(&self, state: &mut Self::State) -> Result<u32, Error> {
        include!(concat!(env!("NATIVE_ELF_EDITOR"), "/program_count.rs"))
    }

    fn malformed(&self) -> Error {
        include!(concat!(env!("NATIVE_ELF_EDITOR"), "/malformed.rs"))
    }
    fn compressed_names(&self) -> Error {
        include!(concat!(env!("NATIVE_ELF_EDITOR"), "/compressed_names.rs"))
    }
}

// Rejection consumes a prefix of the healthy itinerary. Only the final
// request in that prefix can supply a terminal positioned failure.
pub(super) open spec fn permitted<'a,R: Slices<'a>>(s: &WireTables<R>, calls: Seq<Request>) -> bool {
    forall|i:int| 0 <= i < calls.len() ==> requests(s).contains(#[trigger] calls[i])
}

pub(super) open spec fn trace_law<'a,R: Slices<'a>>(s: &WireTables<R>, calls: Seq<Request>, terminal: Terminal) -> bool {
    &&& calls.len() <= 6
    &&& permitted(s,calls)
    &&& terminal matches Some((key,_)) ==> calls.len() > 0 && calls.last() == key
}

broadcast proof fn permitted_append<'a,R:Slices<'a>>(s: &WireTables<R>, a:Seq<Request>, b:Seq<Request>)
    requires permitted(s,a), permitted(s,b),
    ensures #[trigger] permitted(s,a+b),
{
    assert forall|i:int| 0 <= i < (a+b).len() implies requests(s).contains(#[trigger] (a+b)[i]) by {
        if i < a.len() { assert((a+b)[i] == a[i]); }
        else { assert((a+b)[i] == b[i-a.len()]); }
    }
}

pub(super) proof fn structural_trace<'a,R:Slices<'a>>(s: &WireTables<R>, h: Declared)
    requires s.data.size() >= 64,
    ensures trace_law(s,table_driver::inspection(s,h,seq![(0u64,64u64)]).1,None),
{
    broadcast use permitted_append;
    let header = seq![(0u64,64u64)];
    request_bound(s);
    assert(permitted(s,header));
    let rows = s.section_rows();
    let index = s.index();
    assert(permitted(s,rows.1) && rows.1.len() <= 2);
    assert(permitted(s,index.1) && index.1.len() <= 1);
    if let (Ok(rs), Ok(i)) = (rows.0,index.0) {
        if 0 < i < rs.len() {
            let strings = s.string_bytes(rs[i as int]);
            assert(permitted(s,strings.1) && strings.1.len() <= 1);
        }
    }
    let programs = s.resolved_program_count().1;
    assert(permitted(s,programs) && programs.len() <= 1);
}

// The physical shape accepted by the metadata reader. Counts and indices
// use object's extended numbering. Payload isolation belongs to the planner.
pub(super) closed spec fn valid<R:ImageData>(h:Header, data:R, header_size:u64) -> bool {
    let image = data.image();
    let n = h.section_count(data)->Some_0;
    let i = h.name_index(data)->Some_0;
    let first = elf_wire_rows::row_at(image,h.e_shoff,0);
    let strings = elf_wire_rows::row_at(image,h.e_shoff,i as int);
    let (at,len) = elf_wire_rows::file_range(strings)->Some_0;
    &&& header_size >= 64 && h.e_shnum < 0xff00
    &&& h.section_count(data) is Some && h.e_shoff != 0 && h.e_shentsize == 64
    &&& 64 * n <= usize::MAX && h.e_shoff + 64 * n <= image.len()
    &&& h.name_index(data) is Some && 0 < i < n
    &&& spec_u32_from_le_bytes(first.subrange(4,8)) == 0
    &&& spec_u32_from_le_bytes(strings.subrange(4,8)) == 3
    &&& spec_u64_from_le_bytes(strings.subrange(8,16)) & 0x800 == 0
    &&& at + len <= image.len() && table_driver::terminated(image.subrange(at as int,at+len))
    &&& h.program_count(data) matches Some(m) && (m == 0) == (h.e_phoff == 0)
        && (m == 0 || h.e_phentsize == 56) && h.e_phoff + 56 * m <= image.len()
}

pub(super) proof fn inspection_law<'a,R:Slices<'a>>(s:&WireTables<R>, shape:Declared)
    requires shape.file_size == s.data.size() == s.data.image().len(),
        shape.direct_sections == s.header.e_shnum, shape.section_offset == s.header.e_shoff,
        shape.program_offset == s.header.e_phoff, shape.program_stride == s.header.e_phentsize,
    ensures table_driver::inspection(s,shape,seq![(0u64,64u64)]).0.is_ok()
        == valid(s.header,s.data,shape.header_size),
        table_driver::inspection(s,shape,seq![(0u64,64u64)]).0 matches Ok(t) ==>
            t.0.header_size == shape.header_size && from_image(s.header,s.data,t),
{
    let h = s.header;
    let image = s.data.image();
    if let Some(Some(n)) = h.section_table(s.data).0 {
        let section = image.subrange(h.e_shoff as int,h.e_shoff + 64*n);
        let rs = rows(section,n);
        partition(section,n);
        assert forall|i:int| 0 <= i < n implies
            (#[trigger] rs[i]).0@ == elf_wire_rows::row_at(image,h.e_shoff,i) by {
            crate::file_bytes::subregion(image,h.e_shoff as int,section,64*i,rs[i].0@);
        }
    }
}

pub(super) closed spec fn from_image<R: ImageData>(header: Header, data: R, t: TableValues<WireRow>) -> bool {
    let (headers, rows, names) = t;
    let (offset, len) = headers.section_headers;
    let index = header.name_index(data)->Some_0 as int;
    let (at, size) = elf_wire_rows::file_range(rows[index].0@)->Some_0;
    let image = data.image();
    &&& headers.size == image.len() && header.section_count(data) == Some(rows.len() as u32)
    &&& offset == header.e_shoff && len == 64 * rows.len() && offset + len <= image.len()
    &&& header.program_count(data) matches Some(n) &&
        (header.e_phoff == 0) == (n == 0) &&
        (n != 0 ==> header.e_phentsize == 56) &&
        headers.program_headers == (header.e_phoff, (56 * n as u64) as u64) &&
        header.e_phoff + 56 * n <= image.len()
    &&& forall|i: int| 0 <= i < rows.len() ==>
        (#[trigger] rows[i]).0@ == elf_wire_rows::row_at(image, offset, i)
    &&& header.name_index(data) is Some && 0 < index < rows.len()
    &&& names.len() == size && located(image, at as int, names)
}

proof fn admitted_name<'a, R: Slices<'a>>(image: Seq<u8>, header: Header, data: R, t: Tables<'a, WireRow>, i: int)
    requires image == data.image(), from_image(header, data, table_driver::table_values(t)),
        0 <= i < t.rows.len(),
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

include!(concat!(env!("OBJECT_ELF_FIELDS"), "/table_fields.rs"));
