//! Resolve the locked ELF reader's table coordinates over a positioned source.

use crate::{
    elf::Tables,
    elf_typed_reads::{self, Bytes, Positioned},
    elf_wire_rows::{self, WireRow},
    file_bytes::located,
    metadata_cache::history::ReadFailure,
    table_driver::{self, Declared, Observation, RowKind, Source, Terminal, Trace},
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
const PROGRAM_WIDTH: usize = 56;

#[derive(Clone, Copy)]
struct Window<'a, const WIDTH: usize> { offset: u64, count: usize, bytes: &'a [u8] }

#[derive(Clone, Copy)]
pub(super) enum Error { Format(&'static str), Io(ReadFailure) }

// Preserve object's constructor spelling in source-extracted methods.
#[allow(non_snake_case)]
pub(super) fn Error(message: &'static str) -> (r: Error) ensures r == Error::Format(message) { Error::Format(message) }

pub(super) open spec fn read_failure(error: Error) -> Option<ReadFailure> {
    match error { Error::Io(e) => Some(e), _ => None }
}

pub(super) open spec fn io<T>(r: Result<T, Error>) -> Option<ReadFailure> {
    match r { Err(e) => read_failure(e), _ => None }
}

pub(super) open spec fn failure(read_fault: Option<ReadFailure>, message: &'static str) -> Error {
    match read_fault { Some(e) => Error::Io(e), None => Error::Format(message) }
}

// The native reader supplies unit to object and retains its I/O error in a
// separate cell. Carry the same provenance beside the failed read in this proof.
pub(super) trait ReadError<T>: Sized {
    spec fn value(self) -> Option<T>;
    open spec fn read_fault(self) -> Option<ReadFailure> { None }
    fn read_error(self, message: &'static str) -> (r: Result<T, Error>)
        ensures r == match self.value() { Some(value) => Ok(value), None => Err(failure(self.read_fault(), message)) };
}

impl<T> ReadError<T> for Option<T> {
    open spec fn value(self) -> Option<T> { self }
    open spec fn read_fault(self) -> Option<ReadFailure> { None }
    fn read_error(self, message: &'static str) -> Result<T, Error> {
        assert(self.value() == self && self.read_fault() is None);
        match self { Some(v) => Ok(v), None => Err(Error::Format(message)) }
    }
}

impl<T> ReadError<T> for Result<T, Error> {
    open spec fn value(self) -> Option<T> { as_option(self) }
    open spec fn read_fault(self) -> Option<ReadFailure> { io(self) }
    fn read_error(self, message: &'static str) -> Result<T, Error> {
        assert(self.value() == as_option(self) && self.read_fault() == io(self));
        match self { Ok(v) => Ok(v), Err(Error::Io(e)) => Err(Error::Io(e)), _ => Err(Error(message)) }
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

pub(super) trait Reader: ImageData {
    type State: Trace;
    spec fn ready(self, allowed: Set<Request>, state: &Self::State) -> bool;
}

pub(super) open spec fn available<R: ImageData>(data: R, at: u64, len: u64) -> bool {
    at + len <= data.size()
}

pub(super) open spec fn zero(image: Seq<u8>, offset: u64) -> Zero {
    let row = image.subrange(offset as int, offset + 64);
    Zero {
        sh_size: spec_u64_from_le_bytes(row.subrange(32, 40)),
        sh_link: spec_u32_from_le_bytes(row.subrange(40, 44)),
        sh_info: spec_u32_from_le_bytes(row.subrange(44, 48)),
    }
}

// The native Kani table and payload checks establish the typed borrow bridge.
// These contracts carry coordinates, not just equality of equally spelled bytes.
pub(super) trait Views<'a>: ImageData {
    fn byte_base(bytes: &[u8]) -> *const u8;
    spec fn rows(bytes: &'a [u8], count: usize) -> &'a [WireRow];
    spec fn bytes(self, at: u64, len: u64) -> &'a [u8];

    proof fn rows_at(bytes: &'a [u8], count: usize)
        requires bytes.len() == 64 * count,
        ensures Self::rows(bytes, count).len() == count,
            forall|i: int| 0 <= i < count ==>
                (#[trigger] Self::rows(bytes, count)@[i]).0@ == bytes@.subrange(64 * i, 64 * (i + 1));

    proof fn bytes_at(self, at: u64, len: u64)
        requires available(self, at, len), at + len <= self.image().len(),
        ensures self.bytes(at, len).len() == len, located(self.image(), at as int, self.bytes(at, len)@);

    fn cast_rows(bytes: &'a [u8], count: usize) -> (r: &'a [WireRow])
        requires bytes.len() == 64 * count,
        ensures r == Self::rows(bytes, count), r.len() == count;
}

pub(super) trait Slices<'a>: Reader + Views<'a> {
    fn read_bytes_at(self, at: u64, len: u64, state: &mut Self::State, Ghost(allowed): Ghost<Set<Request>>) -> (r: Result<&'a [u8], Error>)
        requires self.ready(allowed, old(state)), allowed.contains((at,len)), old(state).terminal() is None,
        ensures self.ready(allowed, final(state)),
            final(state).calls() == old(state).calls().push((at,len)),
            elf_typed_reads::single(reply_at(self,at,len), (at,len), r, final(state), |e| read_failure(e)),
            final(state).terminal() is Some ==> len > 0 && available(self,at,len),
            r matches Ok(bytes) ==> self.image().len() <= u64::MAX &&
                bytes.len() == len && located(self.image(), at as int, bytes@);

}

pub(super) open spec fn reply_at<'a, R: Views<'a>>(source: R, at: u64, len: u64) -> Result<&'a [u8], Error> {
    if available(source, at, len) { Ok(source.bytes(at, len)) }
    else { Err(Error::Format("metadata bytes unavailable")) }
}

pub(super) struct Raw<R> { pub(super) source: R, pub(super) allowed: Ghost<Set<Request>> }

impl<'a, R: Slices<'a>> Bytes<'a> for Raw<R> {
    type Error = Error;
    open spec fn image(&self) -> Seq<u8> { self.source.image() }
    type State = R::State;
    open spec fn ready(&self, state: &Self::State) -> bool { self.source.ready(self.allowed@,state) }
    open spec fn permitted(&self, at: u64, len: u64) -> bool { self.allowed@.contains((at,len)) }
    open spec fn reply(&self, at: u64, len: u64) -> Result<&'a [u8], Error> { reply_at(self.source, at, len) }
    open spec fn read_failure(error: Error) -> Option<ReadFailure> { read_failure(error) }
    open spec fn overflow_error() -> Error { Error::Format("metadata byte count overflow") }
    fn byte_base(bytes: &[u8]) -> *const u8 { R::byte_base(bytes) }
    fn overflow() -> Error { Error::Format("metadata byte count overflow") }

    fn read_bytes_at(&self, at: u64, len: u64, state: &mut Self::State) -> Result<&'a [u8], Error> {
        self.source.read_bytes_at(at, len, state, self.allowed)
    }
}

pub(super) type Request = (u64, u64);

// Give each pinned dependency method only its possible positioned reads.
// All copies of the native ReadRef borrow the same underlying cache state.
struct Scoped<R> { inner: R, permitted: Ghost<Set<Request>> }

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

spec fn structural<T>(value: Option<T>) -> Result<T,Error> {
    match value { Some(v) => Ok(v), None => Err(Error::Format("malformed ELF")) }
}

spec fn normalize<T>(r: Result<T,Error>) -> Result<T,Error> {
    match r { Err(Error::Format(_)) => structural(None), _ => r }
}

// Reconcile each pinned method with its pure value and whole request list.
// A read error can end the method at any nonempty prefix of that list.
spec fn finished<R: Reader, T>(
    input: &Scoped<R>, expected: Option<T>, result: Result<T,Error>, planned: Seq<Request>,
    before: &R::State, after: &R::State,
) -> bool {
    &&& input.inner.ready(input.permitted@, after)
    &&& table_driver::step_refines((structural(expected),planned),normalize(result),
        before, after, |e| read_failure(e))
}

impl<R: Reader> Scoped<R> {
    fn read_at<'a>(&self, at: u64, state: &mut R::State) -> (r: Result<Zero, Error>) where R: Slices<'a>
        requires old(state).terminal() is None, self.inner.ready(self.permitted@, old(state)),
            self.permitted@.contains((at, 64u64)),
        ensures finished(self, if available(self.inner, at, 64) { Some(zero(self.inner.image(), at)) } else { None },
            r, seq![(at,64u64)], old(state), final(state)),
    {
        broadcast use append_one;
        let reader = Positioned::<_, 64>(Raw { source: self.inner, allowed: self.permitted });
        let view = reader.read_at(at, state)?;
        proof { assert(view.bytes@.len() == 64); }
        Ok(Zero {
            sh_size: u64::from_le_bytes(elf_wire_rows::word(view.bytes, 32)),
            sh_link: u32::from_le_bytes(elf_wire_rows::word(view.bytes, 40)),
            sh_info: u32::from_le_bytes(elf_wire_rows::word(view.bytes, 44)),
        })
    }

    fn read_slice_at<'a, const WIDTH: usize>(&self, at: u64, count: usize, state: &mut R::State)
        -> (r: Result<Option<Window<'a, WIDTH>>, Error>) where R: Slices<'a>
        requires old(state).terminal() is None, self.inner.ready(self.permitted@, old(state)),
            count * WIDTH <= u64::MAX, self.permitted@.contains((at, (count * WIDTH) as u64)),
        ensures finished(self, if count * WIDTH <= usize::MAX && available(self.inner, at, (count * WIDTH) as u64)
            { Some(Some(window_at::<R, WIDTH>(self.inner, at, count))) } else { None },
            r, on(count * WIDTH <= usize::MAX, at, (count * WIDTH) as u64), old(state), final(state)),
            r matches Ok(Some(w)) ==> w.bytes.len() == count * WIDTH,
    {
        broadcast use append_empty, append_one;
        let reader = Positioned::<_, WIDTH>(Raw { source: self.inner, allowed: self.permitted });
        let view = reader.read_slice_at(at, count, state)?;
        Ok(Some(Window { offset: at, count: view.count, bytes: view.bytes }))
    }

    fn read_bytes_at<'a>(&self, at: u64, len: u64, state: &mut R::State)
        -> (r: Result<&'a [u8], Error>) where R: Slices<'a>
        requires old(state).terminal() is None, self.inner.ready(self.permitted@, old(state)),
            self.permitted@.contains((at, len)),
        ensures finished(self, as_option(reply_at(self.inner, at, len)), r,
            seq![(at,len)], old(state), final(state)),
    {
        broadcast use append_one;
        self.inner.read_bytes_at(at, len, state, self.permitted)
    }
}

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

    spec fn zero_read(self, extended: bool) -> Seq<Request> {
        on(extended && self.e_shoff != 0 && self.e_shentsize == 64, self.e_shoff, 64)
    }

    spec fn section_table<'a,R:Slices<'a>>(self, data:R) -> (Option<Option<Window<'a,64>>>,Seq<Request>) {
        table(data,self.e_shoff,self.section_count(data),self.e_shentsize,self.zero_read(self.e_shnum == 0))
    }

    spec fn program_table<'a,R:Slices<'a>>(self, data:R) -> (Option<Option<Window<'a,56>>>,Seq<Request>) {
        table(data,self.e_phoff,self.program_count(data),self.e_phentsize,self.zero_read(self.e_phnum == 0xffff))
    }

    fn section_0<'a, R: Slices<'a>>(&self, endian: LittleEndian, data: &Scoped<R>, state: &mut R::State)
        -> (r: Result<Option<Zero>, Error>)
        requires old(state).terminal() is None, data.inner.ready(data.permitted@, old(state)),
            data.permitted@.contains((self.e_shoff, 64u64)),
        ensures finished(data, self.first(data.inner), r, self.zero_read(true), old(state), final(state)),
    {
        broadcast use append_empty;
        include!(concat!(env!("OBJECT_ELF_FIELDS"), "/section_zero.rs"))
    }

    fn phnum<'a, R: Slices<'a>>(&self, endian: LittleEndian, data: &Scoped<R>, state: &mut R::State)
        -> (r: Result<u32, Error>)
        requires old(state).terminal() is None, data.inner.ready(data.permitted@, old(state)),
            data.permitted@.contains((self.e_shoff, 64u64)),
        ensures finished(data, self.program_count(data.inner), r, self.zero_read(self.e_phnum == 0xffff),
            old(state), final(state)),
    {
        broadcast use append_empty;
        include!(concat!(env!("OBJECT_ELF_FIELDS"), "/program_count.rs"))
    }

    fn shnum<'a, R: Slices<'a>>(&self, endian: LittleEndian, data: &Scoped<R>, state: &mut R::State)
        -> (r: Result<u32, Error>)
        requires old(state).terminal() is None, data.inner.ready(data.permitted@, old(state)),
            data.permitted@.contains((self.e_shoff, 64u64)),
        ensures finished(data, self.section_count(data.inner), r, self.zero_read(self.e_shnum == 0),
            old(state), final(state)),
    {
        broadcast use append_empty;
        include!(concat!(env!("OBJECT_ELF_FIELDS"), "/section_count.rs"))
    }

    fn shstrndx<'a, R: Slices<'a>>(&self, endian: LittleEndian, data: &Scoped<R>, state: &mut R::State)
        -> (r: Result<u32, Error>)
        requires old(state).terminal() is None, data.inner.ready(data.permitted@, old(state)),
            data.permitted@.contains((self.e_shoff, 64u64)),
        ensures finished(data, self.name_index(data.inner), r, self.zero_read(self.e_shstrndx == 0xffff),
            old(state), final(state)),
    {
        broadcast use append_empty;
        include!(concat!(env!("OBJECT_ELF_FIELDS"), "/name_index.rs"))
    }

    fn section_strings_index<'a, R: Slices<'a>>(&self, endian: LittleEndian, data: &Scoped<R>, state: &mut R::State)
        -> (r: Result<SectionIndex, Error>)
        requires old(state).terminal() is None, data.inner.ready(data.permitted@, old(state)),
            data.permitted@.contains((self.e_shoff, 64u64)),
        ensures finished(data, match self.name_index(data.inner) { Some(i) => Some(SectionIndex(i as usize)), None => None },
            r, self.zero_read(self.e_shstrndx == 0xffff), old(state), final(state)),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/section_strings_index.rs")) }

    fn program_headers<'a, R: Slices<'a>>(&self, endian: LittleEndian, data: &Scoped<R>, state: &mut R::State)
        -> (r: Result<Option<Window<'a, 56>>, Error>)
        requires old(state).terminal() is None, data.inner.ready(data.permitted@, old(state)),
            data.permitted@.contains((self.e_shoff, 64u64)),
            self.program_count(data.inner) matches Some(n) ==> data.permitted@.contains((self.e_phoff, (n * 56) as u64)),
        ensures finished(data,self.program_table(data.inner).0,r,self.program_table(data.inner).1,old(state),final(state)),
    {
        broadcast use append_assoc, append_empty;
        include!(concat!(env!("OBJECT_ELF_FIELDS"), "/program_table.rs"))
    }

    fn section_headers<'a, R: Slices<'a>>(&self, endian: LittleEndian, data: &Scoped<R>, state: &mut R::State)
        -> (r: Result<Option<Window<'a, 64>>, Error>)
        requires old(state).terminal() is None, data.inner.ready(data.permitted@, old(state)),
            data.permitted@.contains((self.e_shoff, 64u64)),
            self.section_count(data.inner) matches Some(n) ==> data.permitted@.contains((self.e_shoff, (n * 64) as u64)),
        ensures finished(data,self.section_table(data.inner).0,r,self.section_table(data.inner).1,old(state),final(state)),
            r matches Ok(Some(w)) ==> w.bytes.len() == 64 * w.count,
    {
        broadcast use append_assoc, append_empty;
        include!(concat!(env!("OBJECT_ELF_FIELDS"), "/section_table.rs"))
    }
}

spec fn window_at<'a,R:Slices<'a>,const WIDTH:usize>(data:R, offset:u64, count:usize) -> Window<'a,WIDTH> {
    Window { offset,count,bytes:data.bytes(offset,(count * WIDTH) as u64) }
}

// An absent table issues nothing. Otherwise resolve its count first, then
// request the nonempty table at the validated wire stride and byte length.
spec fn table<'a,R:Slices<'a>,const WIDTH:usize>(data:R, at:u64, count:Option<u32>, stride:u16, prefix:Seq<Request>)
    -> (Option<Option<Window<'a,WIDTH>>>,Seq<Request>)
{
    if at == 0 { (Some(None),Seq::empty()) }
    else { match count {
        Some(0) => (Some(None),prefix),
        Some(n) if stride == WIDTH && n * WIDTH <= usize::MAX && n * WIDTH <= u64::MAX => {
            let len = (n * WIDTH) as u64;
            let found = if available(data,at,len) {
                Some(Some(window_at::<R,WIDTH>(data,at,n as usize)))
            } else { None };
            (found,prefix + seq![(at,len)])
        },
        _ => (None,prefix),
    } }
}

pub(super) open spec fn header_fields(raw: Seq<u8>) -> Header {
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

pub(super) open spec fn declared(size: u64, raw: Seq<u8>) -> Declared {
    let header = header_fields(raw);
    Declared {file_size:size, header_size:spec_u16_from_le_bytes(raw.subrange(52, 54)) as u64,
        section_offset:header.e_shoff, direct_sections:header.e_shnum, program_offset:header.e_phoff}
}

pub(super) struct WireTables<R> { pub(super) header: Header, pub(super) data: R }

spec fn name_payload<'a, R: Slices<'a>>(s: &WireTables<R>) -> Option<Request> {
    match (s.section_rows().0, s.index().0) {
        (Ok(rows), Ok(i)) if i < rows.len() => elf_wire_rows::file_range(rows@[i as int].0@),
        _ => None,
    }
}

// Include the selected string row only. Structural rejection can stop the
// driver before any of these permissions is used, and equal coordinates share one key.
pub(super) closed spec fn requests<'a, R: Slices<'a>>(s: &WireTables<R>) -> Set<Request> {
    let h = s.header;
    let sections = match h.section_count(s.data) { Some(n) => n, None => 0u32 };
    let programs = match h.program_count(s.data) { Some(n) => n, None => 0u32 };
    let fixed = set![(0u64, 64u64), (h.e_shoff, 64u64), (h.e_shoff, (64 * sections) as u64),
                     (h.e_phoff, (56 * programs) as u64)];
    match name_payload(s) { Some(key) => fixed.insert(key), None => fixed }
}

pub(super) proof fn request_bound<'a, R: Slices<'a>>(source: &WireTables<R>)
    ensures requests(source).len() <= 5, requests(source).contains((0u64,64u64)),
{}

impl<R> WireTables<R> {
    fn reader<'a>(&self) -> (r: Scoped<R>) where R: Slices<'a>
        ensures r.inner == self.data, r.permitted@ == requests(self),
    { Scoped { inner: self.data, permitted: Ghost(requests(self)) } }
}

impl WireRow {
    fn data<'a, R: Slices<'a>>(&self, endian: elf_wire_rows::LittleEndian, data: &Scoped<R>, state: &mut R::State)
        -> (r: Result<&'a [u8], Error>)
        requires old(state).terminal() is None, data.inner.ready(data.permitted@, old(state)),
            elf_wire_rows::file_range(self.0@) matches Some((at, len)) ==> data.permitted@.contains((at,len)),
        ensures finished(data, match elf_wire_rows::file_range(self.0@) {
            None => Some::<&[u8]>(&[]),
            Some((at, len)) => as_option(reply_at(data.inner, at, len)),
        }, r, maybe(elf_wire_rows::file_range(self.0@)), old(state), final(state)),
    {
        broadcast use append_empty;
        include!(concat!(env!("OBJECT_ELF_FIELDS"), "/row_data.rs"))
    }
}

fn structural_or_io(e: Error) -> (r: Error)
    ensures r == failure(io(Err::<(), Error>(e)), "malformed ELF"),
{
    match e { Error::Io(read_fault) => Error::Io(read_fault), Error::Format(_) => Error("malformed ELF") }
}

impl<'a, R: Slices<'a>> table_driver::Source<'a> for WireTables<R> {
    type Error = Error;
    type Raw = WireRow;
    type State = R::State;

    open spec fn ready(&self, state: &Self::State) -> bool {
        self.data.ready(requests(self), state)
    }

    closed spec fn section_rows(&self) -> Observation<&'a [WireRow],Error> {
        let (table,reads) = self.header.section_table(self.data);
        let rows: Result<&[WireRow],Error> = match table {
            Some(None) => Ok(&[]),
            Some(Some(w)) => Ok(R::rows(w.bytes, w.count)),
            None => structural(None),
        };
        (rows,reads)
    }

    closed spec fn index(&self) -> Observation<usize,Error> {
        let index = self.header.name_index(self.data);
        (structural(match index { Some(i) => Some(i as usize), None => None }),
            self.header.zero_read(self.header.e_shstrndx == 0xffff))
    }

    closed spec fn row_kind(&self, row: &WireRow) -> RowKind {
        RowKind {kind:spec_u32_from_le_bytes(row.0@.subrange(4, 8)),
            compressed: spec_u64_from_le_bytes(row.0@.subrange(8, 16)) & 0x800 != 0}
    }

    closed spec fn string_bytes(&self, row: &WireRow) -> Observation<&'a [u8],Error> {
        let region = elf_wire_rows::file_range(row.0@);
        let bytes: Result<&[u8],Error> = match region {
            None => Ok(&[]),
            Some((at,len)) if available(self.data,at,len) => Ok(self.data.bytes(at,len)),
            _ => structural(None),
        };
        (bytes,maybe(region))
    }

    closed spec fn resolved_program_count(&self) -> Observation<u32,Error> {
        let h = self.header;
        (structural(h.program_count(self.data)),h.zero_read(h.e_phnum == 0xffff))
    }

    closed spec fn program_bytes(&self) -> Observation<u64,Error> {
        let (table,reads) = self.header.program_table(self.data);
        let bytes = match table {
            Some(None) => Ok(0),
            Some(Some(w)) => Ok((56 * w.count) as u64),
            None => structural(None),
        };
        (bytes,reads)
    }

    open spec fn read_failure(error: Error) -> Option<ReadFailure> { read_failure(error) }
    closed spec fn format_error() -> Error { Error::Format("malformed ELF") }
    closed spec fn compressed_names_error() -> Error { Error::Format("compressed ELF section names") }

    fn sections(&self, state: &mut Self::State) -> Result<&'a [WireRow], Error> {
        let cursor = self.reader();
        let result = self.header.section_headers(LittleEndian, &cursor, state);
        match result {
            Ok(None) => Ok(&[]),
            Ok(Some(w)) => Ok(R::cast_rows(w.bytes, w.count)),
            Err(e) => Err(structural_or_io(e)),
        }
    }

    fn name_index(&self, state: &mut Self::State) -> Result<usize, Error> {
        let cursor = self.reader();
        let result = self.header.section_strings_index(LittleEndian, &cursor, state);
        match result {
            Ok(i) => Ok(i.0),
            Err(e) => Err(structural_or_io(e)),
        }
    }

    fn kind(&self, row: &WireRow) -> RowKind {
        RowKind {kind:row.sh_type(elf_wire_rows::LittleEndian),
            compressed:row.sh_flags(elf_wire_rows::LittleEndian) & 0x800 != 0}
    }

    fn strings(&self, row: &WireRow, state: &mut Self::State) -> Result<&'a [u8], Error> {
        let cursor = self.reader();
        let result = row.data(elf_wire_rows::LittleEndian, &cursor, state);
        match result {
            Ok(bytes) => Ok(bytes),
            Err(e) => Err(structural_or_io(e)),
        }
    }

    fn program_count(&self, state: &mut Self::State) -> Result<u32, Error> {
        let cursor = self.reader();
        let result = self.header.phnum(LittleEndian, &cursor, state);
        match result {
            Ok(n) => Ok(n),
            Err(e) => Err(structural_or_io(e)),
        }
    }

    fn programs(&self, state: &mut Self::State) -> Result<u64, Error> {
        let cursor = self.reader();
        let result = self.header.program_headers(LittleEndian, &cursor, state);
        match result {
            Ok(None) => Ok(0),
            Ok(Some(w)) => Ok(56 * w.count as u64),
            Err(e) => Err(structural_or_io(e)),
        }
    }

    fn malformed(&self) -> Error { Error("malformed ELF") }
    fn compressed_names(&self) -> Error { Error("compressed ELF section names") }
}

// Rejection consumes a prefix of the healthy itinerary. Only the final
// request in that prefix can supply a terminal positioned failure.
spec fn permitted<'a,R: Slices<'a>>(s: &WireTables<R>, calls: Seq<Request>) -> bool {
    forall|i:int| 0 <= i < calls.len() ==> requests(s).contains(#[trigger] calls[i])
}

pub(super) open spec fn trace_law<'a,R: Slices<'a>>(s: &WireTables<R>, calls: Seq<Request>, terminal: Terminal) -> bool {
    &&& calls.len() <= 8
    &&& forall|i:int| 0 <= i < calls.len() ==> requests(s).contains(#[trigger] calls[i])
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
            let strings = s.string_bytes(&rs[i as int]);
            assert(permitted(s,strings.1) && strings.1.len() <= 1);
        }
    }
    let count = s.resolved_program_count().1;
    let programs = s.program_bytes().1;
    assert(permitted(s,count) && count.len() <= 1);
    assert(permitted(s,programs) && programs.len() <= 2);
}

pub(super) proof fn prove_from_image<'a, R: Slices<'a>>(data: R, header: Header, shape: Declared, t: &Tables<'a, WireRow>)
    requires header == header_fields(data.image().take(64)),
        shape == declared(data.size(), data.image().take(64)),
        64 <= data.size(), data.size() == data.image().len(),
        table_driver::inspection(&WireTables { header, data },shape,seq![(0u64,64u64)]).0 == Ok(*t),
    ensures from_image(data.image(), header, data, *t),
{
    let source = WireTables { header, data };
    table_driver::admitted(&source, shape, seq![(0u64,64u64)], t);
    let w = header.section_table(data).0->Some_0->Some_0;
    data.bytes_at(w.offset, (64 * w.count) as u64);
    R::rows_at(w.bytes, w.count);
    assert forall|i: int| 0 <= i < t.rows.len() implies
        (#[trigger] t.rows@[i]).0@ == elf_wire_rows::row_at(data.image(), w.offset, i) by {
        crate::file_bytes::subregion(data.image(), w.offset as int, w.bytes@, 64 * i, t.rows@[i].0@);
    }
    let index = source.index().0->Ok_0 as int;
    let names = elf_wire_rows::file_range(t.rows@[index].0@)->Some_0;
    data.bytes_at(names.0, names.1);
}

pub(super) closed spec fn from_image<'a, R: Slices<'a>>(image: Seq<u8>, header: Header, data: R, t: Tables<'a, WireRow>) -> bool {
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
