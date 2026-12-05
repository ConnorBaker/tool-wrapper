//! Resolve the locked ELF reader's table coordinates over a positioned source.

use crate::{
    elf::Tables,
    elf_typed_reads::{Bytes, Positioned},
    elf_wire_rows::{self, WireRow},
    file_bytes::located,
    metadata_cache::{
        SLOTS,
        history::{self, ReadFailure},
    },
    table_driver::{self, Declared, Phase, RowKind, Source},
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

pub(super) open spec fn io<T>(r: Result<T, Error>) -> Option<ReadFailure> {
    match r { Err(Error::Io(e)) => Some(e), _ => None }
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
// Faults and the logical file length are supplied independently of the header.
pub(super) trait Reader: Copy {
    spec fn size(self) -> u64;
    spec fn image(self) -> Seq<u8>;
    spec fn read_fault(self, offset: u64, len: u64) -> Option<ReadFailure>;
}

pub(super) open spec fn observed_fault(size: u64, at: u64, len: u64, read_fault: Option<ReadFailure>) -> Option<ReadFailure> {
    if len != 0 && at + len <= size { read_fault } else { None }
}

pub(super) open spec fn positioned_fault<R: Reader>(data: R, at: u64, len: u64) -> Option<ReadFailure> {
    observed_fault(data.size(), at, len, data.read_fault(at, len))
}

pub(super) open spec fn available<R: Reader>(data: R, at: u64, len: u64) -> bool {
    at + len <= data.size() && positioned_fault(data, at, len) is None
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
pub(super) trait Slices<'a>: Reader {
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

    fn read_bytes_at(self, at: u64, len: u64) -> (r: Result<&'a [u8], Error>)
        ensures r == if available(self, at, len) { Ok(self.bytes(at, len)) }
            else { Err(failure(positioned_fault(self, at, len), "metadata bytes unavailable")) },
            r matches Ok(bytes) ==> self.image().len() <= u64::MAX &&
                bytes.len() == len && located(self.image(), at as int, bytes@);

}

pub(super) open spec fn reply_at<'a, R: Slices<'a>>(source: R, at: u64, len: u64) -> Result<&'a [u8], Error> {
    if available(source, at, len) { Ok(source.bytes(at, len)) }
    else { Err(failure(positioned_fault(source, at, len), "metadata bytes unavailable")) }
}

pub(super) struct Raw<R> { pub(super) source: R, pub(super) calls: Ghost<Seq<Request>> }

impl<'a, R: Slices<'a>> Bytes<'a> for Raw<R> {
    type Error = Error;
    open spec fn image(&self) -> Seq<u8> { self.source.image() }
    open spec fn calls(&self) -> Seq<Request> { self.calls@ }
    open spec fn reply(&self, at: u64, len: u64) -> Result<&'a [u8], Error> { reply_at(self.source, at, len) }
    open spec fn overflow_error() -> Error { Error::Format("metadata byte count overflow") }
    fn byte_base(bytes: &[u8]) -> *const u8 { R::byte_base(bytes) }
    fn overflow() -> Error { Error::Format("metadata byte count overflow") }

    fn read_bytes_at(&mut self, at: u64, len: u64) -> Result<&'a [u8], Error> {
        let reply = self.source.read_bytes_at(at, len);
        self.calls = Ghost(self.calls@.push((at,len)));
        reply
    }
}

pub(super) type Request = (u64, u64);

// Give each dependency method only the positioned effects it declares.
// A read must discharge its permission even when its result is discarded.
struct Scoped<R> { inner: R, permitted: Ghost<Set<Request>>, calls: Ghost<Seq<Request>>, failed: Ghost<Option<ReadFailure>> }

// All copies of the native ReadRef refer to one cache. Reborrow that same
// logical cursor when a pinned method calls another method on its reader.
spec fn authorized<R: Reader>(cursor: Scoped<R>) -> bool {
    &&& cursor.failed@ is Some ==> cursor.calls@.len() > 0
    &&& forall|i: int| 0 <= i < cursor.calls@.len() ==> {
        let (at, len) = #[trigger] cursor.calls@[i];
        &&& cursor.permitted@.contains((at, len))
        &&& positioned_fault(cursor.inner, at, len) == if i + 1 == cursor.calls@.len() { cursor.failed@ } else { None }
    }
}

// The positioned cache sees only the in-bounds, nonempty requests emitted
// by Metadata::bytes_at. Allow an independent disk reply on every attempt.
pub(super) open spec fn cache_requests(size: int, calls: Seq<Request>, faults: Seq<Option<ReadFailure>>)
    -> Seq<history::Request>
    decreases calls.len(),
{
    if calls.len() == 0 { Seq::empty() } else {
        let (at, len) = calls.first();
        let rest = cache_requests(size, calls.drop_first(), faults.drop_first());
        if len != 0 && at + len <= size { seq![(at, len, faults.first())] + rest } else { rest }
    }
}

proof fn cache_eligible(image: Seq<u8>, allowed: Set<Request>, calls: Seq<Request>, faults: Seq<Option<ReadFailure>>)
    requires faults.len() == calls.len(), forall|i: int| 0 <= i < calls.len() ==> allowed.contains(#[trigger] calls[i]),
    ensures history::permitted(image, allowed, cache_requests(image.len() as int, calls, faults)),
    decreases calls.len(),
{
    if calls.len() > 0 {
        let tail = calls.drop_first();
        assert forall|i: int| 0 <= i < tail.len() implies allowed.contains(#[trigger] tail[i]) by {
            assert(tail[i] == calls[i + 1]);
        }
        cache_eligible(image, allowed, tail, faults.drop_first());
        let rest = cache_requests(image.len() as int, tail, faults.drop_first());
        let all = cache_requests(image.len() as int, calls, faults);
        assert forall|i: int| 0 <= i < all.len() implies {
            let (at, len, _) = #[trigger] all[i]; len > 0 && allowed.contains((at, len)) && at + len <= image.len()
        } by {
            if all.len() == rest.len() { assert(all[i] == rest[i]); }
            else if i > 0 { assert(all[i] == rest[i - 1]); }
        }
    }
}

spec fn maybe(key: Option<Request>) -> Seq<Request> {
    match key { Some(q) => seq![q], None => Seq::empty() }
}

spec fn on(enabled: bool, at: u64, len: u64) -> Seq<Request> {
    if enabled { seq![(at, len)] } else { Seq::empty() }
}

spec fn finished<R: Reader, T>(before: Scoped<R>, after: Scoped<R>, result: Result<T, Error>, fragment: Seq<Request>) -> bool {
    &&& after.inner == before.inner && after.permitted == before.permitted
    &&& after.calls@ =~= before.calls@ + fragment
    &&& authorized(after) && after.failed@ == io(result)
}

impl<R> Scoped<R> {
    fn read_at<'a>(&mut self, at: u64) -> (r: Result<Zero, Error>) where R: Slices<'a>
        requires old(self).failed@ is None, authorized(*old(self)), old(self).permitted@.contains((at, 64u64)),
        ensures finished(*old(self), *final(self), r, seq![(at,64u64)]),
            as_option(r) == if available(old(self).inner, at, 64) { Some(zero(old(self).inner.image(), at)) } else { None },
            io(r) == positioned_fault(old(self).inner, at, 64),
    {
        let mut reader = Positioned::<_, 64>(Raw { source: self.inner, calls: self.calls });
        let reply = match reader.read_at(at) {
            Ok(view) => {
                proof { assert(view.bytes@.len() == 64); }
                Ok(Zero {
                    sh_size: u64::from_le_bytes(elf_wire_rows::word(view.bytes, 32)),
                    sh_link: u32::from_le_bytes(elf_wire_rows::word(view.bytes, 40)),
                    sh_info: u32::from_le_bytes(elf_wire_rows::word(view.bytes, 44)),
                })
            },
            Err(error) => Err(error),
        };
        proof { assert(reader.0.calls@ =~= self.calls@ + seq![(at,64u64)]); }
        self.calls = reader.0.calls;
        self.failed = Ghost(io(reply));
        reply
    }

    fn read_slice_at<'a, const WIDTH: usize>(&mut self, at: u64, count: usize) -> (r: Result<Option<Window<'a, WIDTH>>, Error>) where R: Slices<'a>
        requires old(self).failed@ is None, authorized(*old(self)), count * WIDTH <= u64::MAX, old(self).permitted@.contains((at, (count * WIDTH) as u64)),
        ensures finished(*old(self), *final(self), r, on(count * WIDTH <= usize::MAX, at, (count * WIDTH) as u64)),
            as_option(r) == if count * WIDTH <= usize::MAX && available(old(self).inner, at, (count * WIDTH) as u64)
            { Some(Some(window_at::<R, WIDTH>(old(self).inner, at, count))) } else { None },
            r matches Ok(Some(w)) ==> w.bytes.len() == count * WIDTH,
            io(r) == if count * WIDTH <= usize::MAX { positioned_fault(old(self).inner, at, (count * WIDTH) as u64) } else { None },
    {
        let mut reader = Positioned::<_, WIDTH>(Raw { source: self.inner, calls: self.calls });
        let reply = match reader.read_slice_at(at, count) {
            Ok(view) => Ok(Some(Window { offset: at, count: view.count, bytes: view.bytes })),
            Err(error) => Err(error),
        };
        proof { assert(reader.0.calls@ =~= self.calls@ + on(count * WIDTH <= usize::MAX, at, (count * WIDTH) as u64)); }
        self.calls = reader.0.calls;
        self.failed = Ghost(io(reply));
        reply
    }
}

impl<R> Scoped<R> {
    fn read_bytes_at<'a>(&mut self, at: u64, len: u64) -> (r: Result<&'a [u8], Error>) where R: Slices<'a>
        requires old(self).failed@ is None, authorized(*old(self)), old(self).permitted@.contains((at, len)),
        ensures finished(*old(self), *final(self), r, seq![(at,len)]),
            as_option(r) == if available(old(self).inner, at, len) { Some(old(self).inner.bytes(at, len)) } else { None },
            io(r) == positioned_fault(old(self).inner, at, len),
    {
        let reply = self.inner.read_bytes_at(at, len);
        self.calls = Ghost(self.calls@ + seq![(at,len)]);
        self.failed = Ghost(io(reply));
        reply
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

    spec fn zero_fault<R: Reader>(self, data: R) -> Option<ReadFailure> {
        if self.e_shoff != 0 && self.e_shentsize == 64 { positioned_fault(data, self.e_shoff, 64) } else { None }
    }

    spec fn section_fault<R: Reader>(self, data: R) -> Option<ReadFailure> {
        if self.e_shnum == 0 { self.zero_fault(data) } else { None }
    }

    spec fn program_fault<R: Reader>(self, data: R) -> Option<ReadFailure> {
        if self.e_phnum == 0xffff { self.zero_fault(data) } else { None }
    }

    spec fn index_fault<R: Reader>(self, data: R) -> Option<ReadFailure> {
        if self.e_shstrndx == 0xffff { self.zero_fault(data) } else { None }
    }

    spec fn zero_read(self, extended: bool) -> Seq<Request> {
        on(extended && self.e_shoff != 0 && self.e_shentsize == 64, self.e_shoff, 64)
    }

    spec fn section_reads<R: Reader>(self, data: R) -> Seq<Request> {
        table_reads(self.e_shoff, self.section_count(data), self.e_shentsize, 64, self.zero_read(self.e_shnum == 0))
    }

    spec fn program_reads<R: Reader>(self, data: R) -> Seq<Request> {
        table_reads(self.e_phoff, self.program_count(data), self.e_phentsize, 56, self.zero_read(self.e_phnum == 0xffff))
    }

    fn section_0<'a, R: Slices<'a>>(&self, endian: LittleEndian, data: &mut Scoped<R>) -> (r: Result<Option<Zero>, Error>)
        requires old(data).failed@ is None, authorized(*old(data)), old(data).permitted@.contains((self.e_shoff, 64u64)),
        ensures finished(*old(data), *final(data), r, self.zero_read(true)),
            as_option(r) == self.first(old(data).inner), io(r) == self.zero_fault(old(data).inner),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/section_zero.rs")) }

    fn phnum<'a, R: Slices<'a>>(&self, endian: LittleEndian, data: &mut Scoped<R>) -> (r: Result<u32, Error>)
        requires old(data).failed@ is None, authorized(*old(data)), old(data).permitted@.contains((self.e_shoff, 64u64)),
        ensures finished(*old(data), *final(data), r, self.zero_read(self.e_phnum == 0xffff)),
            as_option(r) == self.program_count(old(data).inner), io(r) == self.program_fault(old(data).inner),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/program_count.rs")) }

    fn shnum<'a, R: Slices<'a>>(&self, endian: LittleEndian, data: &mut Scoped<R>) -> (r: Result<u32, Error>)
        requires old(data).failed@ is None, authorized(*old(data)), old(data).permitted@.contains((self.e_shoff, 64u64)),
        ensures finished(*old(data), *final(data), r, self.zero_read(self.e_shnum == 0)),
            as_option(r) == self.section_count(old(data).inner), io(r) == self.section_fault(old(data).inner),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/section_count.rs")) }

    fn shstrndx<'a, R: Slices<'a>>(&self, endian: LittleEndian, data: &mut Scoped<R>) -> (r: Result<u32, Error>)
        requires old(data).failed@ is None, authorized(*old(data)), old(data).permitted@.contains((self.e_shoff, 64u64)),
        ensures finished(*old(data), *final(data), r, self.zero_read(self.e_shstrndx == 0xffff)),
            as_option(r) == self.name_index(old(data).inner), io(r) == self.index_fault(old(data).inner),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/name_index.rs")) }

    fn section_strings_index<'a, R: Slices<'a>>(&self, endian: LittleEndian, data: &mut Scoped<R>) -> (r: Result<SectionIndex, Error>)
        requires old(data).failed@ is None, authorized(*old(data)), old(data).permitted@.contains((self.e_shoff, 64u64)),
        ensures finished(*old(data), *final(data), r, self.zero_read(self.e_shstrndx == 0xffff)), io(r) == self.index_fault(old(data).inner),
            as_option(r) == match self.name_index(old(data).inner) { Some(i) => Some(SectionIndex(i as usize)), None => None },
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/section_strings_index.rs")) }

    fn program_headers<'a, R: Slices<'a>>(&self, endian: LittleEndian, data: &mut Scoped<R>) -> (r: Result<Option<Window<'a, 56>>, Error>)
        requires old(data).failed@ is None, authorized(*old(data)), old(data).permitted@.contains((self.e_shoff, 64u64)),
            self.program_count(old(data).inner) matches Some(n) ==> old(data).permitted@.contains((self.e_phoff, (n * 56) as u64)),
        ensures finished(*old(data), *final(data), r, self.program_reads(old(data).inner)),
            as_option(r) == window(old(data).inner, self.e_phoff, self.program_count(old(data).inner), self.e_phentsize),
            io(r) == window_fault::<R,56>(old(data).inner, self.e_phoff, self.program_count(old(data).inner),
                self.program_fault(old(data).inner), self.e_phentsize),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/program_table.rs")) }

    fn section_headers<'a, R: Slices<'a>>(&self, endian: LittleEndian, data: &mut Scoped<R>) -> (r: Result<Option<Window<'a, 64>>, Error>)
        requires old(data).failed@ is None, authorized(*old(data)), old(data).permitted@.contains((self.e_shoff, 64u64)),
            self.section_count(old(data).inner) matches Some(n) ==> old(data).permitted@.contains((self.e_shoff, (n * 64) as u64)),
        ensures finished(*old(data), *final(data), r, self.section_reads(old(data).inner)),
            as_option(r) == window(old(data).inner, self.e_shoff, self.section_count(old(data).inner), self.e_shentsize),
            r matches Ok(Some(w)) ==> w.bytes.len() == 64 * w.count,
            io(r) == window_fault::<R,64>(old(data).inner, self.e_shoff, self.section_count(old(data).inner),
                self.section_fault(old(data).inner), self.e_shentsize),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/section_table.rs")) }
}

// An extended count is read first. Only a present, nonempty table with the
// correct stride and representable byte count then asks ReadRef for its bytes.
spec fn table_reads(at: u64, count: Option<u32>, stride: u16, width: u64, prefix: Seq<Request>) -> Seq<Request> {
    if at == 0 { Seq::empty() } else {
        prefix + match count {
            Some(n) => on(n != 0 && stride == width && n * width <= usize::MAX && n * width <= u64::MAX,
                at, (n * width) as u64),
            None => Seq::empty(),
        }
    }
}

// Empty tables make no positioned request. Every other table has exactly the
// declared count at its declared offset, with the wire stride of its type.
spec fn window_at<'a, R: Slices<'a>, const WIDTH: usize>(data: R, offset: u64, count: usize) -> Window<'a, WIDTH> {
    Window { offset, count, bytes: data.bytes(offset, (count * WIDTH) as u64) }
}

spec fn window<'a, R: Slices<'a>, const WIDTH: usize>(
    data: R, offset: u64, count: Option<u32>, stride: u16,
) -> Option<Option<Window<'a, WIDTH>>> {
    if offset == 0 || count == Some(0) { Some(None) }
    else { match count {
        Some(n) if stride == WIDTH && n * WIDTH <= usize::MAX && n * WIDTH <= u64::MAX &&
            available(data, offset, (n * WIDTH) as u64) => Some(Some(window_at::<R, WIDTH>(data, offset, n as usize))),
        _ => None,
    } }
}

// An extended count can fail before the table read. Zero file offsets, empty
// tables, invalid strides and unrepresentable byte counts perform no table load.
spec fn window_fault<R: Reader, const WIDTH: usize>(data: R, offset: u64, count: Option<u32>,
    count_fault: Option<ReadFailure>, stride: u16) -> Option<ReadFailure> {
    if offset == 0 { None }
    else if count_fault.is_some() { count_fault }
    else { match count {
        Some(n) if n != 0 && stride == WIDTH && n * WIDTH <= usize::MAX && n * WIDTH <= u64::MAX =>
            positioned_fault(data, offset, (n * WIDTH) as u64),
        _ => None,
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
    match (s.section_rows(), s.index()) {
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
        ensures r.inner == self.data, r.permitted@ == requests(self), r.failed@ is None, r.calls@ == Seq::<Request>::empty(), authorized(r),
    { Scoped { inner: self.data, permitted: Ghost(requests(self)), calls: Ghost(Seq::empty()), failed: Ghost(None) } }
}

impl WireRow {
    fn data<'a, R: Slices<'a>>(&self, endian: elf_wire_rows::LittleEndian, data: &mut Scoped<R>)
        -> (r: Result<&'a [u8], Error>)
        requires old(data).failed@ is None, authorized(*old(data)), elf_wire_rows::file_range(self.0@) matches Some((at, len)) ==> old(data).permitted@.contains((at, len)),
        ensures finished(*old(data), *final(data), r, maybe(elf_wire_rows::file_range(self.0@))),
            as_option(r) == match elf_wire_rows::file_range(self.0@) {
            None => Some::<&[u8]>(&[]),
            Some((at, len)) => if available(old(data).inner, at, len) { Some(old(data).inner.bytes(at, len)) } else { None },
        },
        io(r) == match elf_wire_rows::file_range(self.0@) {
            Some((at, len)) => positioned_fault(old(data).inner, at, len), None => None,
        },
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/row_data.rs")) }
}

fn structural_or_io(e: Error) -> (r: Error)
    ensures r == failure(io(Err::<(), Error>(e)), "malformed ELF"),
{
    match e { Error::Io(read_fault) => Error::Io(read_fault), Error::Format(_) => Error("malformed ELF") }
}

impl<'a, R: Slices<'a>> table_driver::Source<'a> for WireTables<R> {
    type Error = Error;
    type Raw = WireRow;

    closed spec fn reads(&self, phase: Phase) -> Seq<Request> {
        let h = self.header;
        match phase {
            Phase::Sections => h.section_reads(self.data),
            Phase::NameIndex => h.zero_read(h.e_shstrndx == 0xffff),
            Phase::Strings => maybe(name_payload(self)),
            Phase::ProgramCount => h.zero_read(h.e_phnum == 0xffff),
            Phase::Programs => h.program_reads(self.data),
        }
    }

    closed spec fn section_rows(&self) -> Result<&'a [WireRow], Error> {
        match window::<R,64>(self.data, self.header.e_shoff, self.header.section_count(self.data), self.header.e_shentsize) {
            Some(None) => Ok(&[]),
            Some(Some(w)) => Ok(R::rows(w.bytes, w.count)),
            None => Err(failure(window_fault::<R,64>(self.data, self.header.e_shoff,
                self.header.section_count(self.data), self.header.section_fault(self.data), self.header.e_shentsize), "malformed ELF")),
        }
    }

    closed spec fn index(&self) -> Result<usize, Error> {
        match self.header.name_index(self.data) { Some(i) => Ok(i as usize), None => Err(failure(self.header.index_fault(self.data), "malformed ELF")) }
    }

    closed spec fn row_kind(&self, row: &WireRow) -> RowKind {
        RowKind {kind:spec_u32_from_le_bytes(row.0@.subrange(4, 8)),
            compressed: spec_u64_from_le_bytes(row.0@.subrange(8, 16)) & 0x800 != 0}
    }

    closed spec fn string_bytes(&self, row: &WireRow) -> Result<&'a [u8], Error> {
        match elf_wire_rows::file_range(row.0@) {
            None => Ok(&[]),
            Some((at, len)) if available(self.data, at, len) => Ok(self.data.bytes(at, len)),
            Some((at, len)) => Err(failure(positioned_fault(self.data, at, len), "malformed ELF")),
        }
    }

    closed spec fn resolved_program_count(&self) -> Result<u32, Error> {
        match self.header.program_count(self.data) { Some(n) => Ok(n), None => Err(failure(self.header.program_fault(self.data), "malformed ELF")) }
    }

    closed spec fn program_bytes(&self) -> Result<u64, Error> {
        match window::<R,56>(self.data, self.header.e_phoff, self.header.program_count(self.data), self.header.e_phentsize) {
            Some(None) => Ok(0),
            Some(Some(w)) => Ok((56 * w.count) as u64),
            None => Err(failure(window_fault::<R,56>(self.data, self.header.e_phoff,
                self.header.program_count(self.data), self.header.program_fault(self.data), self.header.e_phentsize), "malformed ELF")),
        }
    }

    closed spec fn format_error() -> Error { Error::Format("malformed ELF") }
    closed spec fn compressed_names_error() -> Error { Error::Format("compressed ELF section names") }

    fn sections(&self, trace: &mut Ghost<Seq<Request>>) -> Result<&'a [WireRow], Error> {
        let mut cursor = self.reader();
        let result = self.header.section_headers(LittleEndian, &mut cursor);
        *trace = Ghost(trace@ + cursor.calls@);
        match result {
            Ok(None) => Ok(&[]),
            Ok(Some(w)) => Ok(R::cast_rows(w.bytes, w.count)),
            Err(e) => Err(structural_or_io(e)),
        }
    }

    fn name_index(&self, trace: &mut Ghost<Seq<Request>>) -> Result<usize, Error> {
        let mut cursor = self.reader();
        let result = self.header.section_strings_index(LittleEndian, &mut cursor);
        *trace = Ghost(trace@ + cursor.calls@);
        match result {
            Ok(i) => Ok(i.0),
            Err(e) => Err(structural_or_io(e)),
        }
    }

    fn kind(&self, row: &WireRow) -> RowKind {
        RowKind {kind:row.sh_type(elf_wire_rows::LittleEndian),
            compressed:row.sh_flags(elf_wire_rows::LittleEndian) & 0x800 != 0}
    }

    fn strings(&self, row: &WireRow, trace: &mut Ghost<Seq<Request>>) -> Result<&'a [u8], Error> {
        let mut cursor = self.reader();
        let result = row.data(elf_wire_rows::LittleEndian, &mut cursor);
        *trace = Ghost(trace@ + cursor.calls@);
        match result {
            Ok(bytes) => Ok(bytes),
            Err(e) => Err(structural_or_io(e)),
        }
    }

    fn program_count(&self, trace: &mut Ghost<Seq<Request>>) -> Result<u32, Error> {
        let mut cursor = self.reader();
        let result = self.header.phnum(LittleEndian, &mut cursor);
        *trace = Ghost(trace@ + cursor.calls@);
        match result {
            Ok(n) => Ok(n),
            Err(e) => Err(structural_or_io(e)),
        }
    }

    fn programs(&self, trace: &mut Ghost<Seq<Request>>) -> Result<u64, Error> {
        let mut cursor = self.reader();
        let result = self.header.program_headers(LittleEndian, &mut cursor);
        *trace = Ghost(trace@ + cursor.calls@);
        match result {
            Ok(None) => Ok(0),
            Ok(Some(w)) => Ok(56 * w.count as u64),
            Err(e) => Err(structural_or_io(e)),
        }
    }

    fn malformed(&self) -> Error { Error("malformed ELF") }
    fn compressed_names(&self) -> Error { Error("compressed ELF section names") }
}

// The only observable I/O failure is at the last issued request. A structural
// rejection can also finish a sequence of successful positioned accesses.
pub(super) open spec fn follows<'a, R: Slices<'a>>(s: &WireTables<R>, calls: Seq<Request>, error: Option<ReadFailure>) -> bool {
    &&& error is Some ==> calls.len() > 0
    &&& forall|i: int| 0 <= i < calls.len() ==> {
        let (at, len) = #[trigger] calls[i];
        &&& requests(s).contains((at,len))
        &&& positioned_fault(s.data, at, len) == if i + 1 == calls.len() { error } else { None }
    }
}

pub(super) open spec fn trace_law<'a, R: Slices<'a>>(s: &WireTables<R>, calls: Seq<Request>, error: Option<ReadFailure>) -> bool {
    calls.len() <= 8 && follows(s, calls, error)
}

spec fn phase_fault<'a, R: Slices<'a>>(s: &WireTables<R>, phase: Phase) -> Option<ReadFailure> {
    match phase {
        Phase::Sections => io(s.section_rows()),
        Phase::NameIndex => io(s.index()),
        Phase::Strings => match name_payload(s) { Some((at,n)) => positioned_fault(s.data,at,n), None => None },
        Phase::ProgramCount => io(s.resolved_program_count()),
        Phase::Programs => io(s.program_bytes()),
    }
}

proof fn phase_law<'a, R: Slices<'a>>(s: &WireTables<R>, phase: Phase)
    ensures follows(s,s.reads(phase),phase_fault(s,phase)),
        s.reads(phase).len() <= if phase is Sections || phase is Programs { 2int } else { 1int },
{
    match phase {
        Phase::Sections => {},
        Phase::NameIndex => {},
        Phase::Strings => {},
        Phase::ProgramCount => {},
        Phase::Programs => {},
    }
}

proof fn extend<'a, R: Slices<'a>>(s: &WireTables<R>, first: Seq<Request>, phase: Phase) -> (out: Seq<Request>)
    requires follows(s, first, None),
    ensures out == first + s.reads(phase), follows(s, out, phase_fault(s,phase)),
        out.len() <= first.len() + if phase is Sections || phase is Programs { 2int } else { 1int },
{
    phase_law(s,phase);
    let next = s.reads(phase);
    let out = first + next;
    assert forall|i: int| 0 <= i < out.len() implies {
        let (at,n) = #[trigger] out[i];
        &&& requests(s).contains((at,n))
        &&& positioned_fault(s.data,at,n) == if i + 1 == out.len() { phase_fault(s,phase) } else { None }
    } by {
        if i < first.len() { assert(out[i] == first[i]); }
        else { assert(out[i] == next[i-first.len()]); }
    }
    out
}

pub(super) proof fn structural_trace<'a, R: Slices<'a>>(s: &WireTables<R>, h: Declared)
    requires s.data.size() >= 64, s.data.read_fault(0,64) is None,
    ensures ({
        let (result, reached) = table_driver::inspection(s,h);
        trace_law(s, table_driver::through(s,reached,seq![(0u64,64u64)]), io(result))
    }),
{
    let (result,reached) = table_driver::inspection(s,h);
    let header = seq![(0u64,64u64)];
    request_bound(s);
    assert(follows(s,header,None));
    if reached == 0 { return; }
    let rows = extend(s,header,Phase::Sections);
    if reached == 1 { return; }
    let index = extend(s,rows,Phase::NameIndex);
    if reached == 2 { return; }
    let names = extend(s,index,Phase::Strings);
    if reached == 3 { return; }
    let count = extend(s,names,Phase::ProgramCount);
    if reached == 4 { return; }
    extend(s,count,Phase::Programs);
}

// Project the actual admission reads through Metadata::bytes_at and the
// production cache schedule, allowing distinct replies even on repeated keys.
pub(super) proof fn projected_cache<'a, R: Slices<'a>>(s: &WireTables<R>, calls: Seq<Request>,
    disk: Seq<Option<ReadFailure>>, error: Option<ReadFailure>) -> (consumed: nat)
    requires trace_law(s,calls,error), disk.len() == calls.len(), s.data.size() == s.data.image().len(),
    ensures ({
        let image = s.data.image();
        let reads = cache_requests(s.data.size() as int,calls,disk);
        let (blocks, loads, read_fault) = history::schedule(image, Seq::empty(), reads);
        let fault = match read_fault { Some(e) => Some((loads.last(),e)), None => None };
        &&& history::permitted(image,requests(s),reads)
        &&& loads.len() <= SLOTS && history::valid(image,blocks,requests(s))
        &&& history::keys(blocks) == if read_fault is Some { loads.drop_last() } else { loads }
        &&& consumed <= reads.len() && (read_fault is None ==> consumed == reads.len())
        &&& history::schedule(image,Seq::empty(),reads.take(consumed as int)) == (blocks,loads,read_fault)
        &&& history::schedule(image,Seq::empty(),history::frozen(reads,fault)) == (blocks,loads,read_fault)
    }),
{
    let image = s.data.image();
    let reads = cache_requests(s.data.size() as int,calls,disk);
    cache_eligible(image,requests(s),calls,disk);
    request_bound(s);
    history::admitted_prefix(image,Seq::empty(),requests(s),reads);
    let (_,loads,read_fault) = history::schedule(image,Seq::empty(),reads);
    let kept = if read_fault is Some { loads.drop_last() } else { loads };
    assert(history::keys(Seq::empty()) + kept =~= kept);
    history::static_fault(image,Seq::empty(),requests(s),reads)
}

// Supply the logical reader's replies to the physical scheduler. A claimed
// The final request produces its modeled error exactly when it is a cold miss.
// An error assigned to a cache hit produces no positioned failure.
pub(super) open spec fn logical_replies<R: Reader>(data: R, calls: Seq<Request>) -> Seq<Option<ReadFailure>> {
    calls.map_values(|q: Request| positioned_fault(data,q.0,q.1))
}

pub(super) proof fn terminal_fault<'a, R: Slices<'a>>(s: &WireTables<R>, calls: Seq<Request>,
    blocks: Seq<crate::metadata_cache::Block>, error: Option<ReadFailure>)
    requires follows(s,calls,error), s.data.size() == s.data.image().len(),
    ensures ({
        let image = s.data.image();
        let reads = cache_requests(image.len() as int,calls,logical_replies(s.data,calls));
        let (after, _, observed) = history::schedule(image,blocks,reads);
        observed == match error {
            Some(e) if crate::metadata_cache::misses(after,after.len() as int,calls.last().0,calls.last().1) => Some(e),
            _ => None,
        }
    }),
    decreases calls.len(),
{
    if calls.len() == 0 { return; }
    let image = s.data.image();
    let (at,n) = calls.first();
    let rest = calls.drop_first();
    let disk = logical_replies(s.data,calls);
    assert(disk.drop_first() =~= logical_replies(s.data,rest));
    let tail = cache_requests(image.len() as int,rest,disk.drop_first());
    let reads = cache_requests(image.len() as int,calls,disk);
    let issued = n > 0 && at + n <= image.len();
    if issued { assert(reads.drop_first() =~= tail); }
    if calls.len() == 1 { assert(calls.first() == calls.last()); return; }
    assert(follows(s,rest,error)) by {
        assert forall|i:int| 0 <= i < rest.len() implies {
            let (at,n) = #[trigger] rest[i];
            &&& requests(s).contains((at,n))
            &&& positioned_fault(s.data,at,n) == if i+1 == rest.len() { error } else { None }
        } by { assert(rest[i] == calls[i+1]); }
    }
    assert(rest.last() == calls.last());
    let next = if issued && crate::metadata_cache::misses(blocks,blocks.len() as int,at,n) {
        blocks.push((at,image.subrange(at as int,at+n)))
    } else { blocks };
    terminal_fault(s,rest,next,error);
}

pub(super) proof fn prove_from_image<'a, R: Slices<'a>>(data: R, header: Header, shape: Declared, t: &Tables<'a, WireRow>)
    requires header == header_fields(data.image().take(64)),
        shape == declared(data.size(), data.image().take(64)),
        64 <= data.size(), data.size() == data.image().len(),
        table_driver::inspect(&WireTables { header, data }, shape) == Ok(*t),
    ensures from_image(data.image(), header, data, *t),
{
    let source = WireTables { header, data };
    table_driver::admitted(&source, shape, t);
    let w = window::<R,64>(data, header.e_shoff, header.section_count(data), header.e_shentsize)->Some_0->Some_0;
    data.bytes_at(w.offset, (64 * w.count) as u64);
    R::rows_at(w.bytes, w.count);
    assert forall|i: int| 0 <= i < t.rows.len() implies
        (#[trigger] t.rows@[i]).0@ == elf_wire_rows::row_at(data.image(), w.offset, i) by {
        crate::file_bytes::subregion(data.image(), w.offset as int, w.bytes@, 64 * i, t.rows@[i].0@);
    }
    let index = source.index()->Ok_0 as int;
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
