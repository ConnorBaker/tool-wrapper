//! Resolve the locked ELF reader's table coordinates over a positioned source.

use crate::{
    elf::Tables,
    elf_wire_rows::{self, WireRow},
    file_bytes::located,
    metadata_cache::{Block, history},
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
pub(super) struct Window<const WIDTH: usize> { pub(super) offset: u64, pub(super) count: usize }

#[derive(Clone, Copy)]
pub(super) enum Error { Format(&'static str), Io(i32) }

// Preserve object's constructor spelling in source-extracted methods.
#[allow(non_snake_case)]
pub(super) fn Error(message: &'static str) -> (r: Error) ensures r == Error::Format(message) { Error::Format(message) }

pub(super) open spec fn io<T>(r: Result<T, Error>) -> Option<i32> {
    match r { Err(Error::Io(e)) => Some(e), _ => None }
}

pub(super) open spec fn failure(errno: Option<i32>, message: &'static str) -> Error {
    match errno { Some(e) => Error::Io(e), None => Error::Format(message) }
}

// The native reader supplies unit to object and retains its I/O error in a
// separate cell. Carry the same provenance beside the failed read in this proof.
pub(super) trait ReadError<T>: Sized {
    spec fn value(self) -> Option<T>;
    open spec fn errno(self) -> Option<i32> { None }
    fn read_error(self, message: &'static str) -> (r: Result<T, Error>)
        ensures r == match self.value() { Some(value) => Ok(value), None => Err(failure(self.errno(), message)) };
}

impl<T> ReadError<T> for Option<T> {
    open spec fn value(self) -> Option<T> { self }
    fn read_error(self, message: &'static str) -> Result<T, Error> { self.ok_or(Error(message)) }
}

impl<T> ReadError<T> for Result<T, Error> {
    open spec fn value(self) -> Option<T> { as_option(self) }
    open spec fn errno(self) -> Option<i32> { io(self) }
    fn read_error(self, message: &'static str) -> Result<T, Error> {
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
    spec fn errno(self, offset: u64, len: u64) -> Option<i32>;

    fn read_at(self, offset: u64) -> (r: Result<Zero, Error>)
        ensures as_option(r) == if offset + 64 <= self.size() && self.errno(offset, 64) is None { Some(zero(self.image(), offset)) } else { None },
            io(r) == observed_errno(self.size(), offset, 64, self.errno(offset, 64));

    fn read_slice_at<const WIDTH: usize>(self, offset: u64, count: usize) -> (r: Result<Option<Window<WIDTH>>, Error>)
        ensures as_option(r) == if count * WIDTH <= usize::MAX && count * WIDTH <= u64::MAX &&
            offset + count * WIDTH <= self.size() && (count * WIDTH == 0 || self.errno(offset, (count * WIDTH) as u64) is None) { Some(Some(Window {offset, count})) } else { None },
            io(r) == if count * WIDTH <= usize::MAX && count * WIDTH <= u64::MAX
                { observed_errno(self.size(), offset, (count * WIDTH) as u64, self.errno(offset, (count * WIDTH) as u64)) } else { None };
}

pub(super) open spec fn observed_errno(size: u64, at: u64, len: u64, errno: Option<i32>) -> Option<i32> {
    if len != 0 && at + len <= size { errno } else { None }
}

pub(super) open spec fn positioned_errno<R: Reader>(data: R, at: u64, len: u64) -> Option<i32> {
    observed_errno(data.size(), at, len, data.errno(at, len))
}

pub(super) open spec fn available<R: Reader>(data: R, at: u64, len: u64) -> bool {
    at + len <= data.size() && positioned_errno(data, at, len) is None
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

    fn read_bytes_at(self, at: u64, len: u64) -> (r: Result<&'a [u8], Error>)
        ensures as_option(r) == if available(self, at, len) { Some(self.bytes(at, len)) } else { None },
            io(r) == positioned_errno(self, at, len);
}

pub(super) type Request = (u64, u64);

// Give each dependency method only the positioned effects it declares.
// A read must discharge its permission even when its result is discarded.
struct Scoped<R> { inner: R, permitted: Ghost<Set<Request>>, calls: Ghost<Seq<Request>>, failed: Ghost<Option<i32>> }

// All copies of the native ReadRef refer to one cache. Reborrow that same
// logical cursor when a pinned method calls another method on its reader.
spec fn authorized<R: Reader>(cursor: Scoped<R>) -> bool {
    &&& cursor.failed@ is Some ==> cursor.calls@.len() > 0
    &&& forall|i: int| 0 <= i < cursor.calls@.len() ==> {
        let (at, len) = #[trigger] cursor.calls@[i];
        &&& cursor.permitted@.contains((at, len))
        &&& positioned_errno(cursor.inner, at, len) == if i + 1 == cursor.calls@.len() { cursor.failed@ } else { None }
    }
}

// The positioned cache sees only the in-bounds, nonempty requests emitted
// by Metadata::bytes_at. Allow an independent disk reply on every attempt.
pub(super) open spec fn cache_requests(size: int, calls: Seq<Request>, faults: Seq<Option<i32>>)
    -> Seq<history::Request>
    decreases calls.len(),
{
    if calls.len() == 0 { Seq::empty() } else {
        let (at, len) = calls.first();
        let rest = cache_requests(size, calls.drop_first(), faults.drop_first());
        if len != 0 && at + len <= size { seq![(at, len, faults.first())] + rest } else { rest }
    }
}

proof fn cache_eligible(image: Seq<u8>, allowed: Set<Request>, calls: Seq<Request>, faults: Seq<Option<i32>>)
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
            let (at, len, _) = #[trigger] all[i]; allowed.contains((at, len)) && at + len <= image.len()
        } by {
            if all.len() == rest.len() { assert(all[i] == rest[i]); }
            else if i > 0 { assert(all[i] == rest[i - 1]); }
        }
    }
}

spec fn finished<R: Reader, T>(before: Scoped<R>, after: Scoped<R>, result: Result<T, Error>, limit: nat) -> bool {
    &&& after.inner == before.inner && after.permitted == before.permitted
    &&& before.calls@.len() <= after.calls@.len() <= before.calls@.len() + limit
    &&& forall|i: int| 0 <= i < before.calls@.len() ==> #[trigger] after.calls@[i] == before.calls@[i]
    &&& authorized(after) && after.failed@ == io(result)
}

impl<R: Reader> Scoped<R> {
    fn read_at(&mut self, at: u64) -> (r: Result<Zero, Error>)
        requires old(self).failed@ is None, authorized(*old(self)), old(self).permitted@.contains((at, 64u64)),
        ensures finished(*old(self), *final(self), r, 1),
            as_option(r) == if available(old(self).inner, at, 64) { Some(zero(old(self).inner.image(), at)) } else { None },
            io(r) == positioned_errno(old(self).inner, at, 64),
    {
        let reply = self.inner.read_at(at);
        self.calls = Ghost(self.calls@.push((at, 64u64)));
        self.failed = Ghost(io(reply));
        reply
    }

    fn read_slice_at<const WIDTH: usize>(&mut self, at: u64, count: usize) -> (r: Result<Option<Window<WIDTH>>, Error>)
        requires old(self).failed@ is None, authorized(*old(self)), count * WIDTH <= u64::MAX, old(self).permitted@.contains((at, (count * WIDTH) as u64)),
        ensures finished(*old(self), *final(self), r, 1),
            as_option(r) == if count * WIDTH <= usize::MAX && available(old(self).inner, at, (count * WIDTH) as u64)
            { Some(Some(Window { offset: at, count })) } else { None },
            io(r) == if count * WIDTH <= usize::MAX { positioned_errno(old(self).inner, at, (count * WIDTH) as u64) } else { None },
    {
        let reply = self.inner.read_slice_at::<WIDTH>(at, count);
        self.calls = Ghost(if count * WIDTH <= usize::MAX { self.calls@.push((at, (count * WIDTH) as u64)) } else { self.calls@ });
        self.failed = Ghost(io(reply));
        reply
    }
}

impl<R> Scoped<R> {
    fn read_bytes_at<'a>(&mut self, at: u64, len: u64) -> (r: Result<&'a [u8], Error>) where R: Slices<'a>
        requires old(self).failed@ is None, authorized(*old(self)), old(self).permitted@.contains((at, len)),
        ensures finished(*old(self), *final(self), r, 1),
            as_option(r) == if available(old(self).inner, at, len) { Some(old(self).inner.bytes(at, len)) } else { None },
            io(r) == positioned_errno(old(self).inner, at, len),
    {
        let reply = self.inner.read_bytes_at(at, len);
        self.calls = Ghost(self.calls@.push((at, len)));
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

    spec fn zero_errno<R: Reader>(self, data: R) -> Option<i32> {
        if self.e_shoff != 0 && self.e_shentsize == 64 { positioned_errno(data, self.e_shoff, 64) } else { None }
    }

    spec fn section_errno<R: Reader>(self, data: R) -> Option<i32> {
        if self.e_shnum == 0 { self.zero_errno(data) } else { None }
    }

    spec fn program_errno<R: Reader>(self, data: R) -> Option<i32> {
        if self.e_phnum == 0xffff { self.zero_errno(data) } else { None }
    }

    spec fn index_errno<R: Reader>(self, data: R) -> Option<i32> {
        if self.e_shstrndx == 0xffff { self.zero_errno(data) } else { None }
    }

    fn section_0<R: Reader>(&self, endian: LittleEndian, data: &mut Scoped<R>) -> (r: Result<Option<Zero>, Error>)
        requires old(data).failed@ is None, authorized(*old(data)), old(data).permitted@.contains((self.e_shoff, 64u64)),
        ensures finished(*old(data), *final(data), r, 1),
            as_option(r) == self.first(old(data).inner), io(r) == self.zero_errno(old(data).inner),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/section_zero.rs")) }

    fn phnum<R: Reader>(&self, endian: LittleEndian, data: &mut Scoped<R>) -> (r: Result<u32, Error>)
        requires old(data).failed@ is None, authorized(*old(data)), old(data).permitted@.contains((self.e_shoff, 64u64)),
        ensures finished(*old(data), *final(data), r, 1),
            as_option(r) == self.program_count(old(data).inner), io(r) == self.program_errno(old(data).inner),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/program_count.rs")) }

    fn shnum<R: Reader>(&self, endian: LittleEndian, data: &mut Scoped<R>) -> (r: Result<u32, Error>)
        requires old(data).failed@ is None, authorized(*old(data)), old(data).permitted@.contains((self.e_shoff, 64u64)),
        ensures finished(*old(data), *final(data), r, 1),
            as_option(r) == self.section_count(old(data).inner), io(r) == self.section_errno(old(data).inner),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/section_count.rs")) }

    fn shstrndx<R: Reader>(&self, endian: LittleEndian, data: &mut Scoped<R>) -> (r: Result<u32, Error>)
        requires old(data).failed@ is None, authorized(*old(data)), old(data).permitted@.contains((self.e_shoff, 64u64)),
        ensures finished(*old(data), *final(data), r, 1),
            as_option(r) == self.name_index(old(data).inner), io(r) == self.index_errno(old(data).inner),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/name_index.rs")) }

    fn section_strings_index<R: Reader>(&self, endian: LittleEndian, data: &mut Scoped<R>) -> (r: Result<SectionIndex, Error>)
        requires old(data).failed@ is None, authorized(*old(data)), old(data).permitted@.contains((self.e_shoff, 64u64)),
        ensures finished(*old(data), *final(data), r, 1), io(r) == self.index_errno(old(data).inner),
            as_option(r) == match self.name_index(old(data).inner) { Some(i) => Some(SectionIndex(i as usize)), None => None },
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/section_strings_index.rs")) }

    fn program_headers<R: Reader>(&self, endian: LittleEndian, data: &mut Scoped<R>) -> (r: Result<Option<Window<56>>, Error>)
        requires old(data).failed@ is None, authorized(*old(data)), old(data).permitted@.contains((self.e_shoff, 64u64)),
            self.program_count(old(data).inner) matches Some(n) ==> old(data).permitted@.contains((self.e_phoff, (n * 56) as u64)),
        ensures finished(*old(data), *final(data), r, 2),
            as_option(r) == window(old(data).inner, self.e_phoff, self.program_count(old(data).inner), self.e_phentsize),
            io(r) == window_errno::<R,56>(old(data).inner, self.e_phoff, self.program_count(old(data).inner),
                self.program_errno(old(data).inner), self.e_phentsize),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/program_table.rs")) }

    fn section_headers<R: Reader>(&self, endian: LittleEndian, data: &mut Scoped<R>) -> (r: Result<Option<Window<64>>, Error>)
        requires old(data).failed@ is None, authorized(*old(data)), old(data).permitted@.contains((self.e_shoff, 64u64)),
            self.section_count(old(data).inner) matches Some(n) ==> old(data).permitted@.contains((self.e_shoff, (n * 64) as u64)),
        ensures finished(*old(data), *final(data), r, 2),
            as_option(r) == window(old(data).inner, self.e_shoff, self.section_count(old(data).inner), self.e_shentsize),
            io(r) == window_errno::<R,64>(old(data).inner, self.e_shoff, self.section_count(old(data).inner),
                self.section_errno(old(data).inner), self.e_shentsize),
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

// An extended count can fail before the table read. Zero file offsets, empty
// tables, invalid strides and unrepresentable byte counts perform no table load.
spec fn window_errno<R: Reader, const WIDTH: usize>(data: R, offset: u64, count: Option<u32>,
    count_errno: Option<i32>, stride: u16) -> Option<i32> {
    if offset == 0 { None }
    else if count_errno.is_some() { count_errno }
    else { match count {
        Some(n) if n != 0 && stride == WIDTH && n * WIDTH <= usize::MAX && n * WIDTH <= u64::MAX =>
            positioned_errno(data, offset, (n * WIDTH) as u64),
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

// Include the selected string row only. Structural rejection can stop the
// driver before any of these permissions is used, and equal coordinates share one key.
pub(super) closed spec fn requests<'a, R: Slices<'a>>(s: &WireTables<R>) -> Set<Request> {
    let h = s.header;
    let sections = match h.section_count(s.data) { Some(n) => n, None => 0u32 };
    let programs = match h.program_count(s.data) { Some(n) => n, None => 0u32 };
    let fixed = set![(0u64, 64u64), (h.e_shoff, 64u64), (h.e_shoff, (64 * sections) as u64),
                     (h.e_phoff, (56 * programs) as u64)];
    match (s.section_rows(), s.index()) {
        (Ok(rows), Ok(i)) if i < rows.len() => match elf_wire_rows::file_range(rows@[i as int].0@) {
            Some(key) => fixed.insert(key), None => fixed,
        },
        _ => fixed,
    }
}

pub(super) proof fn request_bound<'a, R: Slices<'a>>(source: &WireTables<R>)
    ensures requests(source).len() <= 5, requests(source).contains((0u64,64u64)),
{}

spec fn cache_bound(image: Seq<u8>, allowed: Set<Request>, calls: Seq<Request>,
    blocks: Seq<Block>, faults: Seq<Option<i32>>) -> bool {
    let trace = cache_requests(image.len() as int, calls, faults);
    let (retained, reads, err) = history::schedule(image, blocks, trace);
    &&& history::valid(image, retained, allowed)
    &&& reads.len() + blocks.len() <= 5 && (err is Some ==> reads.len() > 0)
}

// Instantiate the cache theorem on this pinned method's actual effect prefix.
proof fn phase_cache<'a, R: Slices<'a>>(source: &WireTables<R>, cursor: &Scoped<R>)
    requires cursor.permitted@ == requests(source), authorized(*cursor),
    ensures forall|blocks: Seq<Block>, faults: Seq<Option<i32>>|
        history::valid(source.data.image(), blocks, requests(source)) && faults.len() == cursor.calls@.len() ==>
            #[trigger] cache_bound(source.data.image(), requests(source), cursor.calls@, blocks, faults),
{
    request_bound(source);
    let image = source.data.image();
    assert forall|blocks: Seq<Block>, faults: Seq<Option<i32>>|
        history::valid(image, blocks, requests(source)) && faults.len() == cursor.calls@.len() implies
            #[trigger] cache_bound(image, requests(source), cursor.calls@, blocks, faults) by {
        let trace = cache_requests(image.len() as int, cursor.calls@, faults);
        cache_eligible(image, requests(source), cursor.calls@, faults);
        history::admitted_prefix(image, blocks, requests(source), trace);
    }
}

impl<R> WireTables<R> {
    fn reader<'a>(&self) -> (r: Scoped<R>) where R: Slices<'a>
        ensures r.inner == self.data, r.permitted@ == requests(self), r.failed@ is None, r.calls@ == Seq::<Request>::empty(), authorized(r),
    { Scoped { inner: self.data, permitted: Ghost(requests(self)), calls: Ghost(Seq::empty()), failed: Ghost(None) } }
}

impl WireRow {
    fn data<'a, R: Slices<'a>>(&self, endian: elf_wire_rows::LittleEndian, data: &mut Scoped<R>)
        -> (r: Result<&'a [u8], Error>)
        requires old(data).failed@ is None, authorized(*old(data)), elf_wire_rows::file_range(self.0@) matches Some((at, len)) ==> old(data).permitted@.contains((at, len)),
        ensures finished(*old(data), *final(data), r, 1),
            as_option(r) == match elf_wire_rows::file_range(self.0@) {
            None => Some::<&[u8]>(&[]),
            Some((at, len)) => if available(old(data).inner, at, len) { Some(old(data).inner.bytes(at, len)) } else { None },
        },
        io(r) == match elf_wire_rows::file_range(self.0@) {
            Some((at, len)) => positioned_errno(old(data).inner, at, len), None => None,
        },
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/row_data.rs")) }
}

fn structural_or_io(e: Error) -> (r: Error)
    ensures r == failure(io(Err::<(), Error>(e)), "malformed ELF"),
{
    match e { Error::Io(errno) => Error::Io(errno), Error::Format(_) => Error("malformed ELF") }
}

impl<'a, R: Slices<'a>> table_driver::Source<'a> for WireTables<R> {
    type Error = Error;
    type Raw = WireRow;

    closed spec fn section_rows(&self) -> Result<&'a [WireRow], Error> {
        match window::<R,64>(self.data, self.header.e_shoff, self.header.section_count(self.data), self.header.e_shentsize) {
            Some(None) => Ok(&[]),
            Some(Some(w)) => Ok(self.data.rows(w)),
            None => Err(failure(window_errno::<R,64>(self.data, self.header.e_shoff,
                self.header.section_count(self.data), self.header.section_errno(self.data), self.header.e_shentsize), "malformed ELF")),
        }
    }

    closed spec fn index(&self) -> Result<usize, Error> {
        match self.header.name_index(self.data) { Some(i) => Ok(i as usize), None => Err(failure(self.header.index_errno(self.data), "malformed ELF")) }
    }

    closed spec fn row_kind(&self, row: &WireRow) -> RowKind {
        RowKind {kind:spec_u32_from_le_bytes(row.0@.subrange(4, 8)),
            compressed: spec_u64_from_le_bytes(row.0@.subrange(8, 16)) & 0x800 != 0}
    }

    closed spec fn string_bytes(&self, row: &WireRow) -> Result<&'a [u8], Error> {
        match elf_wire_rows::file_range(row.0@) {
            None => Ok(&[]),
            Some((at, len)) if available(self.data, at, len) => Ok(self.data.bytes(at, len)),
            Some((at, len)) => Err(failure(positioned_errno(self.data, at, len), "malformed ELF")),
        }
    }

    closed spec fn resolved_program_count(&self) -> Result<u32, Error> {
        match self.header.program_count(self.data) { Some(n) => Ok(n), None => Err(failure(self.header.program_errno(self.data), "malformed ELF")) }
    }

    closed spec fn program_bytes(&self) -> Result<u64, Error> {
        match window::<R,56>(self.data, self.header.e_phoff, self.header.program_count(self.data), self.header.e_phentsize) {
            Some(None) => Ok(0),
            Some(Some(w)) => Ok((56 * w.count) as u64),
            None => Err(failure(window_errno::<R,56>(self.data, self.header.e_phoff,
                self.header.program_count(self.data), self.header.program_errno(self.data), self.header.e_phentsize), "malformed ELF")),
        }
    }

    closed spec fn format_error() -> Error { Error::Format("malformed ELF") }
    closed spec fn compressed_names_error() -> Error { Error::Format("compressed ELF section names") }

    fn sections(&self) -> Result<&'a [WireRow], Error> {
        let mut cursor = self.reader();
        let result = self.header.section_headers(LittleEndian, &mut cursor);
        proof { phase_cache(self, &cursor); }
        match result {
            Ok(None) => Ok(&[]),
            Ok(Some(w)) => Ok(self.data.borrow_rows(w)),
            Err(e) => Err(structural_or_io(e)),
        }
    }

    fn name_index(&self) -> Result<usize, Error> {
        let mut cursor = self.reader();
        let result = self.header.section_strings_index(LittleEndian, &mut cursor);
        proof { phase_cache(self, &cursor); }
        match result {
            Ok(i) => Ok(i.0),
            Err(e) => Err(structural_or_io(e)),
        }
    }

    fn kind(&self, row: &WireRow) -> RowKind {
        RowKind {kind:row.sh_type(elf_wire_rows::LittleEndian),
            compressed:row.sh_flags(elf_wire_rows::LittleEndian) & 0x800 != 0}
    }

    fn strings(&self, row: &WireRow) -> Result<&'a [u8], Error> {
        let mut cursor = self.reader();
        let result = row.data(elf_wire_rows::LittleEndian, &mut cursor);
        proof { phase_cache(self, &cursor); }
        match result {
            Ok(bytes) => Ok(bytes),
            Err(e) => Err(structural_or_io(e)),
        }
    }

    fn program_count(&self) -> Result<u32, Error> {
        let mut cursor = self.reader();
        let result = self.header.phnum(LittleEndian, &mut cursor);
        proof { phase_cache(self, &cursor); }
        match result {
            Ok(n) => Ok(n),
            Err(e) => Err(structural_or_io(e)),
        }
    }

    fn programs(&self) -> Result<u64, Error> {
        let mut cursor = self.reader();
        let result = self.header.program_headers(LittleEndian, &mut cursor);
        proof { phase_cache(self, &cursor); }
        match result {
            Ok(None) => Ok(0),
            Ok(Some(w)) => Ok(56 * w.count as u64),
            Err(e) => Err(structural_or_io(e)),
        }
    }

    fn malformed(&self) -> Error { Error("malformed ELF") }
    fn compressed_names(&self) -> Error { Error("compressed ELF section names") }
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
    data.rows_at(w);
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
