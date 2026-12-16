//! Resolve the locked ELF reader's table coordinates over a positioned source.

use crate::{
    elf::{Headers, TableValues},
    elf_wire_admission::HeaderRead,
    elf_wire_rows::{self, RowRead, WireRow, wire_value},
    file_bytes::located,
    metadata_cache::{Slice, history::ReadFailure},
    slice::MemoryViews,
    table_driver::{
        self, Declared, Observation, Request, RowKind, Source, Terminal, Trace, map_ok,
    },
};
use vstd::bytes::{spec_u32_from_le_bytes, spec_u64_from_le_bytes};
use vstd::prelude::*;

verus! {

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

/// Errors observable at the editor boundary. Object's private diagnostics
/// are discarded by the native cache adapter, while positioned failures keep their cause.
#[derive(Clone, Copy)]
pub(super) enum Error { Malformed, Identification, UnsupportedVersion, CompressedNames, Io(ReadFailure),
    CompressedSection, Reserve, Native(crate::native_artifact::Error) }

pub(super) open spec fn read_failure(error: Error) -> Option<ReadFailure> {
    match error { Error::Io(e) => Some(e), _ => None }
}

// The native POD bridge supplies typed values at these exact wire offsets.
// The logical file length is supplied independently of the header.
pub(super) trait ImageData: Copy {
    spec fn size(self) -> u64;
    spec fn image(self) -> Seq<u8>;
}

impl ImageData for &Seq<u8> {
    open spec fn size(self) -> u64 { self.len() as u64 }
    open spec fn image(self) -> Seq<u8> { *self }
}

pub(super) open spec fn available<R: ImageData>(data: R, at: u64, len: u64) -> bool {
    at + len <= data.size()
}

pub(super) closed spec fn zero_fields(row:Seq<u8>) -> Zero {
    Zero {
        sh_size: wire_value!(row,32,u64),
        sh_link: wire_value!(row,40,u32),
        sh_info: wire_value!(row,44,u32),
    }
}

#[derive(Clone, Copy)]
pub(super) enum NumberField { Sections, Names, Programs }

pub(super) enum Number { Direct(u32), SectionZero(u64) }

pub(super) closed spec fn extended_value(field:NumberField, zero:Zero) -> Option<u32> {
    match field {
        NumberField::Sections => if zero.sh_size <= u32::MAX { Some(zero.sh_size as u32) } else { None },
        NumberField::Names => Some(zero.sh_link),
        NumberField::Programs => Some(zero.sh_info),
    }
}

pub(super) closed spec fn numbering(header:Header, field:NumberField) -> Result<Number,Error> {
    let direct = match field {
        NumberField::Sections => if header.e_shnum != 0 || header.e_shoff == 0 { Some(header.e_shnum as u32) } else { None },
        NumberField::Names => if 0 < header.e_shstrndx < 0xff00 { Some(header.e_shstrndx as u32) } else { None },
        NumberField::Programs => if header.e_phnum != 0xffff { Some(header.e_phnum as u32) } else { None },
    };
    let extended = match field {
        NumberField::Sections => header.e_shnum == 0,
        NumberField::Names => header.e_shstrndx == 0xffff,
        NumberField::Programs => header.e_phnum == 0xffff,
    };
    if let Some(value) = direct { Ok(Number::Direct(value)) }
    else if extended && header.e_shoff != 0 && header.e_shentsize == 64 {
        Ok(Number::SectionZero(header.e_shoff))
    } else { Err(Error::Malformed) }
}

// Partition the table independently of how it was read.
closed spec fn rows<C>(bytes:Seq<u8>, count:usize) -> Seq<WireRow<C>> {
    Seq::new(count as nat, |i:int| WireRow(choose|a:[u8;64]| a@ == elf_wire_rows::row_at(bytes,0,i), std::marker::PhantomData))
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

pub(super) closed spec fn contiguous<C>(bytes:Seq<u8>, count:usize, table:Seq<WireRow<C>>) -> bool {
    &&& table.len() == count
    &&& forall|i:int| 0 <= i < count ==>
        (#[trigger] table[i]).0@ == bytes.subrange(64*i,64*(i+1))
}

// This holds before admission, even for a table that can never be accepted.
proof fn partition<C>(bytes:Seq<u8>, count:usize)
    requires bytes.len() == 64 * count,
    ensures contiguous(bytes,count,rows::<C>(bytes,count)),
{
    assert forall|i:int| 0 <= i < count implies
        (#[trigger] rows::<C>(bytes,count)[i]).0@ == bytes.subrange(64*i,64*(i+1)) by {
        let raw = elf_wire_rows::row_at(bytes,0,i);
        let word = array(raw);
        assert(word@ == raw);
    }
}

pub(super) trait Views<'a>: MemoryViews<'a> + HeaderRead + RowRead + Sized {
    // The pinned count methods either return directly or request section zero.
    fn numbering(header:Header, field:NumberField) -> (r:Result<Number,Error>)
        ensures r == numbering(header,field);
    fn extended(field:NumberField, bytes:&[u8]) -> (r:Result<u32,Error>)
        requires bytes.len() == 64,
        ensures r == structural(extended_value(field,zero_fields(bytes@)));


    fn section_bytes(header:Header, count:u32) -> (r:Result<Option<u64>,Error>)
        ensures r == section_bytes(header,count);

    // The native POD cast preserves the contiguous initialized bytes.
    fn cast_rows(bytes:Slice<'a>, count:usize) -> (r:&'a [WireRow<Self>])
        requires bytes@.len() == 64 * count,
        ensures contiguous(bytes@,count,r@);
}

fn section_rows<'a,V:Views<'a>>(bytes:Slice<'a>, count:usize) -> (r:&'a [WireRow<V>])
    requires bytes@.len() == 64 * count,
    ensures r@ == rows::<V>(bytes@,count),
{
    let slice = V::cast_rows(bytes,count);
    proof {
        let expected = rows::<V>(bytes@,count);
        partition::<V>(bytes@,count);
        assert forall|i:int| 0 <= i < count implies #[trigger] slice@[i] == expected[i] by {
            assert(slice@[i].0 =~= expected[i].0);
        }
        assert(slice@ =~= expected);
    }
    slice
}

pub(super) open spec fn byte_reply<R:ImageData>(data:R, at:u64, len:u64) -> Result<Seq<u8>,Error> {
    if available(data,at,len) { Ok(data.image().subrange(at as int,at+len)) } else { Err(Error::Malformed) }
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
            table_driver::refines((byte_reply(self,at,len),seq![(at,len)]),
                map_ok(r, |bytes:Slice| bytes@),seq![(at,len)],final(state).terminal(),|e| read_failure(e)),
            final(state).terminal() is Some ==> len > 0 && available(self,at,len),
            r matches Ok(bytes) ==> self.image().len() <= u64::MAX &&
                bytes@.len() == len && located(self.image(), at as int, bytes@)
                && self.borrowed(final(state),at,len,bytes.pointer());

}

spec fn maybe(key: Option<Request>) -> Seq<Request> {
    match key { Some(q) => seq![q], None => Seq::empty() }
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

impl Header {
    spec fn number<R:ImageData>(self, data:R, field:NumberField) -> (Option<u32>,Seq<Request>) {
        match numbering(self,field) {
            Ok(Number::Direct(value)) => (Some(value),Seq::empty()),
            Ok(Number::SectionZero(at)) => (
                if available(data,at,64) { extended_value(field,zero_fields(data.image().subrange(at as int,at+64))) }
                else { None },
                seq![(at,64u64)]
            ),
            Err(_) => (None,Seq::empty()),
        }
    }

    spec fn section_count<R:ImageData>(self, data:R) -> Option<u32> { self.number(data,NumberField::Sections).0 }
    spec fn name_index<R:ImageData>(self, data:R) -> Option<u32> { self.number(data,NumberField::Names).0 }
    spec fn program_count<R:ImageData>(self, data:R) -> Option<u32> { self.number(data,NumberField::Programs).0 }

    spec fn section_table<R:ImageData>(self, data:R) -> (Option<Option<usize>>,Seq<Request>) {
        let (count,prefix) = self.number(data,NumberField::Sections);
        match count {
            Some(n) => match section_bytes(self,n) {
                Ok(None) => (Some(None),prefix),
                Ok(Some(len)) => (
                    if available(data,self.e_shoff,len) { Some(Some(n as usize)) } else { None },
                    prefix.push((self.e_shoff,len))
                ),
                Err(_) => (None,prefix),
            },
            None => (None,prefix),
        }
    }

    fn count<'a,R:Slices<'a>>(&self, data:&R, field:NumberField, state:&mut R::State)
        -> (r:Result<u32,Error>)
        requires old(state).terminal() is None, data.ready(old(state)),
        ensures finished(data,self.number(*data,field).0,r,self.number(*data,field).1,old(state),final(state)),
    {
        broadcast use append_empty, append_one;
        match R::View::numbering(*self,field)? {
            Number::Direct(value) => Ok(value),
            Number::SectionZero(at) => {
                let bytes = data.read_bytes_at(at,64,state)?;
                R::View::extended(field,bytes.bytes())
            },
        }
    }

    fn section_headers<'a,R:Slices<'a>>(&self, data:&R, state:&mut R::State)
        -> (r:Result<Option<(Slice<'a>,usize)>,Error>)
        requires old(state).terminal() is None, data.ready(old(state)),
        ensures finished(data,self.section_table(*data).0,map_ok(r, |w:Option<(Slice,usize)>| match w { Some((_,count)) => Some(count), None => None }),
            self.section_table(*data).1,old(state),final(state)),
            r matches Ok(Some((bytes,count))) ==> bytes@.len() == 64 * count &&
                located(data.image(),self.e_shoff as int,bytes@) &&
                data.borrowed(final(state),self.e_shoff,(64*count) as u64,bytes.pointer()),
    {
        broadcast use append_assoc, append_empty, append_one;
        let count = self.count(data,NumberField::Sections,state)?;
        let Some(len) = R::View::section_bytes(*self,count)? else { return Ok(None); };
        let bytes = data.read_bytes_at(self.e_shoff,len,state)?;
        Ok(Some((bytes,count as usize)))
    }
}

// The pinned section table call validates its width before asking ReadRef
// for bytes. The positioned reader checks that the request fits the image.
pub(super) closed spec fn section_bytes(header:Header, count:u32) -> Result<Option<u64>,Error> {
    if header.e_shoff == 0 || count == 0 { Ok(None) }
    else if header.e_shentsize == 64 && count * 64 <= usize::MAX && count * 64 <= u64::MAX {
        Ok(Some((count*64) as u64))
    } else { Err(Error::Malformed) }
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

impl<'a, R: Slices<'a>> table_driver::Source<'a> for WireTables<R> {
    type Error = Error;
    type Raw = WireRow<R::View>;
    type State = R::State;

    open spec fn ready(&self, state: &Self::State) -> bool {
        Slices::ready(self.data,state)
    }

    closed spec fn section_rows(&self) -> Observation<Seq<Self::Raw>,Error> {
        let (table,reads) = self.header.section_table(self.data);
        let rows = match table {
            Some(None) => { let no_rows:&[Self::Raw] = &[]; Ok(no_rows@) },
            Some(Some(n)) => Ok(rows(self.data.image().subrange(self.header.e_shoff as int,self.header.e_shoff + 64 * n), n)),
            None => structural(None),
        };
        (rows,reads)
    }

    closed spec fn index(&self) -> Observation<usize,Error> {
        let index = self.header.name_index(self.data);
        (structural(match index { Some(i) => Some(i as usize), None => None }),
            self.header.number(self.data,NumberField::Names).1)
    }

    closed spec fn row_kind(&self, row:Self::Raw) -> RowKind {
        elf_wire_rows::row_kind(row.0@)
    }

    closed spec fn string_bytes(&self, row:Self::Raw) -> Observation<Seq<u8>,Error> {
        let region = elf_wire_rows::file_range(row.0@);
        let bytes = match region {
            None => { let nothing:&[u8] = &[]; Ok(nothing@) },
            Some((at,len)) => byte_reply(self.data,at,len),
        };
        (bytes,maybe(region))
    }

    closed spec fn resolved_program_count(&self) -> Observation<u32,Error> {
        let header = self.header;
        (structural(header.program_count(self.data)), header.number(self.data,NumberField::Programs).1)
    }

    open spec fn read_failure(error: Error) -> Option<ReadFailure> { read_failure(error) }
    closed spec fn format_error() -> Error { Error::Malformed }
    closed spec fn compressed_names_error() -> Error { Error::CompressedNames }

    fn sections(&self, state: &mut Self::State) -> Result<&'a [Self::Raw], Error> {
        match self.header.section_headers(&self.data,state)? {
            Some((bytes,count)) => Ok(section_rows::<R::View>(bytes,count)),
            None => Ok(&[]),
        }
    }

    fn name_index(&self, state: &mut Self::State) -> Result<usize, Error> {
        let index = self.header.count(&self.data,NumberField::Names,state)?;
        Ok(index as usize)
    }

    fn kind(&self, row:&Self::Raw) -> RowKind { R::View::kind(&row.0) }

    fn strings(&self, row:&Self::Raw, state:&mut Self::State) -> Result<&'a [u8],Error> {
        broadcast use append_empty, append_one;
        match R::View::range(&row.0) {
            Some((at,len)) => Ok(self.data.read_bytes_at(at,len,state)?.bytes()),
            None => Ok(&[]),
        }
    }

    fn program_count(&self, state: &mut Self::State) -> Result<u32, Error> {
        self.header.count(&self.data,NumberField::Programs,state)
    }

    fn malformed(&self) -> Error {
        Error::Malformed
    }
    fn compressed_names(&self) -> Error {
        Error::CompressedNames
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
pub(super) closed spec fn layout<C>(h:Header, data:&Seq<u8>, header_size:u64) -> Result<TableValues<WireRow<C>>,Error> {
    let image = data.image();
    let n = h.section_count(data)->Some_0;
    let i = h.name_index(data)->Some_0;
    let first = elf_wire_rows::row_at(image,h.e_shoff,0);
    let strings = elf_wire_rows::row_at(image,h.e_shoff,i as int);
    let (at,len) = elf_wire_rows::file_range(strings)->Some_0;
    let m = h.program_count(data)->Some_0;
    let directory = {
        &&& image.len() <= u64::MAX && header_size >= 64 && h.e_shnum < 0xff00
        &&& h.section_count(data) is Some && h.e_shoff != 0 && h.e_shentsize == 64
        &&& 64 * n <= usize::MAX && h.e_shoff + 64 * n <= image.len()
        &&& h.name_index(data) is Some && 0 < i < n
        &&& spec_u32_from_le_bytes(first.subrange(4,8)) == 0
        &&& spec_u32_from_le_bytes(strings.subrange(4,8)) == 3
    };
    let compressed = spec_u64_from_le_bytes(strings.subrange(8,16)) & 0x800 != 0;
    let payload = {
        &&& at + len <= image.len() && table_driver::terminated(image.subrange(at as int,at+len))
        &&& h.program_count(data) is Some && (m == 0) == (h.e_phoff == 0)
            && (m == 0 || h.e_phentsize == 56) && h.e_phoff + 56 * m <= image.len()
    };
    if !directory { Err(Error::Malformed) }
    else if compressed { Err(Error::CompressedNames) }
    else if !payload { Err(Error::Malformed) }
    else {
        Ok(TableValues {
            headers:Headers { size:image.len() as u64, header_size,
                section_headers:(h.e_shoff,(64*n) as u64), program_headers:(h.e_phoff,(56*m) as u64) },
            rows:rows(image.subrange(h.e_shoff as int,h.e_shoff + 64*n),n as usize),
            names:image.subrange(at as int,at+len),
        })
    }
}

proof fn row_offsets<C>(image:Seq<u8>, at:u64, n:usize)
    requires at + 64*n <= image.len(),
    ensures ({
        let rs = rows::<C>(image.subrange(at as int,at + 64*n),n);
        &&& rs.len() == n
        &&& forall|i:int| 0 <= i < n ==> (#[trigger] rs[i]).0@ == elf_wire_rows::row_at(image,at,i)
    }),
{
    let section = image.subrange(at as int,at + 64*n);
    let rs = rows::<C>(section,n);
    partition::<C>(section,n);
    assert forall|i:int| 0 <= i < n implies
        (#[trigger] rs[i]).0@ == elf_wire_rows::row_at(image,at,i) by {
        crate::file_bytes::subregion(image,at as int,section,64*i,rs[i].0@);
    }
}

pub(super) proof fn inspection_law<'a,R:Slices<'a>>(s:&WireTables<R>, shape:Declared)
    requires shape.file_size == s.data.size() == s.data.image().len(),
        shape.direct_sections == s.header.e_shnum, shape.section_offset == s.header.e_shoff,
        shape.program_offset == s.header.e_phoff, shape.program_stride == s.header.e_phentsize,
    ensures table_driver::inspection(s,shape,seq![(0u64,64u64)]).0
        == layout(s.header,&s.data.image(),shape.header_size),
{
    if let Some(Some(n)) = s.header.section_table(s.data).0 {
        row_offsets::<R::View>(s.data.image(),s.header.e_shoff,n);
    }
}

proof fn admitted_name<C>(image: Seq<u8>, header: Header, t: TableValues<WireRow<C>>, i: int)
    requires layout(header,&image,t.headers.header_size) == Ok(t), 0 <= i < t.rows.len(),
    ensures ({
        let index = header.name_index(&image)->Some_0 as int;
        let table_at = elf_wire_rows::file_range(t.rows[index].0@)->Some_0.0;
        let start = table_at + elf_wire_rows::name_index(t.rows[i].0@);
        match elf_wire_rows::observation(t.rows[i].0@, t.names) {
            Ok(Some((name, _, _))) => located(image, start, name),
            _ => true,
        }
    }),
{
    row_offsets::<C>(image,header.e_shoff,header.section_count(&image)->Some_0 as usize);
    let index = header.name_index(&image)->Some_0 as int;
    let table_at = elf_wire_rows::file_range(t.rows[index].0@)->Some_0.0;
    elf_wire_rows::name_origin(image, header.e_shoff, i, table_at, t.names);
}

}
