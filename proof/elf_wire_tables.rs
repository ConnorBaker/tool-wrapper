//! Resolve the locked ELF reader's table coordinates over a positioned source.

use crate::{
    elf::TableValues,
    elf_wire_rows::{self, wire_value},
    file_bytes::located,
    metadata_cache::{Slice, history::ReadFailure},
    object_contracts::row_bytes,
    object_layout as layout,
    object_row,
    slice::MemoryViews,
    table_driver::{self, Declared, Observation, Request, Source, Trace, append_has_prefix, map_ok},
};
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
        sh_size: wire_value!(row,layout::SH_SIZE,u64),
        sh_link: wire_value!(row,layout::SH_LINK,u32),
        sh_info: wire_value!(row,layout::SH_INFO,u32),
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

// A table denotes the wire bytes at each physical row coordinate.
pub(super) closed spec fn rows(image:Seq<u8>, at:u64, count:usize) -> Seq<Seq<u8>> {
    Seq::new(count as nat, |i:int| elf_wire_rows::row_at(image,at,i))
}

pub(super) trait Views<'a>: MemoryViews<'a> + Sized {
    // The pinned count methods either return directly or request section zero.
    fn numbering(header:Ghost<Header>, field:NumberField) -> (r:Result<Number,Error>)
        ensures r == numbering(header@,field);
    fn extended(field:NumberField, bytes:&[u8]) -> (r:Result<u32,Error>)
        requires bytes.len() == 64,
        ensures r == structural(extended_value(field,zero_fields(bytes@)));


    fn section_bytes(header:Ghost<Header>, count:u32) -> (r:Result<Option<u64>,Error>)
        ensures r == section_bytes(header@,count);

    // The native POD cast preserves the contiguous initialized bytes.
    fn cast_rows(bytes:Slice<'a>, count:usize) -> (r:&'a [object_row::Header])
        requires bytes@.len() == 64 * count,
        ensures r@.map_values(|row:object_row::Header| row_bytes(&row)) == rows(bytes@,0,count);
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

}

pub(super) struct WireTables<R> {
    pub(super) header: Ghost<Header>,
    pub(super) section_offset: u64,
    pub(super) data: R,
}

impl<'a,R:Slices<'a>> WireTables<R> {
    fn count(&self, field:NumberField, state:&mut R::State)
        -> (r:Result<u32,Error>)
        requires old(state).terminal() is None, self.data.ready(old(state)),
        ensures finished(&self.data,self.header@.number(self.data,field).0,r,
            self.header@.number(self.data,field).1,old(state),final(state)),
    {
        broadcast use append_empty, append_one;
        match R::View::numbering(self.header,field)? {
            Number::Direct(value) => Ok(value),
            Number::SectionZero(at) => {
                let bytes = self.data.read_bytes_at(at,64,state)?;
                R::View::extended(field,bytes.bytes())
            },
        }
    }

    fn section_headers(&self, state:&mut R::State)
        -> (r:Result<Option<(Slice<'a>,usize)>,Error>)
        requires old(state).terminal() is None, self.data.ready(old(state)),
            self.section_offset == self.header@.e_shoff,
        ensures finished(&self.data,self.header@.section_table(self.data).0,
            map_ok(r, |w:Option<(Slice,usize)>| match w { Some((_,count)) => Some(count), None => None }),
            self.header@.section_table(self.data).1,old(state),final(state)),
            r matches Ok(Some((bytes,count))) ==> bytes@.len() == 64 * count &&
                located(self.data.image(),self.section_offset as int,bytes@) &&
                self.data.borrowed(final(state),self.section_offset,(64*count) as u64,bytes.pointer()),
    {
        broadcast use append_assoc, append_empty, append_one;
        let count = self.count(NumberField::Sections,state)?;
        let Some(len) = R::View::section_bytes(self.header,count)? else { return Ok(None); };
        let bytes = self.data.read_bytes_at(self.section_offset,len,state)?;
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

spec fn section_rows<R:ImageData>(h:Header,data:R) -> Observation<Seq<Seq<u8>>,Error> {
    let (table,calls) = h.section_table(data);
    let value = match table {
        Some(None) => Ok(Seq::empty()),
        Some(Some(n)) => Ok(rows(data.image(),h.e_shoff,n)),
        None => Err(Error::Malformed),
    };
    (value,calls)
}

spec fn names_index<R:ImageData>(h:Header,data:R) -> Observation<usize,Error> {
    let (n,calls) = h.number(data,NumberField::Names);
    (structural(match n { Some(i) => Some(i as usize), None => None }),calls)
}

spec fn string_bytes<R:ImageData>(data:R,row:Seq<u8>) -> Observation<Seq<u8>,Error> {
    let region = elf_wire_rows::file_range(row);
    let bytes = match region {
        None => { let nothing:&[u8] = &[]; Ok(nothing@) },
        Some((at,len)) => byte_reply(data,at,len),
    };
    (bytes,maybe(region))
}

spec fn programs<R:ImageData>(h:Header,data:R) -> Observation<u32,Error> {
    let (n,calls) = h.number(data,NumberField::Programs);
    (structural(n),calls)
}

impl<'a, R: Slices<'a>> table_driver::Source<'a> for WireTables<R> {
    type Error = Error;
    type State = R::State;

    open spec fn ready(&self, state: &Self::State) -> bool {
        self.section_offset == self.header@.e_shoff && Slices::ready(self.data,state)
    }

    open spec fn section_file(&self) -> (u64,u64) { (self.header@.e_shoff,self.data.size()) }

    closed spec fn section_rows(&self) -> Observation<Seq<Seq<u8>>,Error> {
        section_rows(self.header@,self.data)
    }

    closed spec fn index(&self) -> Observation<usize,Error> { names_index(self.header@,self.data) }

    closed spec fn string_bytes(&self, row:Seq<u8>) -> Observation<Seq<u8>,Error> {
        string_bytes(self.data,row)
    }

    closed spec fn resolved_program_count(&self) -> Observation<u32,Error> {
        programs(self.header@,self.data)
    }

    open spec fn read_failure(error: Error) -> Option<ReadFailure> { read_failure(error) }
    closed spec fn format_error() -> Error { Error::Malformed }
    closed spec fn compressed_names_error() -> Error { Error::CompressedNames }

    fn sections(&self, state: &mut Self::State) -> Result<&'a [object_row::Header], Error> {
        let Some((bytes,count)) = self.section_headers(state)? else {
            let empty = &[];
            assert(empty@.map_values(|row:object_row::Header| row_bytes(&row)) =~= Seq::empty());
            return Ok(empty);
        };
        let table = R::View::cast_rows(bytes,count);
        proof {
            let at = self.header@.e_shoff;
            let image = self.data.image();
            assert(rows(bytes@,0,count) =~= rows(image,at,count)) by {
                assert forall|i:int| 0 <= i < count implies
                    #[trigger] elf_wire_rows::row_at(bytes@,0,i) == elf_wire_rows::row_at(image,at,i) by {
                        crate::file_bytes::subregion(image,at as int,bytes@,64*i,elf_wire_rows::row_at(bytes@,0,i));
                    }
            }
        }
        Ok(table)
    }

    fn name_index(&self, state: &mut Self::State) -> Result<usize, Error> {
        let index = self.count(NumberField::Names,state)?;
        Ok(index as usize)
    }

    fn strings(&self, row:&object_row::Header, state:&mut Self::State) -> Result<&'a [u8],Error> {
        broadcast use append_empty, append_one;
        match object_row::range(row) {
            Some((at,len)) => Ok(self.data.read_bytes_at(at,len,state)?.bytes()),
            None => Ok(&[]),
        }
    }

    fn program_count(&self, state: &mut Self::State) -> Result<u32, Error> {
        self.count(NumberField::Programs,state)
    }

    fn malformed(&self) -> Error {
        Error::Malformed
    }
    fn compressed_names(&self) -> Error {
        Error::CompressedNames
    }
}

// Extended numbering revisits one section-zero window. The exact plan
// can also request the header, the section array and the selected names.
pub(super) proof fn inspection_bound<'a,R:Slices<'a>>(s: &WireTables<R>, shape:Declared)
    ensures
        table_driver::inspection(s,shape,seq![(0u64,64u64)]).1.len() <= 6,
        table_driver::inspection(s,shape,seq![(0u64,64u64)]).1.to_set().len() <= 4,
{
    broadcast use append_has_prefix, Seq::to_set_ensures;
    let h = s.header@;
    let prefix = seq![(0u64,64u64)];
    let sections = s.section_rows();
    let index = s.index();
    let row = sections.0->Ok_0[index.0->Ok_0 as int];
    let strings = s.string_bytes(row);
    let programs = s.resolved_program_count();
    let calls = table_driver::inspection(s,shape,prefix).1;
    let all = prefix + sections.1 + index.1 + strings.1 + programs.1;
    assert(calls.is_prefix_of(all));
    let n = h.section_count(s.data)->Some_0;
    let zero = (h.e_shoff,64u64);
    let table = (h.e_shoff,(n * 64) as u64);
    let name = elf_wire_rows::file_range(row)->Some_0;
    let keys = set![(0u64,64u64), zero, table, name];
    assert(sections.1.len() <= 2 && index.1.len() <= 1 && strings.1.len() <= 1 && programs.1.len() <= 1);
    assert forall|i:int| 0 <= i < all.len() implies keys.contains(#[trigger] all[i]) by {
        if i < prefix.len() {}
        else if i < prefix.len() + sections.1.len() {}
        else if i < prefix.len() + sections.1.len() + index.1.len() {}
        else if i < prefix.len() + sections.1.len() + index.1.len() + strings.1.len() {}
    }
    assert forall|key:Request| #[trigger] calls.to_set().contains(key) implies keys.contains(key) by {
        let i = choose|i:int| 0 <= i < calls.len() && calls[i] == key;
        assert(calls[i] == all[i]);
    }
    vstd::set_lib::lemma_len_subset(calls.to_set(),keys);
}

// Interpret the pinned wire observations with the same shared admission law.
pub(super) closed spec fn layout(h:Header, data:&Seq<u8>, shape:Declared) -> Result<TableValues,Error> {
    table_driver::evaluate(shape,Seq::empty(),section_rows(h,data),names_index(h,data),
        |row| string_bytes(data,row),programs(h,data),Error::Malformed,Error::CompressedNames).0
}

pub(super) proof fn inspection_law<'a,R:Slices<'a>>(s:&WireTables<R>, shape:Declared)
    requires shape.file_size == s.data.size() == s.data.image().len(),
        shape.direct_sections == s.header@.e_shnum, shape.section_offset == s.header@.e_shoff,
        shape.program_offset == s.header@.e_phoff, shape.program_stride == s.header@.e_phentsize,
    ensures table_driver::inspection(s,shape,seq![(0u64,64u64)]).0
        == layout(s.header@,&s.data.image(),shape),
{}

proof fn admitted_name(image: Seq<u8>, header: Header, t: TableValues, i: int)
    requires layout(header,&image,Declared {
        file_size:image.len() as u64, header_size:t.headers.header_size, section_offset:header.e_shoff,
        direct_sections:header.e_shnum, program_offset:header.e_phoff, program_stride:header.e_phentsize,
    }) == Ok(t), 0 <= i < t.rows.len(),
    ensures ({
        let index = header.name_index(&image)->Some_0 as int;
        let table_at = elf_wire_rows::file_range(t.rows[index])->Some_0.0;
        let start = table_at + elf_wire_rows::name_index(t.rows[i]);
        match elf_wire_rows::observation(t.rows[i], t.names) {
            Ok(Some((name, _, _))) => located(image, start, name),
            _ => true,
        }
    }),
{
    let index = header.name_index(&image)->Some_0 as int;
    let table_at = elf_wire_rows::file_range(t.rows[index])->Some_0.0;
    elf_wire_rows::name_origin(image, header.e_shoff, i, table_at, t.names);
}

}
