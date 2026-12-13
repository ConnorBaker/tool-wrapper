//! A sparse view for object: magic, the headers it can request, and the GNU
//! name table. All returned slices come from previously positioned reads.

use super::header::{self, Raw};
use crate::bytes::first;
#[cfg(verus_keep_ghost)]
use crate::bytes::position;
#[cfg(verus_keep_ghost)]
pub(super) use crate::file_bytes::{located, subregion};
use crate::file_bytes::{range_end, read_until, within};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// A path borrows either an inline field or the retained name table.
// The proof observes the address of this same slice until callback entry.
#[cfg(not(verus_keep_ghost))]
pub(super) type Name<'a> = &'a [u8];
#[cfg(verus_keep_ghost)]
pub(super) use crate::metadata_cache::Slice as Name;
#[cfg(verus_keep_ghost)]
use crate::{elf_wire_admission::MemoryViews, metadata_cache::Placement};

// In the proof the vector distinguishes owners with equal header bytes.
#[cfg(not(verus_keep_ghost))]
pub(super) type Headers = [Indexed];
#[cfg(verus_keep_ghost)]
pub(super) type Headers = Vec<Indexed>;

verus! {
    pub(super) trait NameStorage: Placement + for<'a> MemoryViews<'a> {
        fn shared_vec<'a>(v:&'a Vec<u8>) -> (r:Name<'a>)
            ensures r@ == v@, r.pointer() == Self::allocation(v);

        spec fn header(headers:&Headers, i:int) -> *const u8;
        fn raw(headers:&Headers,i:usize) -> (r:Name<'_>)
            requires i < headers.len(),
            ensures r@ == headers@[i as int].raw@,
                r.pointer() == Self::header(headers,i as int);
    }

    pub(super) type Origin = (*const u8,int);

    pub(super) open spec fn borrowed(name:Name<'_>,at:Origin) -> bool {
        crate::metadata_cache::displaced(name.pointer(),at.0,at.1)
    }
}

#[cfg(not(verus_keep_ghost))]
use std::convert::identity as spelling;
#[cfg(verus_keep_ghost)]
#[verus_spec(r => ensures r@ == name@,)]
fn spelling(name: Name<'_>) -> &[u8] {
    name.bytes()
}

pub(super) struct Indexed {
    pub offset: u64,
    pub raw: Raw,
    pub visit: bool,
}

pub(super) struct TableRange {
    pub(super) start: u64,
    pub(super) size: u64,
}

pub(super) struct Table {
    pub(super) start: u64,
    pub(super) bytes: Vec<u8>,
}

verus! {
    // No reader call is made for a failed reservation or an invalid table extent.
    pub(super) enum Request { Key, Header, Table, Bounds(u64,u64) }
    pub(super) enum Read<E> {
        Header(u64, Result<(),E>),
        // Record the owner after the caller fills it. Equal bytes or a
        // recycled numeric address alone do not identify that destination.
        Table(u64, u64, Result<Vec<u8>,E>),
        Unissued(Request,E),
    }
    pub(super) open spec fn fault<E>(event:Read<E>) -> Option<E> {
        match event {
            Read::Header(_,Err(e)) | Read::Table(_,_,Err(e)) | Read::Unissued(_,e) => Some(e),
            _ => None,
        }
    }
    pub(super) open spec fn errors<E>(events:Seq<Read<E>>) -> Seq<E> {
        events.filter_map(|event:Read<E>| fault(event))
    }
    pub(super) proof fn observed<E>(events:Seq<Read<E>>, event:Read<E>)
        ensures errors(events.push(event)) == match fault(event) {Some(e) => errors(events).push(e),None => errors(events)},
    {
        let all = events.push(event);
        assert(all.take(events.len() as int) =~= events && all.take(events.len() as int+1) =~= all);
        all.lemma_filter_map_take_succ(|effect:Read<E>| fault(effect),events.len() as int);
    }
    pub(super) open spec fn report<E,T>(reply:Result<T,E>) -> Result<(),E> {
        match reply {Ok(_) => Ok(()),Err(e) => Err(e)}
    }
    pub(super) open spec fn table_history<E>(before:Seq<Read<E>>, after:Seq<Read<E>>,
        start:u64, size:u64, reply:Result<Vec<u8>,E>) -> bool {
        if reply is Ok && size == 0 {
            after == before
        } else {
            (size > 0 && after == before.push(Read::Table(start,size,reply))) ||
                (reply matches Err(e) && (after == before.push(Read::Unissued(Request::Table,e))
                    || after == before.push(Read::Unissued(Request::Bounds(start,size),e))))
        }
    }

    pub(super) open spec fn measured<E,T>(prior: Seq<E>, errors: Seq<E>, r: Result<T,E>) -> bool {
        match r {
            Ok(_) => errors == prior,
            Err(e) => errors == prior.push(e) && errors.len() > prior.len(),
        }
    }

    /// The first failed read or reservation ends this visit with its original cause.
    pub(super) open spec fn propagated<E,T>(prior: Seq<E>, errors: Seq<E>, r: Result<T,E>) -> bool {
        errors == prior || measured(prior,errors,r)
    }
}

proof_trait! {
    trait Reader {
        spec {
            spec fn image(&self) -> Seq<u8>;
            spec fn history(&self) -> Seq<Read<Self::Error>>;
            open spec fn faults(&self) -> Seq<Self::Error> { errors(self.history()) }
            spec fn resources_available(&self) -> bool;
            #[verifier::prophetic]
            spec fn follows(&self, prior:&Self) -> bool;
            #[verifier::prophetic]
            spec fn ready(&self) -> bool;
        }
        type Error;
    }
}

proof_trait! {
    trait TableIo: Reader {
        spec { type Placement: NameStorage; }
        fn read(&mut self, start:u64, len:u64) -> (r:Result<Vec<u8>,Self::Error>) {
            requires old(self).ready(), start >= 8,
            ensures table_history(old(self).history(),final(self).history(),start,len,r),
                retained(old(self),final(self)),
                measured(old(self).faults(),final(self).faults(),r),
                r matches Ok(bytes) ==> bytes.len() == len && located(old(self).image(), start as int, bytes@),
                old(self).resources_available() && len <= usize::MAX && start as int + len <= old(self).image().len() ==> r is Ok,
        }
    }
}

verus! {
    #[verifier::prophetic]
    pub(super) open spec fn reservation<I:Reader+?Sized,T>(before:&I, after:&I, kind:Request, r:Result<T,I::Error>) -> bool {
        match r {
            Ok(_) => after == before,
            Err(e) => retained(before,after) &&
                after.history() == before.history().push(Read::Unissued(kind,e)) &&
                measured(before.faults(),after.faults(),r),
        }
    }

    // Carry every established reader prefix through the next effect.
    #[verifier::prophetic]
    pub(super) open spec fn retained<I:Reader+?Sized>(before:&I, after:&I) -> bool {
        &&& after.ready() && after.image() == before.image()
        &&& before.history().len() <= after.history().len()
        &&& forall|p:&I| #[trigger] before.follows(p) ==> after.follows(p)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).ready(), range matches Some(region) ==> region.start >= 8,
    ensures match range {
            Some(region) => table_history(old(io).history(),final(io).history(),region.start,region.size,
                match r {Ok(table) => Ok(table.bytes), Err(e) => Err(e)}),
            None => final(io).history() == old(io).history(),
        },
        retained(old(io),final(io)),
        measured(old(io).faults(),final(io).faults(),r),
        r matches Ok(table) ==> from_range(old(io).image(), range, &table),
        old(io).resources_available() &&
            (range matches Some(region) ==> region.size <= usize::MAX && region.start as int + region.size <= old(io).image().len()) ==> r is Ok,
))]
pub(super) fn load_table<I: TableIo>(
    io: &mut I,
    range: Option<TableRange>,
) -> Result<Table, I::Error> {
    match range {
        Some(region) => Ok(Table {
            start: region.start,
            bytes: io.read(region.start, region.size)?,
        }),
        None => {
            proof! { assert(io.image().subrange(0, 0) =~= Seq::<u8>::empty()); }
            Ok(Table {
                start: 0,
                bytes: Vec::new(),
            })
        }
    }
}

verus! {
    pub(super) open spec fn received<E>(history:Seq<Read<E>>, table:&Table) -> bool {
        table.bytes.len() == 0 || (history.len() > 0 &&
            history.last() == Read::Table(table.start,table.bytes.len() as u64,Ok(table.bytes)))
    }

    pub(super) open spec fn from_range(image: Seq<u8>, range: Option<TableRange>, table: &Table) -> bool {
        &&& located(image,table.start as int,table.bytes@)
        &&& match range {
            Some(r) => table.start == r.start && table.bytes.len() == r.size,
            None => table.start == 0 && table.bytes.len() == 0,
        }
    }

    pub(super) open spec fn headers_located(image: Seq<u8>, headers: Seq<Indexed>) -> bool {
        forall|i:int| 0 <= i < headers.len() ==> located(image,(#[trigger] headers[i]).offset as int,headers[i].raw@)
    }

    pub(super) open spec fn ordered(headers: Seq<Indexed>) -> bool {
        forall|i:int, j:int| 0 <= i < j < headers.len() ==>
            (#[trigger] headers[i]).offset < (#[trigger] headers[j]).offset
    }

    /// Extend the sparse index with a newly retained physical header.
    pub(super) proof fn retain(image: Seq<u8>, headers: Seq<Indexed>, entry: Indexed)
        requires ordered(headers), headers_located(image, headers),
            headers.len() > 0 ==> headers.last().offset < entry.offset,
            located(image, entry.offset as int, entry.raw@),
        ensures ordered(headers.push(entry)), headers_located(image,headers.push(entry)),
    {
        let next = headers.push(entry);
        assert forall|i:int, j:int| 0 <= i < j < next.len() implies
            (#[trigger] next[i]).offset < (#[trigger] next[j]).offset by {
            if j == headers.len() && i + 1 < j { assert(headers[i].offset < headers.last().offset); }
        }
    }

    pub(super) open spec fn available(magic_len: nat, headers: Seq<Indexed>, table_start: u64,
        table_len: nat, offset: u64, len: u64) -> bool {
        len == 0 || offset as int + len <= magic_len ||
            (table_start <= offset && offset as int + len <= table_start as int + table_len) ||
            (exists|i:int| 0 <= i < headers.len() && (#[trigger] headers[i]).offset <= offset &&
                offset as int + len <= headers[i].offset as int + header::LENGTH)
    }

    pub(super) open spec fn snapshot(image: Seq<u8>, magic: Seq<u8>, headers: Seq<Indexed>, table: (u64, Seq<u8>)) -> bool {
        &&& located(image, 0, magic) && located(image, table.0 as int, table.1)
        &&& headers_located(image,headers)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures ordered(headers@) ==> r.is_some() == (offset as int + len <= size &&
            available(magic.len() as nat, headers@, table.0, table.1.len() as nat, offset, len)),
        r matches Some(bytes) ==> bytes.len() == len && offset as int + len <= size &&
        forall|image:Seq<u8>| image.len() == size && #[trigger] snapshot(image, magic@, headers@, (table.0,table.1@)) ==>
            located(image, offset as int, bytes@),
))]
pub(super) fn read_snapshot<'a>(
    size: u64,
    magic: &'a [u8],
    headers: &'a [Indexed],
    table: (u64, &'a [u8]),
    offset: u64,
    len: u64,
) -> Option<&'a [u8]> {
    range_end(offset, len, size)?;
    if len == 0 {
        let empty: &[u8] = &[];
        proof! { assert forall|image:Seq<u8>| image.len() == size && #[trigger] snapshot(image,magic@,headers@,(table.0,table.1@)) implies
        located(image,offset as int,empty@) by { assert(image.subrange(offset as int,offset as int) =~= empty@); } }
        return Some(empty);
    }
    if let Some(bytes) = within(magic, 0, offset, len) {
        return Some(bytes);
    }
    if let Some(bytes) = within(table.1, table.0, offset, len) {
        return Some(bytes);
    }
    let mut lo = 0;
    let mut hi = headers.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant offset as int + len <= size, lo <= hi <= headers.len(),
            ordered(headers@) ==> forall|j:int| 0 <= j < headers.len()
                && (#[trigger] headers@[j]).offset <= offset
                && offset as int + len <= headers@[j].offset as int + header::LENGTH ==> lo <= j < hi,
        decreases hi-lo,
    ))]
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let entry = &headers[mid];
        if offset < entry.offset {
            hi = mid;
        } else if let Some(bytes) = within(&entry.raw, entry.offset, offset, len) {
            proof! { assert forall|image:Seq<u8>| image.len() == size && #[trigger] snapshot(image,magic@,headers@,(table.0,table.1@))
            implies located(image,offset as int,bytes@) by { assert(located(image,entry.offset as int,headers@[mid as int].raw@)); } }
            return Some(bytes);
        } else {
            lo = mid + 1;
        }
    }
    None
}

// ReadRef supplies an exclusive search range. The delimiter must occur
// inside the requested, retained region and is omitted from the returned bytes.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(name) ==> start <= end <= size && name.len() < end - start && !name@.contains(delimiter),
        forall|image:Seq<u8>| image.len() == size && #[trigger] snapshot(image,magic@,headers@,(table.0,table.1@)) ==> {
            let region = image.subrange(start as int,end as int);
            &&& ordered(headers@) ==> r.is_some() == (start <= end <= size &&
                available(magic.len() as nat,headers@,table.0,table.1.len() as nat,start,(end-start) as u64)
                && region.contains(delimiter))
            &&& r matches Some(name) ==> located(image,start as int,name@) && image[start+name.len()] == delimiter
        },
))]
pub(super) fn read_until_snapshot<'a>(
    size: u64,
    magic: &'a [u8],
    headers: &'a [Indexed],
    table: (u64, &'a [u8]),
    start: u64,
    end: u64,
    delimiter: u8,
) -> Option<&'a [u8]> {
    let len = end.checked_sub(start)?;
    let region = read_snapshot(size, magic, headers, table, start, len)?;
    let result = read_until(region, 0, len, delimiter);
    proof! {
        assert(region@.subrange(0, len as int) =~= region@);
        assert forall|image:Seq<u8>| image.len() == size && #[trigger] snapshot(image,magic@,headers@,(table.0,table.1@))
            implies image.subrange(start as int,end as int) == region@ &&
                (result matches Some(name) ==> located(image,start as int,name@) && image[start+name.len()] == delimiter) by {
            assert(located(image,start as int,region@));
            if let Some(name) = result {
                subregion(image, start as int, region@, 0, name@);
                assert(image[start+name.len()] == region@[name.len() as int]);
            }
        }
    }
    result
}

// GNU ar uses /table-index:member-offset when a thin member lives inside
// another archive. Its dependency is the containing archive's name.
verus! {
    pub(super) open spec fn nested_offset(field:Seq<u8>) -> Option<u64> {
        let raw = field.take(header::trim_end(field));
        let colon = position(raw,b':');
        let index = raw.subrange(1,colon);
        let member = raw.skip(colon+1);
        let at = crate::decimal::number(index);
        if raw.len() >= 4 && raw[0] == 47 && 1 < colon && colon+1 < raw.len() &&
            crate::decimal::digits(index) && at <= u64::MAX &&
            crate::decimal::digits(member) && crate::decimal::number(member) <= u64::MAX {
            Some(at as u64)
        } else {None}
    }

    pub(super) open spec fn table_entry(table:Seq<u8>, at:u64) -> Option<Seq<u8>> {
        let suffix = table.skip(at as int);
        let end = position(suffix,b'\n');
        let name = suffix.take(end-1);
        if at < table.len() && (at == 0 || (at >= 2 && table[at-2] == 47 && table[at-1] == 10)) &&
            2 <= end < suffix.len() && suffix[end-1] == 47 && !name.contains(0) {Some(name)} else {None}
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == nested_offset(field@),))]
pub(super) fn nested(field: &[u8]) -> Option<u64> {
    let raw = header::unpad(field);
    if raw.len() < 4 || raw[0] != b'/' {
        return None;
    }
    let colon = first(raw, b':');
    if colon < 2 || colon >= raw.len() - 1 {
        return None;
    }
    let at = crate::decimal::parse(&raw[1..colon])?;
    crate::decimal::parse(&raw[colon + 1..])?;
    Some(at)
}

verus! {
    pub(super) open spec fn table_origin<P:NameStorage>(table:&Table,offset:int) -> Origin {
        (P::allocation(&table.bytes), offset)
    }

    pub(super) open spec fn origin<P:NameStorage>(headers:&Headers,entry:&Indexed,table:&Table) -> Origin {
        let field = entry.raw@.take(16);
        match nested_offset(field) {
            Some(at) => table_origin::<P>(table,at as int),
            None if field[0] == b'/' => table_origin::<P>(table,name_offset(field)),
            None => (P::header(headers,headers@.index_of_first(*entry).unwrap()),0),
        }
    }
}

// Both native borrows use Range<usize>. The proof uses the pinned Rust
// implementation of this index operation, including pointer displacement.
macro_rules! loan {
    ($bytes:expr,$range:expr) => {{
        #[cfg(not(verus_keep_ghost))]
        {
            &$bytes[$range]
        }
        #[cfg(verus_keep_ghost)]
        {
            crate::elf_wire_admission::slice_index::<S::Placement>($bytes, $range)?
        }
    }};
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(name) ==> borrowed(name,table_origin::<S::Placement>(table,at as int)),
        table_entry(table.bytes@,at) == match r {Some(name) => Some(name@),None => None},
        r matches Some(name) ==> name@.len() > 0 && !name@.contains(0) &&
            forall|image:Seq<u8>| #[trigger] located(image,table.start as int,table.bytes@) ==>
                located(image,table.start + at,name@),
))]
pub(super) fn table_path<'a, #[cfg(verus_keep_ghost)] S: TableIo>(
    table: &'a Table,
    at: u64,
    #[cfg(verus_keep_ghost)] _source: Ghost<&S>,
) -> Option<Name<'a>> {
    let start = usize::try_from(at).ok()?;
    if start >= table.bytes.len()
        || (start != 0
            && (start < 2 || table.bytes[start - 2] != b'/' || table.bytes[start - 1] != b'\n'))
    {
        return None;
    }
    let suffix = &table.bytes[start..];
    let end = first(suffix, b'\n');
    if end < 2 || end >= suffix.len() || suffix[end - 1] != b'/' {
        return None;
    }
    // Borrow directly from the retained table at the validated coordinate.
    #[cfg(verus_keep_ghost)]
    let bytes = S::Placement::shared_vec(&table.bytes);
    #[cfg(not(verus_keep_ghost))]
    let bytes = table.bytes.as_slice();
    let name = loan!(bytes, start..start + (end - 1));
    proof! { assert(name@ =~= suffix@.take(end-1)); }
    if spelling(name).contains(&0) {
        return None;
    }
    proof! {
        assert(table.bytes@.subrange(at as int,at+name@.len()) =~= name@);
        assert forall|image:Seq<u8>| #[trigger] located(image,table.start as int,table.bytes@) implies
            located(image,table.start+at,name@) by {subregion(image,table.start as int,table.bytes@,at as int,name@);}
    }
    Some(name)
}

verus! {
    /// The decimal GNU name-table index occupies the entire unpadded field
    /// after the leading slash.
    pub(super) open spec fn name_offset(field: Seq<u8>) -> int {
        crate::decimal::number(field.subrange(1,header::trim_end(field)))
    }

    pub(super) open spec fn table_name(field: Seq<u8>, table: Seq<u8>) -> Option<Seq<u8>> {
        let end = header::trim_end(field);
        let at = name_offset(field);
        if end > 1 && header::trimmed(field,end) && crate::decimal::digits(field.subrange(1,end))
            && 0 <= at <= u64::MAX { table_entry(table, at as u64) } else { None }
    }

    // GNU gives slash priority so inline names can contain spaces.
    pub(super) open spec fn inline_name(field: Seq<u8>) -> Seq<u8> {
        let delimiter = if field.contains(b'/') { b'/' } else { b' ' };
        field.take(position(field, delimiter))
    }

    /// File coordinates for the name returned by object, measured from the
    /// physical header for an inline name or the string table for a GNU name.
    pub(super) open spec fn name_origin(image: Seq<u8>, field: Seq<u8>, header_start: u64,
        table: &Table, name: Seq<u8>) -> bool {
        if field[0] == b'/' {
            table_name(field,table.bytes@) == Some(name) && located(image,table.start + name_offset(field),name)
        } else { located(image,header_start as int,name) }
    }

    /// The only ordinary path the raw name field and GNU table can authorize.
    pub(super) open spec fn wire_name(field: Seq<u8>, table: Seq<u8>) -> Option<Seq<u8>> {
        if field.len() == 0 { None }
        else if field[0] == b'/' { table_name(field,table) }
        else {
            let name = inline_name(field);
            if name.len() > 0 && !name.contains(0) { Some(name) } else { None }
        }
    }

    pub(super) open spec fn named(field: Seq<u8>, table: Seq<u8>, candidate: Seq<u8>) -> bool {
        wire_name(field,table) == Some(candidate)
    }
}

verus! {
    pub(super) open spec fn accepted(entry: Indexed, table: &Table, name: Seq<u8>) -> bool {
        &&& wire_name(entry.raw@.take(16),table.bytes@) == Some(name)
        &&& name.len() > 0 && !name.contains(0)
        &&& forall|image: Seq<u8>| #[trigger] located(image, entry.offset as int, entry.raw@) &&
            located(image, table.start as int, table.bytes@) ==>
                name_origin(image,entry.raw@.take(16),entry.offset,table,name)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i < headers.len(), ordered(headers@), nested_offset(headers@[i as int].raw@.take(16)) is None,
    ensures r matches Some(name) ==> name@ == candidate@ && accepted(headers@[i as int], table, name@) &&
            borrowed(name,origin::<S::Placement>(headers,&headers@[i as int],table)),
        r.is_some() == named(headers@[i as int].raw@.take(16),table.bytes@,candidate@),
))]
pub(super) fn path<'a, #[cfg(verus_keep_ghost)] S: TableIo>(
    headers: &'a Headers,
    i: usize,
    table: &'a Table,
    candidate: &[u8],
    #[cfg(verus_keep_ghost)] source: Ghost<&S>,
) -> Option<Name<'a>> {
    proof! { broadcast use vstd::seq::lemma_seq_subrange_composition; }
    let entry = &headers[i];
    let field = header::name(&entry.raw);
    let name = if field[0] == b'/' {
        let raw = header::unpad(field);
        if raw.len() < 2 {
            return None;
        }
        let digits = &raw[1..];
        proof! {
            assert(digits@ =~= field@.subrange(1,header::trim_end(field@)));
        }
        table_path(
            table,
            crate::decimal::parse(digits)?,
            #[cfg(verus_keep_ghost)]
            source,
        )?
    } else {
        // Borrow the wire name at its original coordinate, then check object.
        let slash = first(field, b'/');
        let n = if slash < field.len() {
            slash
        } else {
            first(field, b' ')
        };
        proof! { field@.index_of_first_ensures(b'/'); }
        if n == 0 || candidate.len() != n || candidate.contains(&0) {
            return None;
        }
        proof! {
            assert(field@.take(n as int) =~= entry.raw@.subrange(0,n as int));
            // Strictly increasing file offsets identify the exact retained slot.
            headers@.index_of_first_ensures(*entry);
            assert(headers@.index_of_first(*entry) == Some(i as int));
        }
        #[cfg(verus_keep_ghost)]
        let bytes = S::Placement::raw(headers, i);
        #[cfg(not(verus_keep_ghost))]
        let bytes = &entry.raw;
        loan!(bytes, 0..n)
    };
    if crate::bytes::equal(spelling(name), candidate) {
        Some(name)
    } else {
        None
    }
}
