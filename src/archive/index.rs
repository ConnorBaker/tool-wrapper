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
    /// An error from this visit's positioned reader survives to the caller.
    pub(super) open spec fn propagated<E,T>(prior: Seq<E>, errors: Seq<E>, r: Result<T,E>) -> bool {
        errors == prior || (r matches Err(e) && errors == prior.push(e))
    }
}

proof_trait! {
    trait TableIo {
        spec {
            spec fn image(&self) -> Seq<u8>;
            spec fn header_reads(&self) -> Seq<u64>;
            spec fn read_errors(&self) -> Seq<Self::Error>;
            spec fn resources_available(&self) -> bool;
        }
        type Error;
        fn read(&mut self, start:u64, len:u64) -> (r:Result<Vec<u8>,Self::Error>) {
            ensures final(self).header_reads() == old(self).header_reads(),
                final(self).read_errors() == match r { Ok(_) => old(self).read_errors(), Err(e) => old(self).read_errors().push(e) },
                r matches Ok(bytes) ==> bytes.len() == len && located(old(self).image(), start as int, bytes@),
                old(self).resources_available() && start as int + len <= old(self).image().len() ==> r is Ok,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures final(io).header_reads() == old(io).header_reads(),
        propagated(old(io).read_errors(),final(io).read_errors(),r),
        r matches Ok(table) ==> from_range(old(io).image(), range, &table),
        old(io).resources_available() &&
            (range matches Some(region) ==> region.start as int + region.size <= old(io).image().len()) ==> r is Ok,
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

    pub(super) open spec fn snapshot(image: Seq<u8>, magic: Seq<u8>, headers: Seq<Indexed>, table: &Table) -> bool {
        &&& located(image, 0, magic) && located(image, table.start as int, table.bytes@)
        &&& headers_located(image,headers)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures ordered(headers@) ==> r.is_some() == (offset as int + len <= size &&
            available(magic.len() as nat, headers@, table.start, table.bytes.len() as nat, offset, len)),
        r matches Some(bytes) ==> bytes.len() == len && offset as int + len <= size &&
        forall|image:Seq<u8>| image.len() == size && #[trigger] snapshot(image, magic@, headers@, table) ==>
            located(image, offset as int, bytes@),
))]
pub(super) fn read_snapshot<'a>(
    size: u64,
    magic: &'a [u8],
    headers: &'a [Indexed],
    table: &'a Table,
    offset: u64,
    len: u64,
) -> Option<&'a [u8]> {
    range_end(offset, len, size)?;
    if len == 0 {
        let empty: &[u8] = &[];
        proof! { assert forall|image:Seq<u8>| image.len() == size && #[trigger] snapshot(image,magic@,headers@,table) implies
        located(image,offset as int,empty@) by { assert(image.subrange(offset as int,offset as int) =~= empty@); } }
        return Some(empty);
    }
    if let Some(bytes) = within(magic, 0, offset, len) {
        return Some(bytes);
    }
    if let Some(bytes) = within(&table.bytes, table.start, offset, len) {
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
            proof! { assert forall|image:Seq<u8>| image.len() == size && #[trigger] snapshot(image,magic@,headers@,table)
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
        forall|image:Seq<u8>| image.len() == size && #[trigger] snapshot(image,magic@,headers@,table) ==> {
            let region = image.subrange(start as int,end as int);
            &&& ordered(headers@) ==> r.is_some() == (start <= end <= size &&
                available(magic.len() as nat,headers@,table.start,table.bytes.len() as nat,start,(end-start) as u64)
                && region.contains(delimiter))
            &&& r matches Some(name) ==> located(image,start as int,name@) && image[start+name.len()] == delimiter
        },
))]
pub(super) fn read_until_snapshot<'a>(
    size: u64,
    magic: &'a [u8],
    headers: &'a [Indexed],
    table: &'a Table,
    start: u64,
    end: u64,
    delimiter: u8,
) -> Option<&'a [u8]> {
    let len = end.checked_sub(start)?;
    let region = read_snapshot(size, magic, headers, table, start, len)?;
    let result = read_until(region, 0, len, delimiter);
    proof! {
        assert(region@.subrange(0, len as int) =~= region@);
        assert forall|image:Seq<u8>| image.len() == size && #[trigger] snapshot(image,magic@,headers@,table)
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

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures table_entry(table.bytes@,at) == match r {Some(name) => Some(name@),None => None},
        r matches Some(name) ==> name.len() > 0 && !name@.contains(0) &&
            forall|image:Seq<u8>| #[trigger] located(image,table.start as int,table.bytes@) ==>
                located(image,table.start + at,name@),
))]
pub(super) fn table_path(table: &Table, at: u64) -> Option<&[u8]> {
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
    let name = &suffix[..end - 1];
    if name.contains(&0) {
        return None;
    }
    proof! {
        assert(table.bytes@.subrange(at as int,at+name.len()) =~= name@);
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

    proof fn inline_prefix(field: Seq<u8>, candidate: Seq<u8>)
        ensures ({
            let n = candidate.len() as int;
            let delimiter = if field.contains(b'/') { b'/' } else { b' ' };
            let delimited = (n < field.len() ==> field[n] == delimiter) && !candidate.contains(delimiter);
            (n <= field.len() && field.take(n) == candidate && delimited) == (inline_name(field) == candidate)
        }),
    {
        let delimiter = if field.contains(b'/') { b'/' } else { b' ' };
        field.index_of_first_ensures(delimiter);
        let end = position(field, delimiter);
        let n = candidate.len() as int;
        if n > end && field.take(n) == candidate && n <= field.len() && end < field.len() {
            assert(candidate[end] == field[end]);
        }
        if candidate == inline_name(field) && candidate.contains(delimiter) {
            let i = choose|i:int| 0 <= i < candidate.len() && candidate[i] == delimiter;
            assert(candidate[i] == field[i]);
        }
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
    ensures r matches Some(name) ==> name@ == candidate@ && accepted(*entry, table, name@),
        r.is_some() == named(entry.raw@.take(16),table.bytes@,candidate@),
))]
pub(super) fn path<'a>(entry: &'a Indexed, table: &'a Table, candidate: &[u8]) -> Option<&'a [u8]> {
    proof! { broadcast use vstd::seq::lemma_seq_subrange_composition; }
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
        table_path(table, crate::decimal::parse(digits)?)?
    } else {
        // object supplies the candidate. Check its terminator in the original field.
        proof! { inline_prefix(field@,candidate@); }
        let n = candidate.len();
        if n == 0 || n > field.len() || candidate.contains(&0) {
            return None;
        }
        let delimited = if field.contains(&b'/') {
            n < field.len() && field[n] == b'/' && !candidate.contains(&b'/')
        } else {
            (n == field.len() || field[n] == b' ') && !candidate.contains(&b' ')
        };
        if !delimited {
            return None;
        }
        proof! { assert(field@.take(n as int) =~= entry.raw@.subrange(0,n as int)); }
        &field[..n]
    };
    if crate::bytes::equal(name, candidate) {
        Some(name)
    } else {
        None
    }
}
