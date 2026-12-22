//! Borrow a GNU thin name from the current header or the one long-name table.

use super::header;
use crate::bytes::{borrowed::Slice, first};
#[cfg(verus_keep_ghost)]
use crate::bytes::{
    borrowed::{allocation, displaced},
    position,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
pub(super) type Name<'a> = &'a [u8];
#[cfg(verus_keep_ghost)]
pub(super) use crate::bytes::borrowed::Slice as Name;

#[cfg(not(verus_keep_ghost))]
use std::convert::identity as spelling;
#[cfg(verus_keep_ghost)]
#[verus_spec(r => ensures r@ == name@,)]
fn spelling(name: Name<'_>) -> &[u8] {
    name.bytes()
}

pub(super) enum Member<P> {
    Symbol,
    Names,
    External(P),
    Invalid,
}

verus! {
// A location in the current header or an exact displacement into the table.
pub(super) type Path = (Seq<u8>,Option<u64>);
pub(super) type Meaning = Member<Path>;

pub(super) open spec fn contents(table:&Option<Vec<u8>>) -> Option<Seq<u8>> {
    match table {None => None,Some(t) => Some(t@)}
}

pub(super) open spec fn table_entry(table:Seq<u8>, at:u64) -> Option<Seq<u8>> {
    let suffix = table.skip(at as int);
    let end = position(suffix,b'\n');
    let name = suffix.take(end-1);
    if at < table.len() && (at == 0 || (at >= 2 && table[at-2] == 47 && table[at-1] == 10)) &&
        2 <= end < suffix.len() && suffix[end-1] == 47 && !name.contains(0) {Some(name)} else {None}
}

pub(super) open spec fn inline(field:Seq<u8>) -> Seq<u8> {
    let delimiter = if field.contains(b'/') { b'/' } else { b' ' };
    field.take(position(field,delimiter))
}

pub(super) open spec fn reference(raw:Seq<u8>) -> Option<u64> {
    let end = position(raw,b':');
    let token = raw.subrange(1,end);
    let at = crate::decimal::number(token);
    if end < 2 || !crate::decimal::digits(token) || at > u64::MAX ||
        end < raw.len() && (end+1 == raw.len() || !crate::decimal::digits(raw.skip(end+1))) {
        None
    } else { Some(at as u64) }
}

pub(super) open spec fn meaning(field:Seq<u8>,table:Option<Seq<u8>>) -> Meaning {
    let raw = field.take(header::trim_end(field));
    if raw == header::SYMBOL32@ || raw == header::SYMBOL64@ { Member::Symbol }
    else if raw == header::NAMES@ { if table is None {Member::Names} else {Member::Invalid} }
    else if raw.len() >= 3 && raw[0] == 35 && raw[1] == 49 && raw[2] == 47 { Member::Invalid }
    else if raw.len() > 0 && raw[0] == 47 {
        match (table,reference(raw)) {
            (Some(bytes),Some(at)) => match table_entry(bytes,at) {
                Some(path) => Member::External((path,Some(at))),
                None => Member::Invalid,
            },
            _ => Member::Invalid,
        }
    } else {
        let path = inline(field);
        if path.len() > 0 && !path.contains(0) {Member::External((path,None))} else {Member::Invalid}
    }
}

pub(super) open spec fn matches_path(path:Path,name:Name<'_>,table:&Option<Vec<u8>>) -> bool {
    &&& name@ == path.0
    &&& name@.len() > 0 && !name@.contains(0)
    &&& path.1 matches Some(at) ==> table matches Some(t) && displaced(name.pointer(),allocation(t),at as int)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(name) ==> displaced(name.pointer(),allocation(table),at as int)
        && name@.len() > 0 && !name@.contains(0),
        table_entry(table@,at) == match r { Some(name) => Some(name@),None => None },
))]
pub(super) fn table_path(table: &Vec<u8>, at: u64) -> Option<Name<'_>> {
    let start = usize::try_from(at).ok()?;
    if start >= table.len()
        || (start != 0 && (start < 2 || table[start - 2] != b'/' || table[start - 1] != b'\n'))
    {
        return None;
    }
    let suffix = &table[start..];
    let end = first(suffix, b'\n');
    if end < 2 || end >= suffix.len() || suffix[end - 1] != b'/' {
        return None;
    }
    let name = Slice::from_vec_range(table, start..start + (end - 1));
    #[cfg(not(verus_keep_ghost))]
    let name = name.bytes();
    proof! { assert(name@ =~= suffix@.take(end-1)); }
    if spelling(name).contains(&0) {
        return None;
    }
    Some(name)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires raw.len() >= 1 && raw[0] == b'/',
    ensures r == reference(raw@),
))]
pub(super) fn offset(raw: &[u8]) -> Option<u64> {
    // GNU's second token identifies a member in the named archive. Parsing
    // the outer file checks syntax. The inner archive determines its bounds.
    let end = first(raw, b':');
    if end < raw.len()
        && (end + 1 == raw.len() || !raw[end + 1..].iter().all(crate::decimal::is_digit))
    {
        return None;
    }
    proof! { assert(end>0); }
    crate::decimal::parse(&raw[1..end])
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires field.len() == 16,
    ensures match (meaning(field@,contents(table)),r) {
        (Member::External(path),Member::External(name)) => matches_path(path,name,table),
        (Member::Names,Member::Names) | (Member::Symbol,Member::Symbol) | (Member::Invalid,Member::Invalid) => true,
        _ => false,
    },
))]
pub(super) fn classify<'a>(field: &'a [u8], table: &'a Option<Vec<u8>>) -> Member<Name<'a>> {
    let raw = header::unpad(field);
    if crate::bytes::equal(raw, header::SYMBOL32) || crate::bytes::equal(raw, header::SYMBOL64) {
        return Member::Symbol;
    }
    if crate::bytes::equal(raw, header::NAMES) {
        return if table.is_none() {
            Member::Names
        } else {
            Member::Invalid
        };
    }
    if raw.len() >= 3 && raw[0] == b'#' && raw[1] == b'1' && raw[2] == b'/' {
        return Member::Invalid;
    }
    if !raw.is_empty() && raw[0] == b'/' {
        let (Some(bytes), Some(at)) = (table, offset(raw)) else {
            return Member::Invalid;
        };
        return match table_path(bytes, at) {
            Some(path) => Member::External(path),
            None => Member::Invalid,
        };
    }
    let slash = first(field, b'/');
    let end = if slash < field.len() {
        slash
    } else {
        first(field, b' ')
    };
    let name = &field[..end];
    proof! { field@.index_of_first_ensures(b'/'); assert(name@ == inline(field@)); }
    if end == 0 || name.contains(&0) {
        return Member::Invalid;
    }
    #[cfg(verus_keep_ghost)]
    let name = Name::new(name);
    Member::External(name)
}
