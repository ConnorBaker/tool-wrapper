//! Byte offsets in the 60-byte System V archive member header.

use crate::bytes::equal;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const LENGTH: usize = 60;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const DATE: usize = 16;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const MODE: usize = 40;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const MAGIC: [u8; 8] = *b"!<arch>\n";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const THIN_MAGIC: [u8; 8] = *b"!<thin>\n";

verus! {
    pub(crate) open spec fn format(bytes:Seq<u8>) -> Option<bool> {
        if bytes == MAGIC@ { Some(false) }
        else if bytes == THIN_MAGIC@ { Some(true) }
        else { None }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == format(bytes@),))]
pub(crate) fn format_of(bytes: &[u8; 8]) -> Option<bool> {
    if equal(bytes, &MAGIC) {
        Some(false)
    } else if equal(bytes, &THIN_MAGIC) {
        Some(true)
    } else {
        None
    }
}

pub(crate) type Raw = [u8; LENGTH];

/// A physical member header, including special members such as the symbol table.
pub struct MemberHeader<'a> {
    pub(super) fields: &'a Raw,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@ == header@.take(16),))]
pub(crate) fn name(header: &Raw) -> &[u8] {
    &header[..DATE]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@ == header@.subrange(16, 28),))]
pub(super) const fn date(header: &Raw) -> &[u8] {
    header.split_at(DATE).1.split_at(12).0
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@ == header@.subrange(16, 40),))]
pub(crate) fn metadata(header: &Raw) -> &[u8] {
    &header[DATE..MODE]
}

verus! {
    pub(super) open spec fn space(b: u8) -> bool {
        b == 32 || b == 9 || b == 10 || b == 12 || b == 13
    }
    pub(super) open spec fn trimmed(bytes: Seq<u8>, end: int) -> bool {
        &&& 0 <= end <= bytes.len()
        &&& end > 0 ==> !space(bytes[end - 1])
        &&& forall|i: int| end <= i < bytes.len() ==> space(#[trigger] bytes[i])
    }

    pub(super) open spec fn trim_end(bytes: Seq<u8>) -> int {
        choose|n:int| trimmed(bytes,n)
    }

    proof fn trim_unique(bytes: Seq<u8>, a:int, b:int)
        requires trimmed(bytes,a), trimmed(bytes,b),
        ensures a == b,
    {
        if a < b { assert(space(bytes[b-1])); }
        if b < a { assert(space(bytes[a-1])); }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures trimmed(bytes@, r.len() as int), r.len() == trim_end(bytes@), r@ == bytes@.take(r.len() as int),
))]
pub(crate) fn unpad(bytes: &[u8]) -> &[u8] {
    let mut end = bytes.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant end <= bytes.len(), forall|i: int| end <= i < bytes.len() ==> space(#[trigger] bytes@[i]),
        decreases end,
    ))]
    while end > 0 && matches!(bytes[end - 1], b' ' | b'\t' | b'\n' | 12 | b'\r') {
        end -= 1;
    }
    proof! { assert(trimmed(bytes@,end as int)); trim_unique(bytes@,end as int,trim_end(bytes@)); }
    &bytes[..end]
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const SYMBOL32: &[u8; 1] = b"/";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const NAMES: &[u8; 2] = b"//";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const SYMBOL64: &[u8; 7] = b"/SYM64/";

verus! {
    pub(super) open spec fn name_field(raw: Seq<u8>) -> Seq<u8> {
        raw.take(16).take(trim_end(raw.take(16)))
    }

    pub(super) open spec fn decoded(raw: Seq<u8>) -> Option<(u64,bool)> {
        let padded = raw.subrange(48,58);
        let digits = padded.take(trim_end(padded));
        let size = crate::decimal::number(digits);
        let name = name_field(raw);
        if raw.len() != 60 || raw[58] != 96 || raw[59] != 10 || digits.len() == 0
            || !crate::decimal::digits(digits) || size > u64::MAX {
            None
        } else { Some((size as u64,name == SYMBOL32@ || name == SYMBOL64@ || name == NAMES@)) }
    }

    pub(super) open spec fn describes(raw: Seq<u8>, size: u64, table: bool) -> bool {
        decoded(raw) == Some((size,table))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == decoded(raw@),
))]
pub(super) fn decode(raw: &Raw) -> Option<(u64, bool)> {
    if raw[58] != b'`' || raw[59] != b'\n' {
        return None;
    }
    let digits = unpad(&raw[48..58]);
    let size = crate::decimal::parse(digits)?;
    let field = unpad(name(raw));
    let table = equal(field, SYMBOL32) || equal(field, NAMES) || equal(field, SYMBOL64);
    Some((size, table))
}
