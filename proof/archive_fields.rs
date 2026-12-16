//! Bounded checks of field semantics through object’s public archive reader.

use super::{Snapshot, header, index};
use crate::{bytes, decimal};
use object::archive::{TERMINATOR, THIN_MAGIC};
use object::read::archive::{ArchiveFile, ArchiveMember, ArchiveOffset};

const HEADER: usize = header::LENGTH;
const FIRST: u64 = THIN_MAGIC.len() as u64;
const SECOND: u64 = FIRST + HEADER as u64;
const TABLE_LEN: usize = 25;
const AFTER_TABLE: u64 = SECOND + TABLE_LEN.next_multiple_of(2) as u64;

fn entry(offset: u64, name: &[u8], size: &[u8]) -> index::Indexed {
    let mut raw = [b' '; HEADER];
    raw[..name.len()].copy_from_slice(name);
    raw[48..48 + size.len()].copy_from_slice(size);
    raw[58..].copy_from_slice(&TERMINATOR);
    index::Indexed {
        offset,
        raw,
        visit: true,
    }
}

fn member<'a>(
    headers: &'a [index::Indexed; 2],
    table: &'a index::Table,
) -> Option<ArchiveMember<'a>> {
    let at = headers[1].offset;
    ArchiveFile::parse(Snapshot {
        size: at + HEADER as u64,
        headers,
        table,
    })
    .unwrap()
    .member(ArchiveOffset(at))
    .ok()
}

fn empty_table() -> index::Table {
    index::Table {
        start: 0,
        bytes: Vec::new(),
    }
}

fn names(data: [u8; TABLE_LEN]) -> index::Table {
    index::Table {
        start: SECOND,
        bytes: Vec::from(data),
    }
}

#[kani::proof]
#[kani::stub(super::kani_object::pinned_byte, super::kani_object::find_byte)]
#[kani::stub(super::kani_object::pinned_either, super::kani_object::find_either)]
#[kani::unwind(17)]
fn pinned_inline_name_borrows_the_first_delimited_prefix() {
    let field: [u8; 16] = kani::any();
    kani::assume(field[0] != b'/' && !(&field[..3] == b"#1/" && field[3].is_ascii_digit()));
    let entries = [entry(FIRST, b"first/", b"0"), entry(SECOND, &field, b"0")];
    let table = empty_table();
    let name = member(&entries, &table).unwrap().name();
    let slash = bytes::first(&field, b'/');
    let n = if slash < field.len() {
        slash
    } else {
        bytes::first(&field, b' ')
    };
    assert_eq!(name.len(), n);
    assert_eq!(name.as_ptr(), entries[1].raw.as_ptr());

    kani::cover!(n == 0, "empty inline name");
    kani::cover!(n == 16, "full sixteen-byte inline name");
    kani::cover!(
        n > 1 && field[0] == b' ',
        "slash preserves an embedded space"
    );
    kani::cover!(n > 0 && field[0] == 0, "inline candidate contains NUL");
}

#[kani::proof]
#[kani::stub(super::kani_object::pinned_byte, super::kani_object::find_byte)]
#[kani::stub(super::kani_object::pinned_either, super::kani_object::find_either)]
#[kani::unwind(17)]
fn pinned_member_size_decimal() {
    let field: [u8; 10] = kani::any();
    let entries = [
        entry(FIRST, b"first/", b"0"),
        entry(SECOND, b"next/", &field),
    ];
    let actual = member(&entries, &empty_table()).map(|member| member.size());
    let expected = decimal::parse(&field[..bytes::first(&field, b' ')]);
    assert_eq!(actual, expected);

    kani::cover!(
        actual == Some(9_999_999_999),
        "ten-digit maximum member size"
    );
    kani::cover!(actual.is_none(), "invalid decimal field");
}

#[kani::proof]
#[kani::stub(super::kani_object::pinned_byte, super::kani_object::find_byte)]
#[kani::stub(super::kani_object::pinned_either, super::kani_object::find_either)]
#[kani::unwind(17)]
fn pinned_name_offset_decimal() {
    let mut encoded = *b"/000000000000000";
    // Exercise both a full-width in-range spelling and an out-of-range
    // fifteen-digit offset. The reader exposes only rejection of the latter.
    encoded[1] = b'0' + kani::any::<u8>() % 10;
    encoded[15] = b'0' + kani::any::<u8>() % 10;
    let mut table = [b'x'; TABLE_LEN];
    table[TABLE_LEN - 1] = 0;
    let entries = [
        entry(FIRST, b"//", b"25"),
        entry(AFTER_TABLE, &encoded, b"0"),
    ];
    let table = names(table);
    let got = member(&entries, &table).map(|member| member.name());
    let within = encoded[1] == b'0';
    let at = usize::from(encoded[15] - b'0');
    assert_eq!(got.map(<[u8]>::len), within.then_some(TABLE_LEN - 1 - at));
    if let Some(name) = got {
        assert_eq!(name.as_ptr(), table.bytes[at..].as_ptr());
    }
    kani::cover!(within, "fifteen-digit in-range spelling");
    kani::cover!(!within, "fifteen-digit out-of-range offset");
}

#[kani::proof]
#[kani::stub(super::kani_object::pinned_byte, super::kani_object::find_byte)]
#[kani::stub(super::kani_object::pinned_either, super::kani_object::find_either)]
#[kani::unwind(26)]
fn pinned_sysv_name_obeys_first_terminator() {
    let entries = [entry(FIRST, b"//", b"25"), entry(AFTER_TABLE, b"/1", b"0")];
    let table = names(kani::any());
    let data = &table.bytes[1..];
    let end = data.iter().position(|&byte| matches!(byte, 0 | b'\n'));
    let len = end.and_then(|i| match data[i] {
        0 => Some(i),
        _ if i > 0 && data[i - 1] == b'/' => Some(i - 1),
        _ => None,
    });
    let found = member(&entries, &table).map(|member| member.name());
    assert_eq!(found.map(<[u8]>::len), len);
    if let Some(name) = found {
        assert_eq!(name.as_ptr(), data.as_ptr());
    }
    kani::cover!(end.is_none(), "no name terminator");
    kani::cover!(
        end == Some(23) && len == Some(22),
        "last-byte GNU terminator"
    );
    kani::cover!(
        end == Some(23) && len == Some(23),
        "last-byte COFF terminator"
    );
    kani::cover!(
        end == Some(7) && len.is_none() && data[23] == 0,
        "earlier invalid newline beats later NUL"
    );
}
