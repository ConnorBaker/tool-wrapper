//! Check the pinned object reader on inline names, numeric fields and GNU/COFF name tables.

use memchr::{memchr as dispatched_search, memchr2 as dispatched_either};
use object::read::ReadRef;

fn portable_search(needle: u8, bytes: &[u8]) -> Option<usize> {
    memchr::arch::all::memchr::One::new(needle).find(bytes)
}

#[kani::proof]
#[kani::stub(self::dispatched_search, portable_search)]
#[kani::unwind(17)]
fn pinned_inline_name_borrows_the_first_delimited_prefix() {
    let raw: [u8; 60] = kani::any();
    let header = raw
        .as_slice()
        .read_at::<object::archive::Header>(0)
        .unwrap();
    let field = &header.name;
    // ArchiveMember::parse has read a valid common header and selected its
    // ordinary inline branch. The assertion covers even fields excluded there.
    let name = include!(concat!(env!("OBJECT_ARCHIVE_FIELDS"), "/inline.rs"));
    let n = name.len();
    assert_eq!(name.as_ptr(), raw.as_ptr());
    assert!(n <= field.len());

    // A symbolic witness checks every field position without duplicating the search.
    let i = usize::from(kani::any::<u8>() & 15);
    if field[i] == b'/' {
        assert!(n <= i && field[n] == b'/');
    }
    if n < field.len() {
        assert!(matches!(field[n], b'/' | b' '));
    }
    if (n == field.len() || field[n] == b' ') && i < n {
        assert_ne!(field[i], b' ');
    }
    kani::cover!(n == 0, "empty inline name");
    kani::cover!(n == 16, "full sixteen-byte inline name");
    kani::cover!(
        n > 1 && field[0] == b' ',
        "slash preserves an embedded space"
    );
    kani::cover!(n > 0 && field[0] == 0, "inline candidate contains NUL");
}

// Exactly the helper called on header.size and on the field after the GNU slash.
include!(concat!(env!("OBJECT_ARCHIVE_FIELDS"), "/decimal.rs"));

#[kani::proof]
#[kani::unwind(16)]
fn pinned_size_and_name_offset_decimal() {
    let bytes: [u8; 15] = kani::any();
    let len = usize::from(kani::any::<u8>() & 15);
    let field = &bytes[..len];
    let actual = parse_u64_digits(field, 10);

    // A space ends the decimal number, so the suffix may contain any bytes.
    let mut expected = (field.first() != Some(&b' ')).then_some(0u64);
    for &byte in field {
        if byte == b' ' {
            break;
        }
        if !byte.is_ascii_digit() {
            expected = None;
            break;
        }
        expected = expected.map(|value| value * 10 + u64::from(byte - b'0'));
    }
    assert_eq!(actual, expected);
    kani::cover!(
        actual.is_some_and(|value| value > 99_999_999_999_999),
        "fifteen-digit offset"
    );
    kani::cover!(actual.is_none(), "invalid decimal field");
}

include!(concat!(env!("OBJECT_ARCHIVE_FIELDS"), "/extended_name.rs"));

fn portable_either(a: u8, b: u8, bytes: &[u8]) -> Option<usize> {
    memchr::arch::all::memchr::Two::new(a, b).find(bytes)
}

#[kani::proof]
#[kani::stub(self::dispatched_either, portable_either)]
#[kani::unwind(26)]
fn pinned_sysv_name_obeys_first_terminator() {
    #[repr(align(8))]
    struct Table([u8; 25]);

    // Offset 1 gives the portable search an unaligned first word, two aligned
    // word probes after a miss, and a final byte outside those aligned words.
    let table = Table(kani::any());
    let data = &table.0[1..];
    let mut end = None;
    for i in (0..data.len()).rev() {
        if matches!(data[i], 0 | b'\n') {
            end = Some(i);
        }
    }
    let len = end.and_then(|i| match data[i] {
        0 => Some(i),
        _ if i > 0 && data[i - 1] == b'/' => Some(i - 1),
        _ => None,
    });
    let found = parse_sysv_extended_name(b"1", &table.0);
    assert_eq!(found.as_ref().ok().map(|s| s.len()), len);
    if let Ok(name) = found {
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

fn main() {}
