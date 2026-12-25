//! Exercise the installed thin archive decoder on symbolic wire bytes.

use super::{
    header,
    index::{self, Member},
};

#[kani::proof]
#[kani::unwind(18)]
fn inline_name_borrows_the_first_delimited_prefix() {
    let raw: [u8; 16] = kani::any();
    kani::assume(raw[0] != b'/' && &raw[..3] != b"#1/");
    let path = match index::classify(&raw, &None) {
        Member::External(name) => Some(name),
        Member::Invalid => None,
        _ => unreachable!(),
    };
    let n = raw
        .iter()
        .position(|&b| b == b'/')
        .or_else(|| raw.iter().position(|&b| b == b' '))
        .unwrap_or(16);
    let valid = n != 0 && !raw[..n].contains(&0);
    assert_eq!(path.is_some(), valid);
    if let Some(name) = path {
        assert_eq!(name.len(), n);
        assert_eq!(name.as_ptr(), raw.as_ptr());
    }
    kani::cover!(n == 0, "empty inline name");
    kani::cover!(n == 16 && valid, "full sixteen-byte inline name");
    kani::cover!(
        n > 1 && raw[0] == b' ' && valid,
        "slash preserves an embedded space"
    );
    kani::cover!(n > 0 && raw[0] == 0, "inline candidate contains NUL");
}

#[kani::proof]
#[kani::unwind(18)]
fn member_size_decimal() {
    let field: [u8; 10] = kani::any();
    let mut raw = [b' '; header::LENGTH];
    raw[48..58].copy_from_slice(&field);
    raw[58] = 96;
    raw[59] = 10;
    let actual = header::decode(&raw).map(|r| r.0);
    // Ten digits fit in a u64. Only trailing padding is admitted.
    let n = field.iter().take_while(|b| b.is_ascii_digit()).count();
    let valid = n != 0 && field[n..].iter().all(|b| b.is_ascii_whitespace());
    assert_eq!(actual.is_some(), valid);
    if let Some(size) = actual {
        assert_eq!(
            size,
            field[..n]
                .iter()
                .fold(0u64, |v, &b| 10 * v + u64::from(b - b'0'))
        );
    }
    kani::cover!(
        actual == Some(9_999_999_999),
        "ten-digit maximum member size"
    );
    kani::cover!(actual.is_none(), "invalid decimal field");
    kani::cover!(
        actual == Some(1) && field[1] == 9,
        "tab padding after a digit"
    );
}

#[kani::proof]
#[kani::unwind(18)]
fn name_offset_decimal() {
    let mut raw = *b"/000000000000000";
    raw[1] = b'0' + kani::any::<u8>() % 10;
    raw[15] = b'0' + kani::any::<u8>() % 10;
    let names = Some(b"ab/\ncd/\nef/\n".to_vec());
    let table = names.as_ref().unwrap();
    let path = match index::classify(&raw, &names) {
        Member::External(name) => Some(name),
        Member::Invalid => None,
        _ => unreachable!(),
    };
    let at = usize::from(raw[15] - b'0');
    let within = raw[1] == b'0';
    assert_eq!(path.is_some(), within && matches!(at, 0 | 4 | 8));
    if let Some(name) = path {
        assert_eq!(name.len(), 2);
        assert_eq!(name.as_ptr(), table[at..].as_ptr());
    }
    kani::cover!(path.is_some(), "fifteen-digit in-range spelling");
    kani::cover!(!within, "fifteen-digit out-of-range offset");
}

#[kani::proof]
#[kani::unwind(27)]
fn gnu_name_obeys_first_terminator() {
    let data: [u8; 24] = kani::any();
    let end = data.iter().position(|&b| matches!(b, 0 | b'\n'));
    let len = end.and_then(|i| match data[i] {
        b'\n' if i >= 2 && data[i - 1] == b'/' => Some(i - 1),
        _ => None,
    });
    let table = Vec::from(data);
    let found = index::table_path(&table, 0);
    assert_eq!(found.map(<[u8]>::len), len);
    if let Some(name) = found {
        assert_eq!(name.as_ptr(), table.as_ptr());
    }
    kani::cover!(end.is_none(), "no name terminator");
    kani::cover!(
        end == Some(23) && len == Some(22),
        "last-byte GNU terminator"
    );
    kani::cover!(
        end == Some(23) && data[23] == 0,
        "a COFF terminator is not a GNU name"
    );
    kani::cover!(
        end == Some(7) && len.is_none() && data[23] == 0,
        "earlier invalid newline beats later NUL"
    );
}

#[kani::proof]
#[kani::unwind(9)]
fn opening_uses_only_the_available_magic() {
    let size: u64 = kani::any();
    let supplied: [u8; 8] = kani::any();
    let fail: bool = kani::any();
    let calls = std::cell::Cell::new(0);
    let result = super::Archive::open(size, |at, buf: &mut [u8]| {
        assert_eq!(at, 0);
        assert_eq!(buf, &[0; 8]);
        calls.set(calls.get() + 1);
        buf.copy_from_slice(&supplied);
        if fail {
            Err(std::io::Error::from_raw_os_error(5))
        } else {
            Ok(())
        }
    })
    .map(|archive| archive.map(|a| (a.size, a.thin)))
    .map_err(|e| e.raw_os_error());
    assert_eq!(calls.get(), i32::from(size >= 8));
    assert_eq!(
        result,
        match () {
            () if size < 8 => Ok(None),
            () if fail => Err(Some(5)),
            () if supplied == *b"!<arch>\n" => Ok(Some((size, false))),
            () if supplied == *b"!<thin>\n" => Ok(Some((size, true))),
            () => Ok(None),
        }
    );
    kani::cover!(matches!(result, Ok(Some((_, true)))), "physical thin magic");
    kani::cover!(
        matches!(result, Ok(Some((_, false)))),
        "physical regular magic"
    );
    kani::cover!(
        size >= 8 && result == Ok(None),
        "non-archive after a successful read"
    );
    kani::cover!(size < 8 && fail, "short input suppresses an error");
    kani::cover!(result.is_err(), "reader failure survives a filled buffer");
}
