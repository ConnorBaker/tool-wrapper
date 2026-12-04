//! Shared wire cases for Kani and native replay through the pinned object reader.

use super::thin::Members;
use super::{Snapshot, header, index};
#[cfg(test)]
use object::archive::THIN_MAGIC;
use object::read::archive::{ArchiveFile, ArchiveOffset};

const fn empty_header() -> header::Raw {
    let mut raw = [b' '; header::LENGTH];
    raw[48] = b'0';
    raw[58] = b'`';
    raw[59] = b'\n';
    raw
}

pub(super) fn inline(first: u8, second: u8) {
    let mut raw = empty_header();
    raw[0] = b'x';
    raw[1] = first;
    raw[2] = second;
    raw[3] = b'/';
    let entries = [index::Indexed {
        offset: 8,
        raw,
        visit: true,
    }];
    let table = index::Table {
        start: 0,
        bytes: Vec::new(),
    };
    let file = ArchiveFile::parse(Snapshot {
        size: 8 + header::LENGTH as u64,
        headers: &entries,
        table: &table,
    })
    .unwrap();
    let member = file.member(ArchiveOffset(8)).unwrap();
    assert!(member.is_thin());
    assert_eq!(member.name(), &[b'x', first, second]);
    assert_eq!(member.name().as_ptr(), entries[0].raw.as_ptr());

    #[cfg(test)]
    {
        let mut image = [0u8; 8 + header::LENGTH];
        image[..8].copy_from_slice(&THIN_MAGIC);
        image[8..].copy_from_slice(&raw);
        let file = ArchiveFile::parse(&image[..]).unwrap();
        let member = file.member(ArchiveOffset(8)).unwrap();
        assert!(member.is_thin());
        assert_eq!(member.name(), &[b'x', first, second]);
        assert_eq!(member.name().as_ptr(), image[8..].as_ptr());
    }
}

pub(super) fn table(x: u8, y: u8, at: usize) {
    // Two GNU names occupy four bytes each. The first header declares their
    // eight-byte table. The member's single digit can point at either name,
    // its suffix, its terminator, the end of the table or one byte beyond it.
    const TABLE_START: u64 = 8 + header::LENGTH as u64;
    const MEMBER: u64 = TABLE_START + 8;
    let mut names = empty_header();
    names[..2].copy_from_slice(b"//");
    names[48] = b'8';
    let mut external = empty_header();
    external[0] = b'/';
    external[1] = b'0' + at as u8;
    let table = index::Table {
        start: TABLE_START,
        bytes: vec![b'A', x, b'/', b'\n', b'A', y, b'/', b'\n'],
    };
    let entries = [
        index::Indexed {
            offset: 8,
            raw: names,
            visit: false,
        },
        index::Indexed {
            offset: MEMBER,
            raw: external,
            visit: true,
        },
    ];
    let snapshot = Snapshot {
        size: MEMBER + header::LENGTH as u64,
        headers: &entries,
        table: &table,
    };
    let file = ArchiveFile::parse(snapshot).unwrap();
    let candidate = file.candidate(MEMBER);
    let expected = match at {
        0..=2 => Some(&table.bytes[at..2]),
        4..=6 => Some(&table.bytes[at..6]),
        _ => None,
    };
    assert_eq!(candidate, expected);
    if let Some(name) = candidate {
        assert_eq!(name.as_ptr(), table.bytes[at..].as_ptr());
    }

    // The production validator requires a nonempty whole GNU entry. The
    // pointer check distinguishes the two physical entries even when x == y.
    let path = candidate.and_then(|name| index::path(&entries[1], &table, name));
    assert_eq!(path.is_some(), matches!(at, 0 | 4));
    if let Some(name) = path {
        assert_eq!(name, &table.bytes[at..at + 2]);
        assert_eq!(name.as_ptr(), table.bytes[at..].as_ptr());
    }
}

#[test]
fn pinned_parser_with_native_byte_search() {
    for first in b'a'..=b'p' {
        inline(first, b' ');
        for second in 128..=u8::MAX {
            inline(first, second);
        }
    }
    for x in b'a'..=b'z' {
        for y in b'a'..=b'z' {
            for at in 0..=9 {
                table(x, y, at);
            }
        }
    }
}

#[test]
fn wire_layout_and_object_admission_both_constrain_public_visits() {
    // None means object rejects the file. Some(false) means it admits the
    // archive but excludes the first header from member lookup.
    for (name, size, layout_ok, member_at_eight) in [
        (&b"x/"[..], &b"0"[..], true, Some(true)),
        (b"x/", b"0\t", true, None),
        (b"x/", b"0 X", false, Some(true)),
        (b"__.SYMDEF", b"0", true, Some(false)),
    ] {
        let mut raw = empty_header();
        raw[..name.len()].copy_from_slice(name);
        raw[48..48 + size.len()].copy_from_slice(size);
        assert_eq!(header::decode(&raw).is_some(), layout_ok);
        let mut image = THIN_MAGIC.to_vec();
        image.extend(raw);
        let admitted = ArchiveFile::parse(&image[..]).ok().map(|archive| {
            archive
                .member(object::read::archive::ArchiveOffset(8))
                .is_ok()
        });
        assert_eq!(admitted, member_at_eight);
        let mut archive = super::Archive::open(image.len() as u64, |at, into: &mut [u8]| {
            let at = usize::try_from(at).unwrap();
            into.copy_from_slice(&image[at..at + into.len()]);
            Ok(())
        })
        .unwrap()
        .unwrap();
        let mut paths = Vec::new();
        let visited = archive.visit_thin_paths(|name| paths.push(name.to_vec()));
        let accepted = layout_ok && member_at_eight == Some(true);
        assert_eq!(visited.is_ok(), accepted);
        assert_eq!(paths.len(), usize::from(accepted));
    }
}
