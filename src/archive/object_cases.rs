//! Shared wire cases for Kani and native replay through the pinned object reader.

#[cfg(test)]
use super::header;
use super::index::{self, Member};
#[cfg(test)]
use object::archive::THIN_MAGIC;
#[cfg(test)]
use object::read::archive::{ArchiveFile, ArchiveOffset};

#[cfg(test)]
const fn empty_header() -> header::Raw {
    let mut raw = [b' '; header::LENGTH];
    raw[48] = b'0';
    raw[58] = b'`';
    raw[59] = b'\n';
    raw
}

pub(super) fn inline(first: u8, second: u8) {
    // Distinct raw fields can spell the same inline filename.
    let mut raw = [b' '; 16];
    raw[..4].copy_from_slice(&[b'x', first, second, b'/']);
    let mut other = raw;
    other[4] = b'z';
    let Member::External(path) = index::classify(&raw, &None) else {
        unreachable!()
    };
    assert_eq!(path, &[b'x', first, second]);
    assert_eq!(path.as_ptr(), raw.as_ptr());
    assert_ne!(path.as_ptr(), other.as_ptr());

    #[cfg(test)]
    {
        let mut header = empty_header();
        header[..16].copy_from_slice(&raw);
        let mut image = THIN_MAGIC.to_vec();
        image.extend(header);
        let file = ArchiveFile::parse(&image[..]).unwrap();
        let member = file.member(ArchiveOffset(8)).unwrap();
        assert!(member.is_thin());
        assert_eq!(member.name(), path);
        assert_eq!(member.name().as_ptr(), image[8..].as_ptr());
    }
}

pub(super) fn table(x: u8, y: u8, at: usize) {
    let mut raw = [b' '; 16];
    raw[..2].copy_from_slice(&[b'/', b'0' + at as u8]);
    let names = Some(vec![b'A', x, b'/', b'\n', b'A', y, b'/', b'\n']);
    let table = names.as_ref().unwrap();
    let path = match index::classify(&raw, &names) {
        Member::External(path) => Some(path),
        Member::Invalid => None,
        _ => unreachable!(),
    };
    assert_eq!(path.is_some(), matches!(at, 0 | 4));
    if let Some(name) = path {
        assert_eq!(name, &table[at..at + 2]);
        assert_eq!(name.as_ptr(), table[at..].as_ptr());
    }
    #[cfg(test)]
    {
        // Compare complete entries against the pinned reader on a full image.
        // A suffix the reader can decode is not a whole GNU entry.
        let mut names = empty_header();
        names[..2].copy_from_slice(b"//");
        names[48] = b'8';
        let mut external = empty_header();
        external[..16].copy_from_slice(&raw);
        let mut image = THIN_MAGIC.to_vec();
        image.extend(names);
        image.extend(table);
        let offset = image.len() as u64;
        image.extend(external);
        let file = ArchiveFile::parse(&image[..]).unwrap();
        let candidate = file.member(ArchiveOffset(offset)).ok().map(|m| m.name());
        assert_eq!(candidate.filter(|_| matches!(at, 0 | 4)), path);
    }
}

#[test]
fn compare_gnu_names_with_the_pinned_reader() {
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
fn thin_magic_selects_gnu_rules_for_every_header() {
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
        let visited = archive.visit_thin_members(|_, name| {
            paths.push(name.to_vec());
            Ok(std::ops::ControlFlow::Continue(()))
        });
        assert_eq!(visited.is_ok(), layout_ok);
        if layout_ok {
            assert_eq!(paths, [name.strip_suffix(b"/").unwrap_or(name)]);
        } else {
            assert!(paths.is_empty());
        }
    }
}
