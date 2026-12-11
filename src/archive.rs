//! Positioned reads of regular and thin `ar` archives.

pub(crate) mod header;
mod index;
#[cfg(kani)]
#[path = "../proof/kani_object.rs"]
mod kani_object;
pub(crate) mod layout;
#[cfg(any(test, kani))]
mod object_cases;
mod thin;

use object::archive::{Header, MAGIC, THIN_MAGIC};
use object::read::ReadRef;
use object::read::archive::{ArchiveFile, ArchiveOffset};
use std::collections::HashSet;
use std::io;
use std::mem::offset_of;
use std::ops::ControlFlow;

/// A read-only view of an archive. The reader fills the requested range.
pub struct Archive<R> {
    size: u64,
    thin: bool,
    read: R,
}

pub use header::MemberHeader;

impl MemberHeader<'_> {
    /// The decimal date field with its ASCII padding removed.
    #[must_use]
    pub const fn date(&self) -> &[u8] {
        header::date(self.fields).trim_ascii()
    }
}

const MAGIC_SIZE: u64 = 8;
const _: () = {
    assert!(MAGIC.len() as u64 == MAGIC_SIZE && THIN_MAGIC.len() as u64 == MAGIC_SIZE);
    assert!(header::LENGTH == size_of::<Header>() && align_of::<Header>() == 1);
    assert!(header::DATE == offset_of!(Header, date));
    assert!(header::MODE == offset_of!(Header, mode));
    assert!(offset_of!(Header, name) == 0 && offset_of!(Header, uid) == 28);
    assert!(offset_of!(Header, size) == 48 && offset_of!(Header, terminator) == 58);
};

fn malformed() -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, "malformed ar archive")
}

impl<R: FnMut(u64, &mut [u8]) -> io::Result<()>> Archive<R> {
    /// Recognize the archive magic. A non-archive returns `Ok(None)`.
    ///
    /// # Errors
    /// Returns the reader's error if the magic bytes cannot be read.
    pub fn open(size: u64, mut read: R) -> io::Result<Option<Self>> {
        if size < MAGIC_SIZE {
            return Ok(None);
        }
        let mut magic = [0; MAGIC_SIZE as usize];
        read(0, &mut magic)?;
        let thin = if crate::bytes::equal(&magic, &MAGIC) {
            false
        } else if crate::bytes::equal(&magic, &THIN_MAGIC) {
            true
        } else {
            return Ok(None);
        };
        Ok(Some(Self { size, thin, read }))
    }

    /// Walk physical headers, validating bounds through the last visited member.
    /// Returning `Break` leaves later headers unread.
    ///
    /// # Errors
    ///
    /// Returns an error from reading, physical layout validation, or the visitor.
    /// Earlier calls to the visitor may already have taken effect.
    pub fn visit_headers(
        &mut self,
        mut visit: impl FnMut(&MemberHeader<'_>) -> io::Result<ControlFlow<()>>,
    ) -> io::Result<ControlFlow<()>> {
        layout::visit_headers(
            &mut self.read,
            &mut visit,
            MAGIC_SIZE,
            self.size,
            self.thin,
            malformed,
        )
    }

    /// Visit the external paths a GNU thin archive depends on. Relative names
    /// are interpreted by the caller. Repeated name fields are coalesced.
    /// Different fields can still resolve to the same path. A nested GNU
    /// reference encodes two unsigned decimal offsets separated by a colon.
    /// The first selects the containing archive's name in the GNU name table.
    /// The second addresses a member inside that archive. Its decimal syntax
    /// is checked here. The caller would need to open the archive to validate
    /// the member's location.
    ///
    /// # Errors
    ///
    /// Returns an error on read, layout, or name decoding failure. Physical
    /// layout validation precedes callbacks. A later invalid name can follow
    /// earlier calls to the visitor.
    pub fn visit_thin_paths(&mut self, mut visit: impl FnMut(&[u8])) -> io::Result<()> {
        thin::visit(self, MAGIC_SIZE, self.size, self.thin, &mut visit)
    }
}

impl<R: FnMut(u64, &mut [u8]) -> io::Result<()>> index::TableIo for Archive<R> {
    type Error = io::Error;

    fn read(&mut self, start: u64, size: u64) -> io::Result<Vec<u8>> {
        if !matches!(start.checked_add(size), Some(end) if end <= self.size) {
            return Err(malformed());
        }
        let len = usize::try_from(size).map_err(|_| malformed())?;
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(len).map_err(io::Error::other)?;
        bytes.resize(len, 0);
        if len > 0 {
            (self.read)(start, &mut bytes)?;
        }
        Ok(bytes)
    }
}

impl<R: FnMut(u64, &mut [u8]) -> io::Result<()>> thin::Source for Archive<R> {
    type Object<'a> = ArchiveFile<'a, Snapshot<'a>>;

    fn parse<'a>(
        &self,
        size: u64,
        headers: &'a [index::Indexed],
        table: &'a index::Table,
    ) -> Option<Self::Object<'a>> {
        ArchiveFile::parse(Snapshot {
            size,
            headers,
            table,
        })
        .ok()
    }

    fn new_seen(&self) -> HashSet<[u8; 16]> {
        HashSet::new()
    }

    fn remember(&self, seen: &mut HashSet<[u8; 16]>, key: [u8; 16]) -> io::Result<bool> {
        seen.try_reserve(1).map_err(io::Error::other)?;
        Ok(seen.insert(key))
    }

    fn read_header(&mut self, offset: u64) -> io::Result<header::Raw> {
        layout::read_header(&mut self.read, offset)
    }

    fn reserve(&self, headers: &mut Vec<index::Indexed>) -> io::Result<()> {
        headers.try_reserve(1).map_err(io::Error::other)
    }

    fn malformed(&self) -> io::Error {
        malformed()
    }
}

impl<'a> thin::Members for ArchiveFile<'a, Snapshot<'a>> {
    fn candidate(&self, offset: u64) -> Option<&[u8]> {
        thin::external_name!(self, offset)
    }
}

#[derive(Clone, Copy)]
struct Snapshot<'a> {
    size: u64,
    headers: &'a [index::Indexed],
    table: &'a index::Table,
}

impl<'a> ReadRef<'a> for Snapshot<'a> {
    fn len(self) -> Result<u64, ()> {
        Ok(self.size)
    }

    fn read_bytes_at(self, offset: u64, size: u64) -> Result<&'a [u8], ()> {
        index::read_snapshot(
            self.size,
            &THIN_MAGIC,
            self.headers,
            (self.table.start, &self.table.bytes),
            offset,
            size,
        )
        .ok_or(())
    }

    fn read_bytes_at_until(
        self,
        range: std::ops::Range<u64>,
        delimiter: u8,
    ) -> Result<&'a [u8], ()> {
        index::read_until_snapshot(
            self.size,
            &THIN_MAGIC,
            self.headers,
            (self.table.start, &self.table.bytes),
            range.start,
            range.end,
            delimiter,
        )
        .ok_or(())
    }
}

#[test]
fn thin_paths_distinguish_raw_fields_and_validate_layout_before_callbacks() {
    let mut image = THIN_MAGIC.to_vec();
    for raw in [
        b"abcdefghijklmno".as_slice(),
        b"abcdefghijklmno/",
        b"abcdefghijklmno",
        b"later/",
    ] {
        let mut bytes = [b' '; header::LENGTH];
        bytes[..raw.len()].copy_from_slice(raw);
        bytes[48] = b'0';
        bytes[58..].copy_from_slice(b"`\n");
        image.extend(bytes);
    }
    let complete = image.len();
    image.push(0);
    for (size, expected) in [
        (
            complete,
            &["abcdefghijklmno", "abcdefghijklmno", "later"][..],
        ),
        (image.len(), &[]),
    ] {
        let mut archive = Archive::open(size as u64, |at, into: &mut [u8]| {
            let at = usize::try_from(at).unwrap();
            into.copy_from_slice(&image[at..at + into.len()]);
            Ok(())
        })
        .unwrap()
        .unwrap();
        let mut paths = Vec::new();
        let result = archive.visit_thin_paths(|path| paths.push(path.to_vec()));
        assert_eq!(result.is_ok(), size == complete);
        assert_eq!(
            paths,
            expected.iter().map(|p| p.as_bytes()).collect::<Vec<_>>()
        );
    }
}

#[cfg(test)]
mod sparse_tests {
    use super::*;

    // Output of GNU ar crT thin.a first.a "other name.a". The first archive
    // contains one member and the second contains two three-byte members.
    const NESTED: &[u8] = b"!<thin>\n//                                              24        `\nfirst.a/\nother name.a/\n\n/0:8            0           0     0     644     3         `\n/9:8            0           0     0     644     3         `\n/9:72           0           0     0     644     3         `\n";

    fn inspect(data: &[u8], paths: &mut Vec<Vec<u8>>) -> io::Result<()> {
        let mut archive = Archive::open(data.len() as u64, |at, into: &mut [u8]| {
            let at = usize::try_from(at).unwrap();
            into.copy_from_slice(&data[at..at + into.len()]);
            Ok(())
        })?
        .unwrap();
        archive.visit_thin_paths(|path| paths.push(path.to_vec()))
    }

    #[test]
    fn reused_cursor_delivers_the_current_readers_partial_fill() {
        let mut round = 0_u8;
        let mut archive = Archive::open(68, |at, into: &mut [u8]| {
            assert!(into.iter().all(|byte| *byte == 0));
            match at {
                0 => into.copy_from_slice(&THIN_MAGIC),
                8 => {
                    round += 1;
                    // Deliberately leave padding and unrelated fields untouched.
                    into[0] = b'x';
                    into[16] = round;
                    into[48..58].copy_from_slice(b"0         ");
                    into[58..].copy_from_slice(b"`\n");
                }
                _ => panic!("unexpected header offset {at}"),
            }
            Ok(())
        })
        .unwrap()
        .unwrap();
        for expected in [1, 2] {
            let reply = archive.visit_headers(|header| {
                assert_eq!(header.fields[16], expected);
                assert_eq!(&header.fields[17..28], &[0; 11]);
                Ok(ControlFlow::Continue(()))
            });
            assert_eq!(reply.unwrap(), ControlFlow::Continue(()));
        }
        assert_eq!(round, 2);
    }

    #[test]
    fn header_visitor_keeps_the_exact_terminal_reply_and_read_prefix() {
        for (decision, reply) in [
            (Ok(ControlFlow::Break(())), Ok(ControlFlow::Break(()))),
            (Err(23), Err(23)),
            (Ok(ControlFlow::Continue(())), Err(5)),
        ] {
            let mut reads = Vec::new();
            let mut archive = Archive::open(NESTED.len() as u64, |at, into: &mut [u8]| {
                reads.push((at, into.len()));
                if at == 92 {
                    return Err(io::Error::from_raw_os_error(5));
                }
                let at = usize::try_from(at).unwrap();
                into.copy_from_slice(&NESTED[at..at + into.len()]);
                Ok(())
            })
            .unwrap()
            .unwrap();
            let mut visits = 0;
            let result = archive.visit_headers(|_| {
                visits += 1;
                decision.map_err(io::Error::from_raw_os_error)
            });
            assert_eq!(result.map_err(|e| e.raw_os_error().unwrap()), reply);
            assert_eq!(visits, 1);
            let expected = [(0, 8), (8, 60), (92, 60)];
            assert_eq!(reads, expected[..if reply == Err(5) { 3 } else { 2 }]);
        }
    }

    #[test]
    fn fourth_format_probe_is_retained_without_rereading_headers() {
        let mut image = THIN_MAGIC.to_vec();
        // Two linker members and a name table make object inspect the fourth
        // header, even though that symbol header produces no callback.
        for field in [b"/".as_slice(), b"/", b"//", b"/", b"a"] {
            let mut raw = [b' '; header::LENGTH];
            raw[..field.len()].copy_from_slice(field);
            raw[48] = b'0';
            raw[58..].copy_from_slice(b"`\n");
            image.extend_from_slice(&raw);
        }
        let mut reads = Vec::new();
        let mut archive = Archive::open(image.len() as u64, |at, into: &mut [u8]| {
            reads.push(at);
            let start = usize::try_from(at).unwrap();
            into.copy_from_slice(&image[start..start + into.len()]);
            Ok(())
        })
        .unwrap()
        .unwrap();
        let mut paths = Vec::new();
        archive
            .visit_thin_paths(|p| paths.push(p.to_vec()))
            .unwrap();
        assert_eq!(paths, [b"a"]);
        assert_eq!(reads, [0, 8, 68, 128, 188, 248]);
    }

    #[test]
    fn nested_members_report_the_containing_archive() {
        let mut paths = Vec::new();
        let mut data = NESTED.to_vec();
        data.extend_from_slice(&NESTED[NESTED.len() - header::LENGTH..]);
        inspect(&data, &mut paths).unwrap();
        assert_eq!(
            paths,
            [b"first.a".as_slice(), b"other name.a", b"other name.a"]
        );

        // A syntactically valid table index into a name's interior fails when
        // that member is reached. Invalid numeric syntax fails during the scan.
        let last = data.len() - header::LENGTH;
        data[last + 1] = b'1';
        paths.clear();
        assert_eq!(
            inspect(&data, &mut paths).unwrap_err().kind(),
            io::ErrorKind::InvalidData
        );
        assert_eq!(
            paths,
            [b"first.a".as_slice(), b"other name.a", b"other name.a"]
        );
        data[last + 3] = b'+';
        paths.clear();
        assert_eq!(
            inspect(&data, &mut paths).unwrap_err().kind(),
            io::ErrorKind::InvalidData
        );
        assert!(paths.is_empty());
    }

    #[test]
    fn nested_callbacks_borrow_the_physical_table_entries() {
        let table_start = THIN_MAGIC.len() + header::LENGTH;
        let address = std::cell::Cell::new(None);
        let mut archive = Archive::open(NESTED.len() as u64, |at, into: &mut [u8]| {
            let at = usize::try_from(at).unwrap();
            if at == table_start {
                address.set(Some(into.as_ptr().addr()));
            }
            into.copy_from_slice(&NESTED[at..at + into.len()]);
            Ok(())
        })
        .unwrap()
        .unwrap();
        let mut offsets = Vec::new();
        archive
            .visit_thin_paths(|path| {
                let index = path
                    .as_ptr()
                    .addr()
                    .checked_sub(address.get().unwrap())
                    .unwrap();
                let at = table_start + index;
                assert_eq!(path, &NESTED[at..at + path.len()]);
                offsets.push(at);
            })
            .unwrap();
        assert_eq!(offsets, [68, 77, 77]);
    }

    #[test]
    fn name_table_preserves_the_positioned_read_error() {
        let mut archive = Archive::open(NESTED.len() as u64, |at, into: &mut [u8]| {
            if at == 8 + header::LENGTH as u64 {
                return Err(io::Error::from_raw_os_error(5));
            }
            let at = usize::try_from(at).unwrap();
            into.copy_from_slice(&NESTED[at..at + into.len()]);
            Ok(())
        })
        .unwrap()
        .unwrap();
        let err = archive
            .visit_thin_paths(|_| panic!("unexpected callback"))
            .unwrap_err();
        assert_eq!(err.raw_os_error(), Some(5));
    }

    #[test]
    fn sparse_reads_serve_only_retained_single_regions() {
        let mut raw = [0u8; header::LENGTH];
        raw[5..9].copy_from_slice(b"abc/");
        let headers = [index::Indexed {
            offset: 28,
            raw,
            visit: true,
        }];
        let table = index::Table {
            start: 90,
            bytes: b"long/\n".to_vec(),
        };
        let snapshot = Snapshot {
            size: 96,
            headers: &headers,
            table: &table,
        };
        assert_eq!(snapshot.read_bytes_at(33, 3), Ok(b"abc".as_slice()));
        assert_eq!(
            snapshot.read_bytes_at_until(33..37, b'/'),
            Ok(b"abc".as_slice())
        );
        assert!(snapshot.read_bytes_at_until(33..36, b'/').is_err());
        assert!(snapshot.read_bytes_at(87, 2).is_err());
        assert!(snapshot.read_bytes_at(27, 2).is_err());
        assert_eq!(
            snapshot.read_bytes_at_until(90..96, b'/'),
            Ok(b"long".as_slice())
        );
        assert!(snapshot.read_bytes_at_until(90..97, b'/').is_err());
        assert!(snapshot.read_bytes_at(u64::MAX, 1).is_err());
    }
}
