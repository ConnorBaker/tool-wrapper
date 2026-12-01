//! Positioned reads of regular and thin `ar` archives.

use crate::artifact::read_cache;
use object::archive::{Header, MAGIC, TERMINATOR, THIN_MAGIC};
use object::pod::{bytes_of, from_bytes};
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

/// A physical member header, including special members such as the symbol table.
pub struct MemberHeader<'a> {
    offset: u64,
    fields: &'a Header,
    size: u64,
}

impl MemberHeader<'_> {
    pub(crate) const fn metadata_offset(&self) -> u64 {
        self.offset + offset_of!(Header, date) as u64
    }

    /// The decimal date field with its ASCII padding removed.
    #[must_use]
    pub const fn date(&self) -> &[u8] {
        self.fields.date.trim_ascii()
    }

    pub(crate) fn metadata(&self) -> &[u8] {
        &bytes_of(self.fields)[offset_of!(Header, date)..offset_of!(Header, mode)]
    }

    pub(crate) fn is_name_table(&self) -> bool {
        self.fields.name.trim_ascii_end() == b"//"
    }
}

const MAGIC_SIZE: u64 = MAGIC.len() as u64;
const HEADER_SIZE: u64 = size_of::<Header>() as u64;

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
        let mut magic = [0; MAGIC.len()];
        read(0, &mut magic)?;
        let thin = match magic {
            MAGIC => false,
            THIN_MAGIC => true,
            _ => return Ok(None),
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
        let mut offset = MAGIC_SIZE;
        let mut bytes = [0; size_of::<Header>()];
        while offset < self.size {
            if self.size - offset < HEADER_SIZE {
                return Err(malformed());
            }
            (self.read)(offset, &mut bytes)?;
            let (fields, _) = from_bytes::<Header>(&bytes).map_err(|()| malformed())?;
            let digits = fields.size.trim_ascii_end();
            if fields.terminator != TERMINATOR || !digits.first().is_some_and(u8::is_ascii_digit) {
                return Err(malformed());
            }
            let size: u64 = std::str::from_utf8(digits)
                .ok()
                .and_then(|s| s.parse().ok())
                .ok_or_else(malformed)?;
            let table = matches!(fields.name.trim_ascii_end(), b"/" | b"//" | b"/SYM64/");
            let stored = if self.thin && !table {
                0
            } else {
                size.next_multiple_of(2)
            };
            let payload = offset + HEADER_SIZE;
            if stored > self.size - payload {
                return Err(malformed());
            }
            let header = MemberHeader {
                offset,
                fields,
                size,
            };
            if visit(&header)?.is_break() {
                return Ok(ControlFlow::Break(()));
            }
            offset = payload + stored;
        }
        Ok(ControlFlow::Continue(()))
    }

    /// Visit the external paths a GNU thin archive depends on. Relative names
    /// are interpreted by the caller. Repeated name fields are coalesced.
    /// Different fields can still resolve to the same path.
    ///
    /// # Errors
    ///
    /// Returns an error on read, layout, or name decoding failure. Physical
    /// layout validation precedes callbacks. A later invalid name can follow
    /// earlier calls to the visitor.
    pub fn visit_thin_paths(&mut self, mut visit: impl FnMut(&[u8])) -> io::Result<()> {
        if !self.thin {
            return Ok(());
        }
        // Validate every physical header, keeping only the first occurrence of
        // each name field. object can then borrow just those headers and the
        // GNU name table; repeated offsets never scan the same long name again.
        let mut seen = HashSet::new();
        let mut members = Vec::new();
        let mut table = None;
        let _ = self.visit_headers(|header| {
            let raw = header.fields.name.trim_ascii_end();
            match raw {
                b"/" | b"/SYM64/" => {}
                b"//" => {
                    if table.is_some() {
                        return Err(malformed());
                    }
                    table = Some((header.offset + HEADER_SIZE, header.size));
                }
                _ if raw.starts_with(b"#1/") => return Err(malformed()),
                [b'/', rest @ ..] if table.is_none() || !rest.iter().all(u8::is_ascii_digit) => {
                    return Err(malformed());
                }
                _ => {
                    seen.try_reserve(1).map_err(io::Error::other)?;
                    if seen.insert(header.fields.name) {
                        members.try_reserve(1).map_err(io::Error::other)?;
                        members.push(header.offset);
                    }
                }
            }
            Ok(ControlFlow::Continue(()))
        })?;
        drop(seen);
        if members.is_empty() {
            return Ok(());
        }
        let cache = read_cache(self.size, &mut self.read);
        let archive = ArchiveFile::parse(&cache).map_err(|_| malformed())?;
        let (start, size) = table.unwrap_or((0, 0));
        let table = cache.read_bytes_at(start, size).map_err(|()| malformed())?;
        for offset in members {
            let member = archive
                .member(ArchiveOffset(offset))
                .map_err(|_| malformed())?;
            let name = member.name();
            if !member.is_thin() || name.is_empty() || name.contains(&0) {
                return Err(malformed());
            }
            if let Some(range) = table.subslice_range(name)
                && ((range.start != 0 && !table[..range.start].ends_with(b"/\n"))
                    || !table[range.end..].starts_with(b"/\n"))
            {
                return Err(malformed());
            }
            visit(name);
        }
        Ok(())
    }
}
