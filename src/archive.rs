//! Positioned reads of regular and thin `ar` archives.

use object::archive::{Header, MAGIC, TERMINATOR, THIN_MAGIC};
use object::pod::from_bytes;
use std::io;
use std::mem::offset_of;

/// A read-only view over a file of known length. The reader fills a byte
/// range at the requested offset or returns an error.
pub struct Archive<R> {
    size: u64,
    thin: bool,
    read: R,
}

/// An archive member header. Neither walking headers nor reading dates loads
/// member contents.
pub struct MemberHeader {
    offset: u64,
    name: [u8; 16],
    metadata: [u8; 24],
    size: u64,
}

impl MemberHeader {
    /// The offset of the date, UID and GID fields in the archive.
    pub fn metadata_offset(&self) -> u64 {
        self.offset + offset_of!(Header, date) as u64
    }

    /// The decimal date field, with its ASCII padding removed.
    pub fn date(&self) -> &[u8] {
        self.metadata[..12].trim_ascii()
    }

    pub(crate) fn metadata(&self) -> &[u8; 24] {
        &self.metadata
    }

    pub(crate) fn is_name_table(&self) -> bool {
        self.name.trim_ascii_end() == b"//"
    }

    fn is_table(&self) -> bool {
        matches!(self.name.trim_ascii_end(), b"/" | b"//" | b"/SYM64/")
    }
}

const MAGIC_SIZE: u64 = MAGIC.len() as u64;
const HEADER_SIZE: u64 = size_of::<Header>() as u64;

fn malformed() -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidData,
        "the file is a malformed ar archive",
    )
}

fn decimal(field: &[u8]) -> Option<u64> {
    if !field.iter().all(u8::is_ascii_digit) {
        return None;
    }
    std::str::from_utf8(field).ok()?.parse().ok()
}

impl<R: FnMut(u64, &mut [u8]) -> io::Result<()>> Archive<R> {
    /// Recognize the archive magic. A non-archive returns `Ok(None)`.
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

    /// Walk the headers in archive order, checking layout bounds and padding.
    /// A later malformed header can follow earlier calls to the visitor.
    pub fn visit_headers(
        &mut self,
        mut visit: impl FnMut(&MemberHeader) -> io::Result<()>,
    ) -> io::Result<()> {
        self.walk(|_, header| visit(header))
    }

    fn walk(
        &mut self,
        mut visit: impl FnMut(&mut R, &MemberHeader) -> io::Result<()>,
    ) -> io::Result<()> {
        let mut offset = MAGIC_SIZE;
        while offset < self.size {
            if self.size - offset < HEADER_SIZE {
                return Err(malformed());
            }
            let mut bytes = [0; HEADER_SIZE as usize];
            (self.read)(offset, &mut bytes)?;
            let (fields, _) = from_bytes::<Header>(&bytes).map_err(|_| malformed())?;
            if fields.terminator != TERMINATOR {
                return Err(malformed());
            }
            let size = decimal(fields.size.trim_ascii_end()).ok_or_else(malformed)?;
            let metadata = offset_of!(Header, date);
            let header = MemberHeader {
                offset,
                name: fields.name,
                metadata: bytes[metadata..metadata + 24].try_into().unwrap(),
                size,
            };
            let stored = if self.thin && !header.is_table() {
                0
            } else {
                size.next_multiple_of(2)
            };
            let payload = offset + HEADER_SIZE;
            if stored > self.size - payload {
                return Err(malformed());
            }
            visit(&mut self.read, &header)?;
            offset = payload + stored;
        }
        Ok(())
    }

    /// Return the raw external member names of a thin archive. Resolve relative
    /// paths in the caller, against the directory of the archive.
    pub fn thin_members(&mut self) -> io::Result<Vec<Vec<u8>>> {
        let mut members = Vec::new();
        if !self.thin {
            return Ok(members);
        }
        let mut names = None;
        self.walk(|read, header| {
            if header.is_name_table() {
                if names.is_some() {
                    return Err(malformed());
                }
                let len = usize::try_from(header.size).map_err(io::Error::other)?;
                let mut table = Vec::new();
                table.try_reserve_exact(len).map_err(io::Error::other)?;
                table.resize(len, 0);
                read(header.offset + HEADER_SIZE, &mut table)?;
                names = Some(table);
            } else if !header.is_table() {
                let name = thin_name(header.name.trim_ascii_end(), names.as_deref())?;
                members.try_reserve(1).map_err(io::Error::other)?;
                members.push(name.to_vec());
            }
            Ok(())
        })?;
        Ok(members)
    }
}

fn thin_name<'a>(name: &'a [u8], names: Option<&'a [u8]>) -> io::Result<&'a [u8]> {
    let name = if let Some(reference) = name.strip_prefix(b"/")
        && reference.first().is_some_and(u8::is_ascii_digit)
    {
        let offset = decimal(reference)
            .and_then(|offset| usize::try_from(offset).ok())
            .ok_or_else(malformed)?;
        let table = names.ok_or_else(malformed)?;
        if offset != 0
            && !table
                .get(..offset)
                .is_some_and(|prior| prior.ends_with(b"/\n"))
        {
            return Err(malformed());
        }
        let rest = table.get(offset..).ok_or_else(malformed)?;
        let end = rest
            .windows(2)
            .position(|pair| pair == b"/\n")
            .ok_or_else(malformed)?;
        &rest[..end]
    } else {
        if name.starts_with(b"#1/") {
            return Err(malformed());
        }
        name.strip_suffix(b"/").unwrap_or(name)
    };
    if name.is_empty() || name.contains(&0) {
        return Err(malformed());
    }
    Ok(name)
}
