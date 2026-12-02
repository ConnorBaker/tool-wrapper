//! Inspect and edit bounded regions of in-memory and on-disk artifacts.

use crate::archive::Archive;
use object::LittleEndian;
use object::elf::{FileHeader64, SectionHeader64};
use object::read::elf::{FileHeader, SectionHeader};
use object::read::{ReadCache, ReadCacheOps, ReadRef};
use std::borrow::Cow;
use std::fs::File;
use std::io;
use std::ops::ControlFlow;
use std::os::unix::fs::FileExt;

/// Bytes in a fixed-size memory buffer or an open, seekable file.
pub enum Artifact<'a> {
    /// A borrowed buffer whose length is fixed for the duration of an edit.
    Bytes(&'a mut [u8]),
    /// Use the length of the opened file as `size`. For positioned edits,
    /// open the file for writing with append mode disabled.
    File {
        /// The open file used for positioned I/O.
        file: &'a File,
        /// The logical artifact length, updated after a successful resize.
        size: u64,
    },
}

impl Artifact<'_> {
    /// Return the current length in bytes.
    #[must_use]
    pub const fn size(&self) -> u64 {
        match self {
            Self::Bytes(bytes) => bytes.len() as u64,
            Self::File { size, .. } => *size,
        }
    }

    fn check_range(&self, offset: u64, count: u64) -> io::Result<()> {
        let size = self.size();
        if offset > size || count > size - offset {
            return Err(io::Error::other("byte range exceeds the artifact"));
        }
        Ok(())
    }

    /// Read a byte range without moving an open file's seek position.
    ///
    /// # Errors
    ///
    /// Returns an error for an out-of-bounds range, an unrepresentable read
    /// length, an allocation failure, or an I/O failure.
    pub fn read(&self, offset: u64, count: u64) -> io::Result<Vec<u8>> {
        match self.read_bytes(offset, count)? {
            Cow::Owned(bytes) => Ok(bytes),
            Cow::Borrowed(bytes) => {
                let mut owned = reserve_bytes(bytes.len())?;
                owned.extend_from_slice(bytes);
                Ok(owned)
            }
        }
    }

    fn read_exact_at(&self, offset: u64, into: &mut [u8]) -> io::Result<()> {
        self.check_range(offset, into.len() as u64)?;
        match self {
            Self::Bytes(bytes) => {
                let start = slice_index(offset);
                into.copy_from_slice(&bytes[start..start + into.len()]);
                Ok(())
            }
            Self::File { file, .. } => file.read_exact_at(into, offset),
        }
    }

    fn read_bytes(&self, offset: u64, count: u64) -> io::Result<Cow<'_, [u8]>> {
        self.check_range(offset, count)?;
        match self {
            Self::Bytes(bytes) => Ok(Cow::Borrowed(
                &bytes[slice_index(offset)..slice_index(offset + count)],
            )),
            Self::File { file, .. } => {
                let count = usize::try_from(count)
                    .map_err(|_| io::Error::other("byte range exceeds the address space"))?;
                let mut bytes = reserve_bytes(count)?;
                bytes.resize(count, 0);
                file.read_exact_at(&mut bytes, offset)?;
                Ok(Cow::Owned(bytes))
            }
        }
    }

    /// Write a byte range without moving an open file's seek position.
    ///
    /// # Errors
    ///
    /// An out-of-bounds range is rejected before writing. A file write error
    /// can leave some bytes applied.
    pub fn write(&mut self, offset: u64, bytes: &[u8]) -> io::Result<()> {
        self.check_range(offset, bytes.len() as u64)?;
        match self {
            Self::Bytes(output) => {
                let offset = slice_index(offset);
                output[offset..offset + bytes.len()].copy_from_slice(bytes);
                Ok(())
            }
            Self::File { file, .. } => file.write_all_at(bytes, offset),
        }
    }

    /// Rewrite the complete artifact. A callback error or `Ok(None)` leaves
    /// the bytes unchanged. Files can change length, while borrowed buffers
    /// must retain their original length.
    ///
    /// # Errors
    ///
    /// Returns an error if the artifact cannot be read, the callback fails,
    /// a borrowed buffer would change length, or a file operation fails.
    /// Errors while resizing or writing a file can leave it partially updated.
    pub fn rewrite(
        &mut self,
        edit: impl FnOnce(&[u8]) -> io::Result<Option<Vec<u8>>>,
    ) -> io::Result<()> {
        let Some(bytes) = edit(&self.read_bytes(0, self.size())?)? else {
            return Ok(());
        };
        match self {
            Self::Bytes(output) => {
                if bytes.len() != output.len() {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidInput,
                        "cannot resize a borrowed artifact",
                    ));
                }
                output.copy_from_slice(&bytes);
                Ok(())
            }
            Self::File { file, size } => {
                let new_size = bytes.len() as u64;
                if *size != new_size {
                    file.set_len(new_size)?;
                    *size = new_size;
                }
                file.write_all_at(&bytes, 0)
            }
        }
    }
}

fn reserve_bytes(count: usize) -> io::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    bytes
        .try_reserve_exact(count)
        .map_err(|_| io::ErrorKind::OutOfMemory)?;
    Ok(bytes)
}

fn slice_index(index: u64) -> usize {
    usize::try_from(index).expect("the checked range fits the byte slice length")
}

/// Check for the ELF magic bytes before choosing an artifact parser.
///
/// # Errors
/// Returns an error if the magic bytes cannot be read from the artifact.
pub fn is_elf(output: &Artifact<'_>) -> io::Result<bool> {
    let magic = object::elf::ELFMAG;
    let size = magic.len() as u64;
    Ok(output.size() >= size && *output.read_bytes(0, size)? == magic)
}

/// Update every file-backed section with this name, preserving its offset and size.
///
/// # Errors
///
/// Invalid section layouts or matching compressed sections are rejected
/// before the callback runs. A later read or write error can leave earlier
/// edits applied.
pub fn edit_elf_sections(
    output: &mut Artifact<'_>,
    name: &[u8],
    mut update: impl FnMut(&mut [u8]) -> bool,
) -> io::Result<bool> {
    let ranges = match output {
        Artifact::Bytes(bytes) => section_ranges(&**bytes, name),
        Artifact::File { file, size } => {
            let cache = read_cache(*size, |offset, bytes| file.read_exact_at(bytes, offset));
            section_ranges(&cache, name)
        }
    }?;
    let mut changed = false;
    for (offset, size) in ranges {
        let mut contents = output.read(offset, size)?;
        if update(&mut contents) {
            output.write(offset, &contents)?;
            changed = true;
        }
    }
    Ok(changed)
}

fn section_ranges<'a>(data: impl ReadRef<'a>, name: &[u8]) -> io::Result<Vec<(u64, u64)>> {
    let malformed = || io::Error::other("the output is a malformed ELF file");
    let endian = LittleEndian;
    let header = data
        .read_at::<FileHeader64<LittleEndian>>(0)
        .map_err(|()| malformed())?;
    if header.e_ident.magic != object::elf::ELFMAG
        || !header.is_class_64()
        || !header.is_little_endian()
        || usize::from(header.e_shentsize(endian)) != size_of::<SectionHeader64<LittleEndian>>()
    {
        return Err(io::Error::other(
            "the output isn't a 64-bit little-endian ELF file",
        ));
    }
    if !header.is_supported() {
        return Err(malformed());
    }
    let sections = header.sections(endian, data).map_err(|_| malformed())?;
    if sections.is_empty() {
        return Err(malformed());
    }
    let len = data.len().map_err(|()| malformed())?;
    let mut ranges = Vec::new();
    for section in sections.iter() {
        if sections
            .section_name(endian, section)
            .map_err(|_| malformed())?
            == name
            && let Some((offset, size)) = section.file_range(endian)
        {
            if section
                .sh_flags(endian)
                .contains(object::elf::SHF_COMPRESSED)
            {
                return Err(io::Error::new(
                    io::ErrorKind::Unsupported,
                    "cannot edit a compressed ELF section in place",
                ));
            }
            if offset > len || size > len - offset {
                return Err(malformed());
            }
            ranges.push((offset, size));
        }
    }
    Ok(ranges)
}

// Give object a seekable view without sharing a file offset or mapping the entire artifact.
pub(crate) fn read_cache(
    size: u64,
    read: impl FnMut(u64, &mut [u8]) -> io::Result<()>,
) -> ReadCache<impl ReadCacheOps> {
    ReadCache::new(Positioned {
        read,
        size,
        offset: 0,
    })
}

struct Positioned<R> {
    read: R,
    size: u64,
    offset: u64,
}

impl<R: FnMut(u64, &mut [u8]) -> io::Result<()>> ReadCacheOps for Positioned<R> {
    fn len(&mut self) -> Result<u64, ()> {
        Ok(self.size)
    }

    fn seek(&mut self, offset: u64) -> Result<u64, ()> {
        self.offset = offset;
        Ok(offset)
    }

    fn read(&mut self, bytes: &mut [u8]) -> Result<usize, ()> {
        let remaining = self.size.saturating_sub(self.offset);
        let size = usize::try_from(remaining)
            .unwrap_or(usize::MAX)
            .min(bytes.len());
        if size > 0 {
            self.read_exact(&mut bytes[..size])?;
        }
        Ok(size)
    }

    fn read_exact(&mut self, bytes: &mut [u8]) -> Result<(), ()> {
        (self.read)(self.offset, bytes).map_err(|_| ())?;
        self.offset += bytes.len() as u64;
        Ok(())
    }
}

/// Zero the metadata in a regular or thin archive after validating its member layout.
///
/// # Errors
///
/// An invalid member layout or a read error is reported before editing.
/// A write error can still leave an in-place file edit partially applied.
pub fn normalize_archive_metadata(output: &mut Artifact<'_>) -> io::Result<()> {
    // The date, UID, and GID fields are adjacent.
    const METADATA: &[u8; 24] = b"0           0     0     ";
    let mut edits = Vec::new();
    if let Some(mut archive) = Archive::open(output.size(), |offset, bytes: &mut [u8]| {
        output.read_exact_at(offset, bytes)
    })? {
        let _ = archive
            .visit_headers(|header| {
                let old = header.metadata();
                // The GNU long-name table can have blank date and ownership fields.
                let blank_names = header.is_name_table() && old.iter().all(|&byte| byte == b' ');
                if old != METADATA && !blank_names {
                    edits.try_reserve(1).map_err(io::Error::other)?;
                    edits.push(header.metadata_offset());
                }
                Ok(ControlFlow::Continue(()))
            })
            .map_err(|error| {
                if error.kind() == io::ErrorKind::InvalidData {
                    io::Error::other("the output is a malformed ar archive")
                } else {
                    error
                }
            })?;
    }
    for offset in edits {
        output.write(offset, METADATA)?;
    }
    Ok(())
}
