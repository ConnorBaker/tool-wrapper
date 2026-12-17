//! Inspect and edit bounded regions of in-memory and on-disk artifacts.

mod admission;
mod elf;
mod metadata;
mod metadata_cache;
mod object_elf;
mod object_header;
mod object_layout;
mod object_row;
mod owned_read;
mod range;
mod rewrite;
mod sections;
pub(crate) mod storage;
mod table_driver;

#[cfg(kani)]
#[doc(hidden)]
#[path = "../proof/elf_allocation.rs"]
pub mod elf_allocation_proof;

use crate::archive::header;
use rustix::fs::{FileType, OFlags, fcntl_getfl, fstat};
use std::fs::File;
use std::io;
use std::os::unix::fs::FileExt;
pub use table_driver::ElfHeaderVersion;

/// Bytes in a fixed-size memory buffer or an open, seekable file.
pub type Artifact<'a> = storage::Storage<&'a mut [u8], &'a File>;

/// A borrowed file and the length observed on its descriptor.
pub type FileArtifact<'a> = storage::FileStorage<&'a File>;

impl<'a> Artifact<'a> {
    /// Borrow an ordinary, byte-addressable regular file whose reported length
    /// describes its contents. Read-only handles support inspection.
    ///
    /// Keep the backing contents, length, and file status flags stable outside
    /// this artifact, including through aliases held by callbacks. Duplicated
    /// descriptors share status flags. A concurrent flag change can race a
    /// positioned write. The partial-prefix guarantee on a failed buffered
    /// write requires a backing store with ordinary buffered file semantics.
    ///
    /// # Errors
    /// Returns an error if descriptor inspection fails, the file is not regular,
    /// or append mode is set.
    pub fn file(file: &'a File) -> io::Result<Self> {
        let size = admission::admit(&mut FileInspection, file, None).map_err(admission_error)?;
        Ok(Self::File(FileArtifact { file, size }))
    }

    #[cfg(feature = "wrapper")]
    pub(crate) fn edit_checked(
        file: &'a File,
        size: u64,
        editor: impl FnOnce(&mut Artifact<'_>) -> io::Result<()>,
    ) -> io::Result<io::Result<()>> {
        let mut io = FileInspection;
        let observed = admission::admit(&mut io, file, Some(size));
        admission::complete_edit(&mut io, file, observed, editor, ()).map_err(admission_error)
    }

    fn check_edit_mode(&mut self) -> io::Result<()> {
        self.check_storage_mode()
    }

    /// Read a byte range without moving an open file's seek position.
    ///
    /// # Errors
    ///
    /// Returns an error for an out-of-bounds range, an unrepresentable read
    /// length, an allocation failure, or an I/O failure.
    pub fn read(&self, offset: u64, count: u64) -> io::Result<Vec<u8>> {
        self.with_reader(|mut reader| reader.read_range(&mut (), offset, count))
    }

    fn read_exact_at(&self, offset: u64, into: &mut [u8]) -> io::Result<()> {
        self.with_reader(|mut reader| reader.read_exact(offset, into))
    }

    // Only the positioned-I/O receiver is borrowed mutably. The native
    // receiver is a copy of the file reference and performs no seek.
    pub(crate) fn with_reader<R>(
        &self,
        read: impl FnOnce(storage::Storage<&[u8], &mut &File>) -> R,
    ) -> R {
        match self {
            Self::Bytes(bytes) => read(storage::Storage::Bytes(bytes)),
            Self::File(open) => read(storage::Storage::File(storage::FileStorage {
                file: &mut { open.file },
                size: open.size,
            })),
        }
    }

    /// Write a byte range without moving an open file's seek position.
    ///
    /// # Errors
    ///
    /// An out-of-bounds range is rejected before writing. A file write error
    /// can leave some bytes applied.
    pub fn write(&mut self, offset: u64, bytes: &[u8]) -> io::Result<()> {
        self.write_storage(offset, bytes)
    }

    /// Rewrite the complete artifact. A callback error or `Ok(None)` leaves
    /// the bytes unchanged. Files can change length, while borrowed buffers
    /// must retain their original length. Keep the backing file stable against
    /// other writers, including writes through another handle in the callback.
    ///
    /// # Errors
    ///
    /// Returns an error if the artifact cannot be read, the callback fails,
    /// a borrowed buffer would change length, or a file operation fails.
    /// A successful resize updates the stored length even when the subsequent
    /// positioned write fails. A write error can leave the file partially updated.
    pub fn rewrite(
        &mut self,
        edit: impl FnOnce(&[u8]) -> io::Result<Option<Vec<u8>>>,
    ) -> io::Result<()> {
        self.rewrite_storage(edit)
    }
}

impl rewrite::FixedSizeError for io::Error {
    fn wrong_length() -> io::Error {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "cannot resize a borrowed artifact",
        )
    }
}

impl rewrite::Backing for &File {
    type Error = io::Error;

    fn snapshot(&mut self, size: u64) -> io::Result<Vec<u8>> {
        read_file(self, 0, size)
    }

    fn resize(&mut self, size: u64) -> io::Result<()> {
        positioned(self)?.set_len(size)
    }

    fn write(&mut self, offset: u64, bytes: &[u8]) -> io::Result<()> {
        storage::Positioned::write_range(self, offset, bytes)
    }
}

impl storage::Positioned for &File {
    fn outside() -> io::Error {
        outside()
    }

    fn check_mode(&mut self) -> io::Result<()> {
        positioned(self).map(|_| ())
    }

    fn write_range(&mut self, offset: u64, bytes: &[u8]) -> io::Result<()> {
        positioned(self)?.write_all_at(bytes, offset)
    }
}

impl storage::ReadAt for &File {
    type Error = io::Error;

    fn read_into(&mut self, offset: u64, into: &mut [u8]) -> io::Result<()> {
        self.read_exact_at(into, offset)
    }
}

impl storage::PositionedRead for &File {
    type Allocator = ();

    fn outside() -> io::Error {
        outside()
    }

    fn reserve(_: &mut (), count: usize) -> io::Result<Vec<u8>> {
        reserve_bytes(count)
    }

    fn read_owned(&mut self, offset: u64, count: u64) -> io::Result<Vec<u8>> {
        read_file(self, offset, count)
    }
}

struct FileInspection;

impl admission::Inspection<File, io::Error> for FileInspection {
    fn metadata(&mut self, file: &File) -> io::Result<(bool, u64)> {
        let metadata = fstat(file)?;
        Ok((
            matches!(
                FileType::from_raw_mode(metadata.st_mode),
                FileType::RegularFile
            ),
            metadata.st_size as u64,
        ))
    }

    fn appends(&mut self, file: &File) -> io::Result<bool> {
        appends(file)
    }
}

#[cfg(feature = "wrapper")]
impl<C: FnOnce(&mut Artifact<'_>) -> R, R> admission::Editing<File, C, R> for FileInspection {
    type Witness = ();

    fn invoke(&mut self, file: &File, size: u64, editor: C, _: ()) -> R {
        editor(&mut Artifact::File(FileArtifact { file, size }))
    }

    fn discard(&mut self, _: &File, editor: C) {
        drop(editor);
    }
}

fn admission_error(error: admission::Rejection<io::Error>) -> io::Error {
    match error {
        admission::Rejection::Io(error) => error,
        admission::Rejection::NotRegular => io::Error::new(
            io::ErrorKind::InvalidInput,
            "artifact requires a regular file",
        ),
        admission::Rejection::Append => io::Error::new(
            io::ErrorKind::InvalidInput,
            "positioned artifact edits require append mode to be disabled",
        ),
        admission::Rejection::ChangedLength => {
            io::Error::other("the artifact length changed before editing")
        }
    }
}

fn appends(file: &File) -> io::Result<bool> {
    match fcntl_getfl(file) {
        Ok(flags) => Ok(flags.contains(OFlags::APPEND)),
        Err(error) => Err(error.into()),
    }
}

fn positioned(file: &File) -> io::Result<&File> {
    admission::require_positioned(appends(file)).map_err(admission_error)?;
    Ok(file)
}

fn read_file(mut file: &File, offset: u64, count: u64) -> io::Result<Vec<u8>> {
    owned_read::read_owned!(
        count,
        io::Error::other("byte range exceeds the address space"),
        |len| reserve_bytes(len),
        |bytes| {
            bytes.resize(len, 0);
            storage::ReadAt::read_into(&mut file, offset, &mut bytes)
        }
    )
}

fn outside() -> io::Error {
    io::Error::other("byte range exceeds the artifact")
}

fn reserve_bytes(count: usize) -> io::Result<Vec<u8>> {
    owned_read::reserve_empty!(Vec::new(), |bytes| {
        bytes
            .try_reserve_exact(count)
            .map_err(|_| io::ErrorKind::OutOfMemory)
    })
}

/// Check the four-byte ELF magic before choosing an artifact parser.
/// A shorter artifact returns false without reading. The probe uses local storage.
///
/// # Errors
/// Returns an error if the magic bytes cannot be read from the artifact.
pub fn is_elf(output: &Artifact<'_>) -> io::Result<bool> {
    const {
        let magic = object::elf::ELFMAG;
        assert!(magic[0] == 0x7f && magic[1] == b'E' && magic[2] == b'L' && magic[3] == b'F');
    }
    output.with_reader(|mut reader| reader.starts_with(&object::elf::ELFMAG))
}

/// Update every file-backed section with this name in a version-1 little-endian
/// ELF64 image, preserving its offset and size.
///
/// The callback sees the original bytes of each matching section in table
/// order. Selection uses the names at entry, including when a callback edits
/// the section-name table itself. Returning `true` approves writing the
/// fixed-size buffer back to that section's original file offset. On success
/// the result is `true` if any callback approved a write, even for identical
/// bytes or an empty section. On every return, bytes outside the approved
/// section ranges retain their entry values.
/// Keep the backing file at its recorded length and stable against other
/// writers and status-flag changes throughout the edit.
/// For a compatible format with a different object-file version, use
/// [`edit_elf_sections_with_versions`].
///
/// # Errors
///
/// Section editing requires a section header table and an uncompressed
/// section-name string table. Validation covers table coordinates, section
/// names and storage ranges. An overlap involving a selected section or a
/// matching compressed file-backed section fails before the first callback.
/// Admission checks the header ranges. The planner visits the rows in
/// section-table order. The first row failure takes precedence over an overlap.
/// A payload read or write failure returns the original error. The length and
/// earlier disjoint edits survive. A failed buffered write can apply a prefix
/// of the attempted section on a backing store with ordinary buffered file
/// semantics. With direct I/O, bytes within that section may be inconsistent.
pub fn edit_elf_sections(
    output: &mut Artifact<'_>,
    name: &[u8],
    update: impl FnMut(&mut [u8]) -> bool,
) -> io::Result<bool> {
    edit_elf_sections_with_versions(output, name, table_driver::reject_extra_version, update)
}

/// Edit named sections as in [`edit_elf_sections`], accepting additional
/// object-file versions whose section layout the caller recognizes.
/// The predicate receives only nonzero versions other than `EV_CURRENT`.
/// The editor calls it before table validation, which may still reject the file.
/// Every admitted file goes through the same table and edit-range checks.
///
/// # Errors
/// An unrecognized object-file version returns [`io::ErrorKind::Unsupported`].
/// Version zero is malformed. All other errors follow [`edit_elf_sections`].
pub fn edit_elf_sections_with_versions(
    output: &mut Artifact<'_>,
    name: &[u8],
    accept_additional_version: fn(ElfHeaderVersion) -> bool,
    update: impl FnMut(&mut [u8]) -> bool,
) -> io::Result<bool> {
    let mut editor = SectionEditor { output, update };
    sections::edit_admitted!(&mut editor, |io| {
        let cache = object_elf::Cache::new();
        let tables = object_elf::tables(io.output, &cache, accept_additional_version);
        elf::prepare(&*io, name, tables)
    })
}

struct SectionEditor<'a, 'b, F> {
    output: &'a mut Artifact<'b>,
    update: F,
}

impl<F> SectionEditor<'_, '_, F> {
    fn check_edit_mode(&mut self) -> io::Result<()> {
        self.output.check_edit_mode()
    }
}

impl<F: FnMut(&mut [u8]) -> bool> sections::Edits for SectionEditor<'_, '_, F> {
    fn read(&mut self, offset: u64, size: u64) -> io::Result<Vec<u8>> {
        self.output.read(offset, size)
    }

    fn update(&mut self, bytes: &mut [u8]) -> bool {
        crate::invoke::one(&mut self.update, bytes)
    }

    fn write(&mut self, offset: u64, bytes: &[u8]) -> io::Result<()> {
        self.output.write(offset, bytes)
    }
}

fn malformed_elf() -> io::Error {
    io::Error::other("the output is a malformed ELF file")
}

impl<F> elf::Source for SectionEditor<'_, '_, F> {
    type Error = io::Error;
    fn error(&self, fault: elf::Fault) -> io::Error {
        match fault {
            elf::Fault::Malformed => malformed_elf(),
            elf::Fault::Compressed => io::Error::new(
                io::ErrorKind::Unsupported,
                "cannot edit a compressed ELF section in place",
            ),
        }
    }

    fn reserve<T>(&self, items: &mut Vec<T>) -> io::Result<()> {
        items
            .try_reserve(1)
            .map_err(|_| io::ErrorKind::OutOfMemory.into())
    }
}

/// Set each regular or GNU thin archive member's date, UID, and GID to zero.
/// A GNU name table with blank metadata retains its padding. Inputs without
/// archive magic are left untouched. After success, normalizing the same
/// bytes again requires no writes.
///
/// # Errors
///
/// Layout, read, and allocation failures occur before editing. Fields are
/// written in physical order. A file write error leaves earlier fields applied
/// and can partially change the attempted field. Direct I/O can leave that
/// field inconsistent. These guarantees require a stable file of the declared
/// length with append mode disabled.
pub fn normalize_archive_metadata(output: &mut Artifact<'_>) -> io::Result<()> {
    metadata::normalize_checked(output)
}

impl metadata::ArchiveEdit for Artifact<'_> {
    fn check_mode(&mut self) -> io::Result<()> {
        self.check_edit_mode()
    }

    fn extent(&self) -> u64 {
        self.size()
    }
}

impl metadata::ArchiveInput for Artifact<'_> {
    fn magic(&mut self) -> io::Result<[u8; 8]> {
        let mut bytes = [0; 8];
        self.read_exact_at(0, &mut bytes)?;
        Ok(bytes)
    }

    fn read_header(&mut self, offset: u64) -> io::Result<header::Raw> {
        let mut bytes = [0; header::LENGTH];
        self.read_exact_at(offset, &mut bytes).map_err(|error| {
            if error.kind() == io::ErrorKind::InvalidData {
                metadata::ArchiveWrites::malformed(self)
            } else {
                error
            }
        })?;
        Ok(bytes)
    }

    fn reserve(&mut self, offsets: &mut Vec<u64>) -> io::Result<()> {
        offsets.try_reserve(1).map_err(io::Error::other)
    }
}

impl metadata::ArchiveWrites for Artifact<'_> {
    type Error = io::Error;

    fn write(&mut self, offset: u64, value: &[u8]) -> io::Result<()> {
        Artifact::write(self, offset, value)
    }

    fn malformed(&self) -> io::Error {
        io::Error::other("the output is a malformed ar archive")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_read_retains_the_prefix_after_eof() -> io::Result<()> {
        let file = tempfile::tempfile()?;
        file.write_all_at(b"x", 0)?;
        let mut bytes = [0; 2];
        let error = storage::ReadAt::read_into(&mut &file, 0, &mut bytes).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::UnexpectedEof);
        assert_eq!(bytes[0], b'x');
        Ok(())
    }
}
