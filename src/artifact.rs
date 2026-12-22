//! Inspect and edit bounded regions of in-memory and on-disk artifacts.

mod admission;
mod elf;
mod metadata;
mod object_elf;
mod object_header;
mod object_layout;
mod object_row;
mod owned_read;
pub(crate) mod positioned_file;
mod rewrite;
mod sections;
pub(crate) mod storage;
mod table_driver;

#[cfg(kani)]
#[doc(hidden)]
#[path = "../proof/elf_allocation.rs"]
pub mod elf_allocation_proof;

use positioned_file::appends;
use std::fs::File;
use std::io;
use std::os::unix::fs::FileExt;
pub use table_driver::ElfHeaderVersion;

/// Bytes in a fixed-size memory buffer or an open, seekable file.
pub type Artifact<'a> = storage::Storage<'a, &'a File>;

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
    pub fn read(&mut self, offset: u64, count: u64) -> io::Result<Vec<u8>> {
        self.read_range(&mut (), offset, count)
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
        self.rewrite_storage(edit, &mut (), &())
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

impl storage::Positioned for &File {
    type Error = io::Error;
    type Allocator = ();

    fn resize(&mut self, size: u64) -> io::Result<()> {
        positioned(self)?.set_len(size)
    }

    fn outside() -> io::Error {
        io::Error::other("byte range exceeds the artifact")
    }

    fn check_mode(&mut self) -> io::Result<()> {
        positioned(self).map(|_| ())
    }

    fn write_range(&mut self, offset: u64, bytes: &[u8]) -> io::Result<()> {
        positioned(self)?.write_all_at(bytes, offset)
    }

    fn read_into(&mut self, offset: u64, into: &mut [u8]) -> io::Result<()> {
        positioned_file::read_at(self, offset, into)
    }

    fn reserve(_: &mut (), count: usize) -> io::Result<Vec<u8>> {
        reserve_bytes(count)
    }

    fn read_owned(&mut self, offset: u64, count: u64) -> io::Result<Vec<u8>> {
        owned_read::read_owned!(
            count,
            io::Error::other("byte range exceeds the address space"),
            |len| reserve_bytes(len),
            |bytes| {
                bytes.resize(len, 0);
                self.read_into(offset, &mut bytes)
            }
        )
    }
}

struct FileInspection;

impl admission::Inspection<File, io::Error> for FileInspection {
    fn metadata(&mut self, file: &File) -> io::Result<(bool, u64)> {
        let entry =
            crate::file_identity::status(crate::file_identity::StatusSource::Descriptor(file))?;
        Ok((entry.regular, entry.version.len()))
    }

    fn appends(&mut self, file: &File) -> io::Result<bool> {
        appends(file)
    }
}

#[cfg(feature = "wrapper")]
impl<C: FnOnce(&mut Artifact<'_>) -> R, R> admission::Editing<File, C, R> for FileInspection {
    type Witness = ();

    fn invoke(&mut self, file: &File, size: u64, editor: C, _: ()) -> R {
        Artifact::edit_file(file, size, editor)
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

fn positioned(file: &File) -> io::Result<&File> {
    admission::require_positioned(appends(file)).map_err(admission_error)?;
    Ok(file)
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
pub fn is_elf(output: &mut Artifact<'_>) -> io::Result<bool> {
    output.starts_with(b"\x7fELF")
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
/// The predicate runs once for a nonzero version other than `EV_CURRENT`,
/// before any table lookup. Table validation can still reject the file.
/// A failed mode check drops the editor then the policy. Otherwise admission
/// consumes or drops the policy before the first edit. Keep the image stable
/// across both callbacks and the release of their captures.
/// Every admitted file goes through the same table and edit-range checks.
///
/// # Errors
/// An unrecognized object-file version returns [`io::ErrorKind::Unsupported`].
/// Version zero is malformed. All other errors follow [`edit_elf_sections`].
pub fn edit_elf_sections_with_versions(
    output: &mut Artifact<'_>,
    name: &[u8],
    accept_additional_version: impl FnOnce(ElfHeaderVersion) -> bool,
    mut update: impl FnMut(&mut [u8]) -> bool,
) -> io::Result<bool> {
    output.check_edit_mode()?;
    let plan = {
        let mut rows = Vec::new();
        let mut names = Vec::new();
        let tables = table_driver::admit(output, accept_additional_version, &mut rows, &mut names);
        elf::prepare(output, name, tables)?
    };
    sections::edit(output, &mut update, plan)
}

impl sections::Edits for Artifact<'_> {
    fn read(&mut self, offset: u64, size: u64) -> io::Result<Vec<u8>> {
        Artifact::read(self, offset, size)
    }

    fn write(&mut self, offset: u64, bytes: &[u8]) -> io::Result<()> {
        Artifact::write(self, offset, bytes)
    }
}

fn malformed_elf() -> io::Error {
    io::Error::other("the output is a malformed ELF file")
}

impl elf::Source for Artifact<'_> {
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
    type Error = io::Error;

    fn check_mode(&mut self) -> io::Result<()> {
        self.check_edit_mode()
    }

    fn extent(&self) -> u64 {
        self.size()
    }

    fn read(&mut self, offset: u64, into: &mut [u8]) -> io::Result<()> {
        self.read_exact(offset, into)
    }

    fn reserve(&mut self, offsets: &mut Vec<u64>) -> io::Result<()> {
        offsets.try_reserve(1).map_err(io::Error::other)
    }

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
    fn public_reads_and_writes_use_the_same_fixed_bounds() -> io::Result<()> {
        use std::io::{Seek, SeekFrom};

        for data in [&b""[..], b"\x7fEL", b"\x7fELF!", b"text"] {
            let mut file = tempfile::tempfile()?;
            file.write_all_at(data, 0)?;
            file.seek(SeekFrom::Start(41))?;
            let mut memory = data.to_vec();
            for mut artifact in [Artifact::Bytes(&mut memory), Artifact::file(&file)?] {
                assert_eq!(is_elf(&mut artifact)?, data.starts_with(b"\x7fELF"));
                let limits = (0..=data.len() as u64 + 1).chain([u64::MAX]);
                for offset in limits.clone() {
                    for count in limits.clone() {
                        let end = u128::from(offset) + u128::from(count);
                        let read = artifact.read(offset, count);
                        if end <= data.len() as u128 {
                            assert_eq!(
                                read?,
                                data[usize::try_from(offset).unwrap()
                                    ..usize::try_from(end).unwrap()]
                            );
                        } else {
                            assert_eq!(read.unwrap_err().kind(), io::ErrorKind::Other);
                        }
                    }
                }
                for offset in limits {
                    for replacement in [&b""[..], b"!", b"xy", b"abcdef"] {
                        let end = u128::from(offset) + replacement.len() as u128;
                        let result = artifact.write(offset, replacement);
                        let mut expected = data.to_vec();
                        if end <= data.len() as u128 {
                            result?;
                            expected
                                [usize::try_from(offset).unwrap()..usize::try_from(end).unwrap()]
                                .copy_from_slice(replacement);
                        } else {
                            assert_eq!(result.unwrap_err().kind(), io::ErrorKind::Other);
                        }
                        assert_eq!(artifact.read(0, artifact.size())?, expected);
                        artifact.write(0, data)?;
                    }
                }
                assert_eq!(artifact.size(), data.len() as u64);
            }
            assert_eq!(memory, data);
            assert_eq!(file.stream_position()?, 41);
            assert_eq!(file.metadata()?.len(), data.len() as u64);
            file.read_exact_at(&mut memory, 0)?;
            assert_eq!(memory, data);
        }
        Ok(())
    }

    #[test]
    fn exact_read_retains_the_prefix_after_eof() -> io::Result<()> {
        let file = tempfile::tempfile()?;
        file.write_all_at(b"x", 0)?;
        let mut bytes = [0; 2];
        let error = storage::Positioned::read_into(&mut &file, 0, &mut bytes).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::UnexpectedEof);
        assert_eq!(bytes[0], b'x');
        Ok(())
    }
}
