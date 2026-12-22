//! Stage inputs for child commands and inspect files for byte-preserving edits.

mod direct;
#[cfg(kani)]
#[doc(hidden)]
#[path = "../proof/direct_close.rs"]
pub mod direct_close_proof;
#[cfg(kani)]
#[path = "../proof/native_direct.rs"]
mod native_direct;
pub use direct::{DirectCleanup, DirectEditCause, DirectEditOutcome, RejectedEntry};
mod generated;
mod generated_state;
pub use generated::{DirectEditError, GeneratedFile, edit_output};
mod hook;
use crate::inheritance;
mod inputs;
use crate::installed_open as open;
pub use inputs::RewriteError;
#[cfg(kani)]
#[path = "../proof/response_owners.rs"]
mod response_owners;
#[cfg(kani)]
#[path = "../proof/response_storage.rs"]
mod response_storage;
use crate::read_budget;
pub use crate::read_budget::{ReadError, ReadOperation};
use crate::staged;
pub use crate::staged::{InputFiles, StoreError, StoreOperation, anonymous_file};

pub use crate::file_identity::Version as FileVersion;
use crate::file_identity::{FileIdentity, StatusSource, same_identity, status};
use crate::path_prefix_map::PathPrefixMap;
#[cfg(test)]
use rustix::fs::OFlags;
use rustix::io::{FdFlags, fcntl_setfd};
use std::env;
use std::ffi::{CStr, OsStr, OsString};
use std::fs::{File, Metadata};
use std::io;
#[cfg(test)]
use std::os::fd::AsRawFd;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
#[cfg(test)]
use std::os::unix::fs::FileExt;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Return the procfs path for the open descriptor. It is valid while the
/// descriptor remains open in the process that resolves the path.
#[must_use]
pub fn descriptor_path(file: &File) -> String {
    String::from_utf8(staged::slot_path(staged::OpenFile::raw_slot(file)))
        .unwrap_or_else(|_| unreachable!("the procfs prefix and decimal digits are ASCII"))
}

impl InputFiles {
    /// Store the contents and return the inherited file's path as argument bytes.
    ///
    /// # Errors
    /// Identifies the failed create, write or duplicate operation and its original error.
    pub fn stage(&mut self, name: &CStr, contents: &[u8]) -> Result<Vec<u8>, StoreError> {
        staged::store(&mut self.0, name, contents)
    }

    /// Reserve a path now and fill it through the returned handle before launch.
    /// Positioned writes leave the command's file offset at the beginning.
    ///
    /// # Errors
    /// Identifies a failed create or duplicate operation. This method never writes.
    pub fn reserve(&mut self, name: &CStr) -> Result<(Vec<u8>, File), StoreError> {
        inputs::reserve(&mut self.0, name)
    }

    /// Read a regular input and stage the replacement returned by the editor.
    /// `Ok(None)` leaves the original argument in use. The read releases
    /// its input before calling the editor or dropping it unused on failure.
    ///
    /// # Errors
    /// Returns errors from reading the input, editing its bytes, or staging the replacement.
    pub fn stage_rewrite(
        &mut self,
        name: &CStr,
        path: &OsStr,
        rewrite: impl FnOnce(&[u8]) -> io::Result<Option<Vec<u8>>>,
    ) -> Result<Option<Vec<u8>>, RewriteError> {
        let mut remaining = usize::MAX;
        let read = read_regular(path, &mut remaining);
        inputs::stage_replacement(self, name, read, rewrite)
    }

    #[cfg(test)]
    pub(crate) const fn len(&self) -> usize {
        self.0.len()
    }
}

impl inheritance::HookTarget for Command {
    type File = File;

    fn install(&mut self, hook: inheritance::Hook<File>) {
        // SAFETY: the callback owns every File it uses. After fork, enable
        // only updates the child's hook state and calls async-signal-safe fcntl.
        unsafe { crate::process::register_hook(self, hook::callback(hook, LinuxDescriptors)) };
    }
}

pub(crate) struct LinuxDescriptors;

impl inheritance::Duplicate for LinuxDescriptors {
    type File = File;
    type Error = io::Error;

    fn above_stdio(&mut self, file: &File) -> io::Result<File> {
        open::duplicate_file(file)
    }
}

impl inheritance::DescriptorFlags for LinuxDescriptors {
    type File = File;
    type Error = io::Error;
    type Frame = ();

    fn set(&mut self, file: &File, close: bool) -> io::Result<()> {
        let flags = if close {
            FdFlags::CLOEXEC
        } else {
            FdFlags::empty()
        };
        Ok(fcntl_setfd(file, flags)?)
    }
}

/// Return an absolute mapped path that names the current working directory.
#[must_use]
pub fn mapped_working_directory(paths: &PathPrefixMap) -> Option<PathBuf> {
    let cwd = env::current_dir().ok()?;
    crate::path_prefix_map::working_directory(paths, cwd.as_os_str().as_bytes())
        .map(|path| PathBuf::from(OsString::from_vec(path)))
}

/// Compare the device and inode numbers reported by two metadata snapshots.
#[must_use]
pub fn same_file(a: &Metadata, b: &Metadata) -> bool {
    same_identity(file_identity(a), file_identity(b))
}

pub(crate) fn file_identity(info: &Metadata) -> FileIdentity {
    (info.dev(), info.ino())
}

/// Check whether the existing path resolves to a nonregular entry.
/// A missing path or failed metadata lookup returns `false`.
#[must_use]
pub fn special_file(path: &Path) -> bool {
    status(StatusSource::Path(None, path.as_os_str().as_bytes(), true))
        .is_ok_and(|info| !info.is_regular())
}

/// Open a regular input and return its descriptor and the version observed on it.
///
/// # Errors
/// Rejects nonregular inputs and preserves the errors from opening or inspecting the file.
/// A pathname containing a NUL byte returns `EINVAL` before lookup.
pub fn open_regular(path: impl AsRef<Path>) -> Result<(File, FileVersion), ReadError> {
    read_budget::open(path.as_ref().as_os_str().as_bytes())
}

/// Read a regular tool input whose seekable length agrees with its bytes at EOF.
/// Charge the budget only after a complete, unambiguous read.
///
/// # Errors
/// Returns errors from opening, seeking, or reading. An input larger than the
/// remaining budget or with a length inconsistent with its contents is rejected.
pub fn read_regular(path: &OsStr, remaining: &mut usize) -> Result<Vec<u8>, ReadError> {
    read_budget::regular(path.as_bytes(), remaining)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::io::{Seek, SeekFrom};
    use std::os::unix::fs::symlink;

    #[test]
    fn reserve_failure_and_kernel_enomem_are_distinct() {
        let reserve = Vec::<u8>::new().try_reserve(usize::MAX).unwrap_err();
        let reserve = io::Error::from(reserve);
        let kernel = io::Error::from_raw_os_error(libc::ENOMEM);

        assert_eq!(reserve.kind(), io::ErrorKind::OutOfMemory);
        assert_eq!(reserve.raw_os_error(), None);
        assert!(reserve.get_ref().is_none());
        assert_eq!(kernel.kind(), io::ErrorKind::OutOfMemory);
        assert_eq!(kernel.raw_os_error(), Some(libc::ENOMEM));
    }

    #[test]
    fn followed_status_distinguishes_symlink_targets_and_lookup_failures() -> io::Result<()> {
        let root = tempfile::tempdir()?;
        let target_file = root.path().join("regular");
        let target_dir = root.path().join("directory");
        fs::write(&target_file, b"contents")?;
        fs::create_dir(&target_dir)?;

        let file_link = root.path().join("file-link");
        let dir_link = root.path().join("dir-link");
        let dangling = root.path().join("dangling");
        symlink(&target_file, &file_link)?;
        symlink(&target_dir, &dir_link)?;
        symlink(root.path().join("missing"), &dangling)?;

        assert!(!special_file(&file_link));
        assert!(special_file(&dir_link));
        assert!(!special_file(&dangling));
        let raw_link = root.path().join(OsStr::from_bytes(b"dir-\xff"));
        match symlink(&target_dir, &raw_link) {
            Ok(()) => assert!(special_file(&raw_link)),
            // Some test filesystems reject these name bytes at creation.
            Err(error) if error.raw_os_error() == Some(libc::EILSEQ) => {
                assert!(!special_file(&raw_link));
            }
            Err(error) => return Err(error),
        }
        assert_eq!(
            status(StatusSource::Path(
                None,
                dangling.as_os_str().as_bytes(),
                true
            ))
            .err()
            .unwrap()
            .raw_os_error(),
            Some(libc::ENOENT)
        );

        let bytes = dir_link.as_os_str().as_bytes();
        for suffix_length in [1, 1024] {
            let mut invalid = bytes.to_vec();
            invalid.resize(bytes.len() + suffix_length, 0);
            assert!(!special_file(Path::new(OsStr::from_bytes(&invalid))));
            assert_eq!(
                status(StatusSource::Path(None, &invalid, true))
                    .err()
                    .unwrap()
                    .raw_os_error(),
                Some(libc::EINVAL)
            );
        }
        Ok(())
    }

    #[test]
    fn reserved_input_shares_its_offset_and_keeps_both_descriptors_close_on_exec() -> io::Result<()>
    {
        let mut inputs = InputFiles::default();
        let (path, mut writer) = inputs.reserve(c"reserved").map_err(|e| e.source)?;
        let mut retained = &inputs.0[0];
        assert_eq!(path, descriptor_path(retained).as_bytes());
        assert_eq!(
            path,
            format!("/proc/self/fd/{}", retained.as_raw_fd()).as_bytes()
        );
        assert!(retained.as_raw_fd() >= 3);
        assert_ne!(writer.as_raw_fd(), retained.as_raw_fd());
        for file in [&writer, retained] {
            assert!(rustix::io::fcntl_getfd(file)?.contains(FdFlags::CLOEXEC));
        }
        writer.write_all_at(b"payload", 0)?;
        assert_eq!(retained.stream_position()?, 0);
        writer.seek(SeekFrom::Start(3))?;
        assert_eq!(retained.stream_position()?, 3);
        drop(writer);
        assert_eq!(fs::read(OsStr::from_bytes(&path))?, b"payload");

        Ok(())
    }

    #[test]
    fn regular_open_returns_the_opened_inode_and_preserves_lookup_errors()
    -> Result<(), Box<dyn std::error::Error>> {
        let directory = tempfile::tempdir()?;
        let target = directory.path().join("target");
        let alias = directory.path().join("alias-\n");
        fs::write(&target, b"contents")?;
        symlink(&target, &alias)?;

        let (file, observed) = open_regular(&alias)?;
        let expected = fs::metadata(&target)?;
        let actual = file.metadata()?;
        assert_eq!(observed.identity(), (expected.dev(), expected.ino()));
        assert_eq!(observed.identity(), (actual.dev(), actual.ino()));
        assert_eq!(observed.len(), actual.len());
        assert!(!observed.is_empty());
        assert!(rustix::io::fcntl_getfd(&file)?.contains(FdFlags::CLOEXEC));
        assert!(rustix::fs::fcntl_getfl(&file)?.contains(OFlags::NONBLOCK));
        let error = open_regular(directory.path()).unwrap_err();
        assert!(matches!(error, ReadError::PathNotRegular));
        assert!(error.io_error().is_none());
        let projected = error.into_io_error();
        assert_eq!(projected.kind(), io::ErrorKind::Other);
        assert!(matches!(
            projected.downcast::<ReadError>(),
            Ok(ReadError::PathNotRegular)
        ));

        // A filesystem can reject the name bytes before looking up the inode.
        let non_utf8 = directory.path().join(OsStr::from_bytes(b"missing-\xff"));
        let lookup = fs::File::open(&non_utf8)
            .unwrap_err()
            .raw_os_error()
            .unwrap();
        assert!(matches!(lookup, libc::ENOENT | libc::EILSEQ));
        for (name, code) in [
            (directory.path().join("missing"), libc::ENOENT),
            (non_utf8, lookup),
            (
                directory.path().join(OsStr::from_bytes(b"bad\0path")),
                libc::EINVAL,
            ),
        ] {
            let error = open_regular(&name).unwrap_err();
            assert!(matches!(error, ReadError::Io(ReadOperation::Lookup, _)));
            assert_eq!(error.io_error().unwrap().raw_os_error(), Some(code));
            assert_eq!(error.into_io_error().raw_os_error(), Some(code));
        }
        Ok(())
    }

    #[test]
    fn staged_rewrite_preserves_no_edits_and_propagates_errors()
    -> Result<(), Box<dyn std::error::Error>> {
        let directory = tempfile::tempdir()?;
        let path = directory.path().join("input");
        let path = path.as_os_str();
        let mut inputs = InputFiles::default();
        let name = c"staged-rewrite";

        let error = inputs
            .stage_rewrite(name, path, |_| panic!("edited missing input"))
            .unwrap_err();
        assert!(matches!(
            error,
            RewriteError::Read(ReadError::Io(ReadOperation::Lookup, _))
        ));
        assert_eq!(error.io_error().unwrap().raw_os_error(), Some(libc::ENOENT));
        assert_eq!(error.into_io_error().raw_os_error(), Some(libc::ENOENT));

        fs::write(path, b"input")?;
        assert!(inputs.stage_rewrite(name, path, |_| Ok(None))?.is_none());
        let error = inputs
            .stage_rewrite(name, path, |_| {
                Err(io::Error::from_raw_os_error(libc::ENOENT))
            })
            .unwrap_err();
        assert!(matches!(error, RewriteError::Edit(_)));
        assert_eq!(error.into_io_error().raw_os_error(), Some(libc::ENOENT));
        let original = io::Error::other("editor error");
        let payload = std::ptr::from_ref(original.get_ref().unwrap());
        let error = inputs
            .stage_rewrite(name, path, |_| Err(original))
            .unwrap_err();
        assert!(matches!(error, RewriteError::Edit(_)));
        assert!(std::ptr::eq(
            error.into_io_error().get_ref().unwrap(),
            payload
        ));
        assert_eq!(inputs.len(), 0);

        // The editor may claim a free slot while the input is closed.
        let mut claimed = None;
        let staged = inputs
            .stage_rewrite(name, path, |bytes| {
                assert_eq!(bytes, b"input");
                claimed = Some(File::open(path)?);
                Ok(Some(b"replacement".to_vec()))
            })?
            .unwrap();
        let claimed = claimed.unwrap();
        assert_ne!(claimed.as_raw_fd(), inputs.0[0].as_raw_fd());
        assert_eq!(fs::read(descriptor_path(&claimed))?, b"input");
        assert_eq!(fs::read(OsStr::from_bytes(&staged))?, b"replacement");
        assert_eq!(fs::read(path)?, b"input");
        Ok(())
    }
}
