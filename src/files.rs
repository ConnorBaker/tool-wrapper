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
pub(crate) use generated::edit_after;
pub use generated::{DirectEditError, GeneratedFile};
mod hook;
pub(crate) mod inheritance;
mod inputs;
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
pub use crate::staged::{StoreError, StoreOperation};

pub use crate::file_identity::Version as FileVersion;
use crate::file_identity::{Entry, FileIdentity, same_identity};
use crate::path_prefix_map::PathPrefixMap;
use rustix::fs::{MemfdFlags, Mode, OFlags};
use rustix::io::{FdFlags, fcntl_dupfd_cloexec, fcntl_setfd, retry_on_intr};
use std::env;
use std::ffi::{CStr, OsStr, OsString};
use std::fmt;
use std::fs::{File, Metadata};
use std::io::{self, Read, Seek, SeekFrom};
use std::os::fd::AsRawFd;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::{FileExt, MetadataExt};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;

pub(crate) fn quoted_path(path: &Path) -> impl fmt::Display + '_ {
    // Keep quotes and escapes, including for paths with non-UTF-8 bytes.
    fmt::from_fn(move |f| fmt::Debug::fmt(path, f))
}

/// Return the procfs path for the open descriptor. It is valid while the
/// descriptor remains open in the process that resolves the path.
#[must_use]
pub fn descriptor_path(file: &File) -> String {
    String::from_utf8(staged::slot_path(staged::OpenFile::raw_slot(file)))
        .unwrap_or_else(|_| unreachable!("the procfs prefix and decimal digits are ASCII"))
}

/// Create an empty, seekable file with close-on-exec set. It can be passed
/// to `Command` as standard I/O without inheriting its original descriptor.
///
/// # Errors
/// Returns an error if the kernel cannot create the anonymous file.
pub fn anonymous_file(name: &CStr) -> io::Result<File> {
    staged::Storage::create(&mut LinuxDescriptors, name)
}

/// Owns anonymous files named in arguments. Commands prepared by
/// `Tool::command` inherit them and keep their descriptor paths valid.
pub type InputFiles = staged::Owners<Arc<File>>;

impl InputFiles {
    /// Store the contents and return the inherited file's path as argument bytes.
    ///
    /// # Errors
    /// Identifies the failed create, write or duplicate operation and its original error.
    pub fn stage(&mut self, name: &CStr, contents: &[u8]) -> Result<Vec<u8>, StoreError> {
        staged::store(&mut LinuxDescriptors, &mut self.0, name, contents)
    }

    pub(crate) fn stage_encoded(
        &mut self,
        name: &CStr,
        words: &[Vec<u8>],
        accepts: impl Fn(&Vec<u8>) -> bool,
        encode: impl FnOnce(&[Vec<u8>]) -> Vec<u8>,
    ) -> Result<Vec<u8>, staged::StageError<io::Error>> {
        let image = staged::accepted_image(words, accepts, encode);
        match image {
            Ok(bytes) => self.stage(name, &bytes).map_err(staged::StageError::Store),
            Err(i) => Err(staged::StageError::Word(i)),
        }
    }

    /// Reserve a path now and fill it through the returned handle before launch.
    /// Positioned writes leave the command's file offset at the beginning.
    ///
    /// # Errors
    /// Identifies a failed create or duplicate operation. This method never writes.
    pub fn reserve(&mut self, name: &CStr) -> Result<(Vec<u8>, File), StoreError> {
        inputs::reserve(&mut LinuxDescriptors, &mut self.0, name)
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
        let input = read_regular(path, &mut remaining);
        match input {
            Err(error) => {
                drop(rewrite);
                Err(RewriteError::Read(error))
            }
            Ok(bytes) => match rewrite(&bytes) {
                Err(error) => Err(RewriteError::Edit(error)),
                Ok(None) => Ok(None),
                Ok(Some(replacement)) => match self.stage(name, &replacement) {
                    Ok(path) => Ok(Some(path)),
                    Err(error) => Err(RewriteError::Store(error)),
                },
            },
        }
    }

    #[cfg(test)]
    pub(crate) const fn len(&self) -> usize {
        self.0.len()
    }

    pub(crate) fn attach(&self, command: &mut Command) {
        inheritance::attach(command, &self.0);
    }
}

impl staged::OpenFile for File {
    fn raw_slot(&self) -> u32 {
        self.as_raw_fd() as u32
    }
}

impl inheritance::HookTarget for Command {
    type File = File;

    fn install(&mut self, hook: inheritance::Hook<File>) {
        // SAFETY: the callback owns every File it uses. After fork, enable
        // only updates the child's hook state and calls async-signal-safe fcntl.
        unsafe { self.pre_exec(hook::callback(hook, LinuxDescriptors)) };
    }
}

pub(crate) struct LinuxDescriptors;

impl staged::Duplicate for LinuxDescriptors {
    type File = File;
    type Error = io::Error;

    fn above_stdio(&mut self, file: &File) -> io::Result<File> {
        Ok(fcntl_dupfd_cloexec(file, libc::STDERR_FILENO + 1)?.into())
    }
}

impl staged::Storage<&CStr> for LinuxDescriptors {
    fn create(&mut self, name: &CStr) -> io::Result<File> {
        Ok(File::from(rustix::fs::memfd_create(
            name,
            MemfdFlags::CLOEXEC,
        )?))
    }

    fn write_at_zero(&self, file: &mut File, contents: &[u8]) -> io::Result<()> {
        file.write_all_at(contents, 0)
    }

    fn release(&mut self, file: File) {
        drop(file);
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
    Entry::follow(path.as_os_str().as_bytes()).is_ok_and(|info| !info.regular)
}

pub(crate) fn open_nonblocking(path: impl AsRef<Path>, flags: OFlags) -> io::Result<File> {
    let flags = flags | OFlags::NONBLOCK | OFlags::CLOEXEC;
    let fd = retry_on_intr(|| rustix::fs::open(path.as_ref(), flags, Mode::empty()))?;
    Ok(File::from(fd))
}

/// Open a regular input and return its descriptor and the version observed on it.
///
/// # Errors
/// Rejects nonregular inputs and preserves the errors from opening or inspecting the file.
/// A pathname containing a NUL byte returns `EINVAL` before lookup.
pub fn open_regular(path: impl AsRef<Path>) -> Result<(File, FileVersion), ReadError> {
    read_budget::open(&mut RegularInput, path.as_ref().as_os_str().as_bytes())
}

pub(crate) struct RegularInput;

impl read_budget::RegularFiles for RegularInput {
    type File = File;
    type Error = io::Error;
    type Metadata = FileVersion;

    fn path_regular(&mut self, path: &[u8]) -> io::Result<bool> {
        Ok(Entry::follow(path)?.regular)
    }

    fn open(&mut self, path: &[u8]) -> io::Result<File> {
        open_nonblocking(OsStr::from_bytes(path), OFlags::RDONLY | OFlags::NOCTTY)
    }

    fn stat(&mut self, file: &File) -> io::Result<(FileVersion, bool)> {
        let entry = Entry::from_file(file)?;
        Ok((entry.version, entry.regular))
    }

    fn close(&mut self, file: File) {
        drop(file);
    }
}

/// Read a regular tool input whose seekable length agrees with its bytes at EOF.
/// Charge the budget only after a complete, unambiguous read.
///
/// # Errors
/// Returns errors from opening, seeking, or reading. An input larger than the
/// remaining budget or with a length inconsistent with its contents is rejected.
pub fn read_regular(path: &OsStr, remaining: &mut usize) -> Result<Vec<u8>, ReadError> {
    read_budget::regular(&mut RegularInput, path.as_bytes(), remaining)
}

impl read_budget::ReadSource for File {
    type Error = io::Error;

    fn seek_end(&mut self) -> io::Result<u64> {
        self.seek(SeekFrom::End(0))
    }

    fn rewind(&mut self) -> io::Result<()> {
        Seek::rewind(self)
    }

    fn read_capped(&mut self, limit: u64) -> io::Result<Vec<u8>> {
        let mut bytes = Vec::new();
        self.take(limit).read_to_end(&mut bytes)?;
        Ok(bytes)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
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
    fn quoted_diagnostic_keeps_path_bytes_and_stops_at_formatter_error() {
        use std::fmt::Write as _;

        struct Limited(Vec<u8>, usize);
        impl fmt::Write for Limited {
            fn write_str(&mut self, chunk: &str) -> fmt::Result {
                let n = (self.1 - self.0.len()).min(chunk.len());
                self.0.extend_from_slice(&chunk.as_bytes()[..n]);
                if n == chunk.len() {
                    Ok(())
                } else {
                    Err(fmt::Error)
                }
            }
        }

        let path = Path::new(OsStr::from_bytes(
            b"\xF0\x9F\xA6\x80/\xff\xe2\x82\0'\"\\\n\t\r",
        ));
        let complete = "\"🦀/\\xFF\\xE2\\x82\\0'\\\"\\\\\\n\\t\\r\"";
        assert_eq!(quoted_path(path).to_string(), complete);
        for limit in 0..complete.len() {
            let mut writer = Limited(Vec::new(), limit);
            assert!(write!(writer, "{}", quoted_path(path)).is_err());
            assert_eq!(writer.0, complete.as_bytes()[..limit]);
        }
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
            Entry::follow(dangling.as_os_str().as_bytes())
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
                Entry::follow(&invalid).err().unwrap().raw_os_error(),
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
        let mut retained = inputs.0[0].as_ref();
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

        for (name, code) in [
            (directory.path().join("missing"), libc::ENOENT),
            (
                directory.path().join(OsStr::from_bytes(b"missing-\xff")),
                libc::ENOENT,
            ),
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
        assert_eq!(inputs.len(), 0);

        let staged = inputs
            .stage_rewrite(name, path, |bytes| {
                assert_eq!(bytes, b"input");
                Ok(Some(b"replacement".to_vec()))
            })?
            .unwrap();
        assert_eq!(fs::read(OsStr::from_bytes(&staged))?, b"replacement");
        assert_eq!(fs::read(path)?, b"input");
        Ok(())
    }
}
