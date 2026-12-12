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

use crate::artifact::Artifact;
pub use crate::file_identity::Version as FileVersion;
use crate::file_identity::{Entry, FileIdentity, Version, same_identity};
use crate::path_prefix_map::PathPrefixMap;
use crate::process::{RunCompletion, RunReport, Tool};
use rustix::fs::{MemfdFlags, Mode, OFlags};
use rustix::io::{FdFlags, fcntl_dupfd_cloexec, fcntl_setfd, retry_on_intr};
use std::env;
use std::ffi::{CStr, OsStr, OsString};
use std::fmt;
use std::fs::{File, Metadata};
use std::io::{self, Read, Seek, SeekFrom};
use std::os::fd::{AsRawFd, IntoRawFd};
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
    String::from_utf8(staged::slot_path(file.as_raw_fd().unsigned_abs()))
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

    pub(crate) fn apply_args(
        &mut self,
        args: &mut crate::process::Arguments,
        prepared: Option<crate::process::PreparedArgs>,
    ) {
        crate::process::command_words::prepared(
            args,
            &mut self.0,
            prepared.map(|value| (value.args, value.inputs.0)),
        );
    }
}

impl staged::OpenFile for File {
    fn raw_slot(&self) -> u32 {
        self.as_raw_fd().unsigned_abs()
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

/// Observe a direct output path before a tool starts and edit the new version.
///
/// The final path component must be absent or a regular file with one link.
/// Keep the output path and its ancestors stable during editing and cleanup.
/// A relative path requires the working directory to stay the same.
pub struct GeneratedFile {
    path: PathBuf,
    before: Option<Version>,
}

fn output_metadata(path: &Path) -> io::Result<Option<Entry>> {
    match Entry::at(path) {
        Ok(entry) => Ok(Some(entry)),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(error),
    }
}

struct DirectOutput;

impl<C: FnOnce(&mut Artifact<'_>) -> io::Result<()>> direct::Output<PathBuf, File, C, io::Error>
    for DirectOutput
{
    fn lookup(&mut self, path: &PathBuf) -> io::Result<Option<Entry>> {
        output_metadata(path)
    }

    fn open(&mut self, path: &PathBuf) -> io::Result<(File, Entry)> {
        let file = open_nonblocking(path, OFlags::RDWR | OFlags::NOFOLLOW | OFlags::NOCTTY)?;
        let entry = Entry::from_file(&file)?;
        Ok((file, entry))
    }

    fn update(&mut self, file: &File, size: u64, editor: C) -> io::Result<io::Result<()>> {
        Artifact::edit_checked(file, size, editor)
    }

    fn close(&mut self, file: File) -> direct::Close<io::Error> {
        // SAFETY: into_raw_fd consumes the sole owner. Linux releases the slot
        // even when close reports EINTR, so never retry with this number.
        if unsafe { libc::close(file.into_raw_fd()) } < 0 {
            let error = io::Error::last_os_error();
            if error.kind() == io::ErrorKind::Interrupted {
                direct::Close::Interrupted
            } else {
                direct::Close::Failed(error)
            }
        } else {
            direct::Close::Released
        }
    }

    fn unlink(&mut self, path: &PathBuf, _open_file: &File) -> io::Result<()> {
        // Borrow the still-open descriptor so the edited inode stays alive.
        rustix::fs::unlinkat(rustix::fs::CWD, path, rustix::fs::AtFlags::empty())
            .map_err(Into::into)
    }
}

/// The pathname of a failed direct edit and the observations made for that path.
#[derive(Debug)]
pub struct DirectEditError {
    /// The output path used for this invocation.
    pub path: PathBuf,
    /// The original cause and any cleanup result.
    pub cause: DirectEditCause,
}

impl fmt::Display for DirectEditError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use DirectEditCause::*;
        write!(f, "{}: ", quoted_path(&self.path))?;
        match &self.cause {
            BeforeEdit(e) => write!(f, "cannot prepare direct output: {e}"),
            Rejected(RejectedEntry::Nonregular) => f.write_str("output is not a regular file"),
            Rejected(RejectedEntry::MultipleLinks) => f.write_str("output must have one link"),
            MissingOrUnchanged => f.write_str("producer output is absent or unchanged"),
            ChangedBeforeOpen => f.write_str("output changed before it could be opened"),
            CloseFailed(e) => write!(f, "output close failed ({e})"),
            EditFailed { error, cleanup } => {
                write!(f, "output edit failed ({error}), ")?;
                match cleanup {
                    DirectCleanup::Absent => f.write_str("output path was absent"),
                    DirectCleanup::Skipped => {
                        f.write_str("cleanup skipped a different or unsuitable entry")
                    }
                    DirectCleanup::LookupFailed(e) => write!(f, "cleanup lookup failed: {e}"),
                    DirectCleanup::Unlinked => f.write_str("output path was unlinked"),
                    DirectCleanup::UnlinkFailed(e) => write!(f, "cleanup unlink failed: {e}"),
                }
            }
        }
    }
}

impl std::error::Error for DirectEditError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        use DirectEditCause::*;
        match &self.cause {
            BeforeEdit(e) | EditFailed { error: e, .. } | CloseFailed(e) => Some(e),
            _ => None,
        }
    }
}

pub(crate) fn edit_after(
    tool: &Tool,
    command: Command,
    path: PathBuf,
    editor: impl FnOnce(&mut Artifact<'_>) -> io::Result<()>,
) -> Result<DirectEditOutcome<RunReport>, DirectEditError> {
    let mut runner = tool;
    direct::produce(
        &mut DirectOutput,
        &mut runner,
        &mut RunCompletion,
        (command, None),
        &path,
        editor,
    )
    .map_err(|cause| DirectEditError { path, cause })
}

impl GeneratedFile {
    /// Record the initial state so an unchanged output can be recognized.
    ///
    /// # Errors
    ///
    /// Returns an error for an existing nonregular or multiply linked entry
    /// or a failed metadata lookup other than a missing path.
    pub fn new(path: PathBuf) -> Result<Self, DirectEditError> {
        match direct::observe(output_metadata(&path)) {
            Ok(before) => Ok(Self { path, before }),
            Err(cause) => Err(DirectEditError { path, cause }),
        }
    }

    /// Apply an in-place edit to the generated output.
    ///
    /// # Errors
    ///
    /// Returns an error if the output is absent, unchanged, unsuitable, or
    /// cannot be opened and verified. After an editor error, attempts to remove
    /// the output if the path still names the open regular file and it has one link.
    /// [`DirectEditCause::EditFailed`] retains the primary error and the cleanup
    /// observation. Close failure leaves the pathname in place. The editor may
    /// already have resized or written the opened inode. An unlink removes a name and existing
    /// handles can continue reading the inode. Keep its pathname binding stable
    /// between the cleanup lookup and unlink.
    ///
    /// # Panics
    ///
    /// An editor panic propagates. Unwinding drops the opened file descriptor.
    /// The output name and writes that the editor already performed remain.
    pub fn edit(
        self,
        update: impl FnOnce(&mut Artifact<'_>) -> io::Result<()>,
    ) -> Result<(), DirectEditError> {
        direct::edit(&mut DirectOutput, &self.path, self.before, update).map_err(|cause| {
            DirectEditError {
                path: self.path,
                cause,
            }
        })
    }

    /// Rewrite a fresh output if the editor returns replacement bytes.
    /// `Ok(None)` leaves the generated bytes unchanged.
    ///
    /// # Errors
    /// Returns errors from verifying or reading the output, the editor, or writing the replacement.
    /// A read or callback failure before any write also triggers the cleanup
    /// in [`Self::edit`]. A write failure may leave resized or partially written
    /// data visible through other handles.
    ///
    /// # Panics
    ///
    /// A rewrite callback panic propagates before the wrapper resizes or
    /// writes the output. The same unwind rules as [`Self::edit`] apply.
    pub fn rewrite_text(
        self,
        rewrite: impl FnOnce(&[u8]) -> io::Result<Option<Vec<u8>>>,
    ) -> Result<(), DirectEditError> {
        self.edit(|output| output.rewrite(rewrite))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::os::unix::fs::symlink;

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

    #[test]
    fn generated_editor_unwind_preserves_output_and_releases_descriptor()
    -> Result<(), Box<dyn std::error::Error>> {
        let directory = tempfile::tempdir()?;
        let output = directory.path().join("generated");
        let tracked = GeneratedFile::new(output.clone())?;
        fs::write(&output, b"original")?;
        let mut descriptor = None;
        let failure = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            tracked.edit(|artifact| {
                let Artifact::File(file) = artifact else {
                    unreachable!();
                };
                descriptor = Some(file.handle().as_raw_fd());
                artifact.write(1, b"XX")?;
                std::panic::panic_any("direct editor")
            })
        }));
        assert_eq!(failure.unwrap_err().downcast_ref(), Some(&"direct editor"));
        assert_eq!(fs::read(&output)?, b"oXXginal");
        let proc_path = format!("/proc/self/fd/{}", descriptor.unwrap());
        assert_ne!(
            fs::read_link(proc_path).ok(),
            Some(fs::canonicalize(&output)?)
        );

        let output = directory.path().join("snapshot");
        let tracked = GeneratedFile::new(output.clone())?;
        fs::write(&output, b"\xff\x00")?;
        let failure = std::panic::catch_unwind(|| {
            tracked.rewrite_text(|snapshot| {
                assert_eq!(snapshot, b"\xff\x00");
                std::panic::panic_any("byte editor")
            })
        });
        assert_eq!(failure.unwrap_err().downcast_ref(), Some(&"byte editor"));
        assert_eq!(fs::read(output)?, b"\xff\x00");
        Ok(())
    }

    #[test]
    fn generated_rewrite_cleans_up_on_editor_error() -> Result<(), Box<dyn std::error::Error>> {
        let directory = tempfile::tempdir()?;
        let output = directory.path().join("generated-\n");
        let tracked = GeneratedFile::new(output.clone())?;
        fs::write(&output, b"generated")?;

        let error = tracked.rewrite_text(|bytes| {
            assert_eq!(bytes, b"generated");
            Err(io::ErrorKind::InvalidData.into())
        });
        let error = error.unwrap_err();
        assert_eq!(error.path, output);
        assert!(error.to_string().starts_with(&format!("{output:?}: ")));
        assert!(
            matches!(error.cause, DirectEditCause::EditFailed { error, cleanup: DirectCleanup::Unlinked } if error.kind() == io::ErrorKind::InvalidData)
        );
        assert!(!output.exists());
        // NUL forces a lookup failure even on mounts that reject non-UTF-8 names.
        let invalid = directory
            .path()
            .join(OsStr::from_bytes(b"generated-\xff\0"));
        let diagnostic = GeneratedFile::new(invalid.clone()).err().unwrap();
        assert_eq!(diagnostic.path, invalid);
        assert!(
            diagnostic
                .to_string()
                .starts_with(&format!("{invalid:?}: "))
        );
        Ok(())
    }

    #[test]
    fn direct_lookup_rejects_an_embedded_nul() -> io::Result<()> {
        let directory = tempfile::tempdir()?;
        let regular = directory.path().join("out");
        fs::write(&regular, b"some data")?;
        let invalid = regular.with_file_name(OsStr::from_bytes(b"out\0other"));
        let Err(error) = GeneratedFile::new(invalid) else {
            panic!("accepted a NUL in the output path");
        };
        assert!(
            matches!(error.cause, DirectEditCause::BeforeEdit(e) if e.raw_os_error() == Some(libc::EINVAL))
        );
        assert_eq!(fs::read(regular)?, b"some data");
        Ok(())
    }

    #[test]
    fn direct_output_refuses_symlinks_and_hard_links() -> Result<(), Box<dyn std::error::Error>> {
        let directory = tempfile::tempdir()?;
        let target = directory.path().join("source");
        let output = directory.path().join("output");

        for symbolic in [true, false] {
            let tracked = GeneratedFile::new(output.clone())?;
            fs::write(&target, b"original")?;
            if symbolic {
                symlink(&target, &output)?;
            } else {
                fs::hard_link(&target, &output)?;
            }
            assert!(GeneratedFile::new(output.clone()).is_err());
            assert!(tracked.edit(|_| panic!("followed an alias")).is_err());
            assert!(output.symlink_metadata().is_ok());
            assert_eq!(fs::read(&target)?, b"original");
            fs::remove_file(&output)?;
        }

        symlink(target.join("absent"), &output)?;
        assert!(GeneratedFile::new(output).is_err());
        assert!(
            matches!(GeneratedFile::new(target.join("child")).err().unwrap().cause,
            DirectEditCause::BeforeEdit(e) if e.kind() == io::ErrorKind::NotADirectory)
        );
        Ok(())
    }

    #[test]
    fn failed_editor_preserves_a_rebound_or_newly_hardlinked_output()
    -> Result<(), Box<dyn std::error::Error>> {
        for replace_entry in [true, false] {
            let dir = tempfile::tempdir()?;
            let output = dir.path().join("output");
            let other = dir.path().join("other");
            let tracked = GeneratedFile::new(output.clone())?;
            fs::write(&output, b"produced")?;
            let error = tracked
                .edit(|_| {
                    if replace_entry {
                        fs::write(&other, b"replacement")?;
                        fs::rename(&other, &output)?;
                    } else {
                        fs::hard_link(&output, &other)?;
                    }
                    Err(io::Error::other("editor failed"))
                })
                .unwrap_err();
            assert!(
                matches!(error.cause, DirectEditCause::EditFailed { error, cleanup: DirectCleanup::Skipped } if error.to_string() == "editor failed")
            );
            if replace_entry {
                assert_eq!(fs::read(output)?, b"replacement");
            } else {
                assert_eq!(fs::read(&output)?, b"produced");
                assert!(same_file(&output.metadata()?, &other.metadata()?));
            }
        }
        Ok(())
    }

    #[test]
    fn cleanup_observes_the_name_independently_of_partial_inode_writes()
    -> Result<(), Box<dyn std::error::Error>> {
        for hide_parent in [false, true] {
            let dir = tempfile::tempdir()?;
            let parent = dir.path().join("parent");
            let renamed = dir.path().join("renamed");
            fs::create_dir(&parent)?;
            let output = parent.join("output");
            let tracked = GeneratedFile::new(output.clone())?;
            fs::write(&output, b"produced")?;
            let mut retained = File::open(&output)?;
            let result = tracked.edit(|file| {
                file.write(0, b"P")?;
                if hide_parent {
                    fs::rename(&parent, &renamed)?;
                    fs::write(&parent, b"not a directory")?;
                } else {
                    fs::remove_file(&output)?;
                }
                Err(io::Error::from_raw_os_error(libc::EIO))
            });
            let DirectEditCause::EditFailed { error, cleanup } = result.unwrap_err().cause else {
                panic!("expected a failed editor and a cleanup observation");
            };
            assert_eq!(error.raw_os_error(), Some(libc::EIO));
            if hide_parent {
                assert!(
                    matches!(cleanup, DirectCleanup::LookupFailed(e) if e.raw_os_error() == Some(libc::ENOTDIR))
                );
            } else {
                assert!(matches!(cleanup, DirectCleanup::Absent));
            }
            let mut bytes = Vec::new();
            retained.read_to_end(&mut bytes)?;
            assert_eq!(bytes, b"Produced");
        }
        Ok(())
    }

    #[test]
    fn changed_length_before_editor_leaves_direct_output_in_place() -> io::Result<()> {
        type Editor = fn(&mut Artifact<'_>) -> io::Result<()>;
        struct TruncatedAfterStat;

        impl direct::Output<PathBuf, File, Editor, io::Error> for TruncatedAfterStat {
            fn lookup(&mut self, path: &PathBuf) -> io::Result<Option<Entry>> {
                output_metadata(path)
            }

            fn open(&mut self, path: &PathBuf) -> io::Result<(File, Entry)> {
                let (file, entry) =
                    <DirectOutput as direct::Output<PathBuf, File, Editor, io::Error>>::open(
                        &mut DirectOutput,
                        path,
                    )?;
                file.set_len(1)?;
                Ok((file, entry))
            }

            fn update(
                &mut self,
                file: &File,
                size: u64,
                editor: Editor,
            ) -> io::Result<io::Result<()>> {
                direct::Output::update(&mut DirectOutput, file, size, editor)
            }

            fn close(&mut self, _: File) -> direct::Close<io::Error> {
                panic!("close after a successful edit")
            }

            fn unlink(&mut self, path: &PathBuf, _open_file: &File) -> io::Result<()> {
                fs::remove_file(path)
            }
        }

        let root = tempfile::tempdir()?;
        let path = root.path().join("output");
        fs::write(&path, b"produced")?;
        let result = direct::edit(&mut TruncatedAfterStat, &path, None, |_| {
            panic!("called editor after the file changed")
        });
        assert!(
            matches!(result, Err(DirectEditCause::BeforeEdit(error)) if error.to_string() == "the artifact length changed before editing")
        );
        assert_eq!(fs::read(path)?, b"p");
        Ok(())
    }

    #[test]
    fn direct_output_keeps_an_unchanged_file_and_removes_a_failed_edit()
    -> Result<(), Box<dyn std::error::Error>> {
        let directory = tempfile::tempdir()?;
        let output = directory.path().join("output");
        fs::write(&output, b"original")?;
        let tracked = GeneratedFile::new(output.clone())?;
        assert!(tracked.edit(|_| panic!("edited unchanged output")).is_err());
        assert_eq!(fs::read(&output)?, b"original");

        let tracked = GeneratedFile::new(output.clone())?;
        fs::write(&output, b"longer result")?;
        let error = tracked.edit(|file| {
            file.write(0, b"partial")?;
            Err(io::Error::other("edit failed"))
        });
        assert!(
            matches!(error.unwrap_err().cause, DirectEditCause::EditFailed { error, cleanup: DirectCleanup::Unlinked } if error.to_string() == "edit failed")
        );
        assert!(!output.exists());
        Ok(())
    }
}
