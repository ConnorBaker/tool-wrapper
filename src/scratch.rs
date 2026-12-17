//! Deterministic scratch paths and their process-scoped directory leases.

mod acquire;
mod cleanup;
mod cursor;
#[cfg(kani)]
#[path = "../proof/native_scratch_open.rs"]
mod native_scratch_open;
mod prepare;
mod stable_id;
pub use cleanup::ScratchRelease;
pub use prepare::ScratchFailure;
pub use stable_id::StableId;

use crate::diagnostic;
use crate::file_identity::FileIdentity;
use crate::files::{file_identity, quoted_path};
use rustix::fs::{CWD, Mode, OFlags, openat};
use rustix::io::retry_on_intr;
use std::ffi::OsStr;
use std::fs::{self, DirBuilder, File, OpenOptions};
use std::io;
use std::os::fd::AsFd;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf, absolute};

/// Acquisition failure with the attempted path and the original cause.
#[derive(Debug)]
pub struct ScratchAcquireError {
    /// Anchored path, or the supplied path if validation or anchoring failed.
    pub path: PathBuf,
    /// The domain rejection or original operating-system error.
    pub reason: ScratchFailure,
}

impl std::fmt::Display for ScratchAcquireError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "scratch directory {}: ", quoted_path(&self.path))?;
        match self.reason.presentation() {
            Ok(message) => f.write_str(message),
            Err(error) => std::fmt::Display::fmt(error, f),
        }
    }
}

impl std::error::Error for ScratchAcquireError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        self.reason.presentation().err().map(|error| error as _)
    }
}

/// A private scratch directory held open and locked for an invocation.
pub struct ScratchDirectory {
    path: PathBuf,
    lease: Option<File>,
}

fn open_directory(at: impl AsFd, path: &Path) -> io::Result<File> {
    let flags = OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC;
    Ok(retry_on_intr(|| openat(&at, path, flags, Mode::empty()))?.into())
}

impl ScratchDirectory {
    /// Acquire a scratch directory. Relative paths are anchored to the
    /// current working directory at acquisition.
    ///
    /// # Errors
    /// Returns the same acquisition errors as [`Self::acquire_with_marker`].
    pub fn acquire(path: PathBuf) -> Result<Self, ScratchAcquireError> {
        Self::acquire_bytes(path, acquire::default_marker())
    }

    /// Use the same marker as a previous implementation when migrating scratch directories.
    /// Keep path bindings stable during cleanup. Recursive removal can traverse
    /// mount points, so the directory should contain only scratch data.
    ///
    /// # Errors
    /// Rejects invalid marker names and directory entries, unsafe permissions, and unrecognized
    /// contents with a typed [`ScratchFailure`]. Filesystem failures retain their
    /// original [`io::Error`]. If clearing fails, some entries may already be gone.
    /// A newly created marker may remain if reading or validating its metadata fails.
    pub fn acquire_with_marker(path: PathBuf, marker: &str) -> Result<Self, ScratchAcquireError> {
        Self::acquire_bytes(path, marker.as_bytes())
    }

    fn acquire_bytes(path: PathBuf, marker: &[u8]) -> Result<Self, ScratchAcquireError> {
        let mut location = ScratchPath(path);
        let result = acquire::acquire(
            &mut location,
            rustix::process::geteuid().as_raw(),
            marker,
            #[cfg(verus_keep_ghost)]
            &mut vstd::prelude::verus_exec_expr!(vstd::prelude::Ghost(None)),
        );
        match acquire::located(location.0, result) {
            Ok((path, lease)) => Ok(Self {
                path,
                lease: Some(lease),
            }),
            Err((path, reason)) => Err(ScratchAcquireError { path, reason }),
        }
    }

    /// Return the anchored path to pass to the tool.
    #[must_use]
    pub fn path(&self) -> &Path {
        &self.path
    }

    /// Return the open directory lock that may be inherited by the tool.
    #[must_use]
    pub const fn lease(&self) -> Option<&File> {
        self.lease.as_ref()
    }

    /// Release this invocation's lease and report whether cleanup was possible.
    /// Keep path bindings stable during recursive removal, as on drop.
    #[must_use]
    pub fn release(mut self) -> ScratchRelease {
        let (_, report) = cleanup::release_owned(ScratchLease(&self.path), &mut self.lease);
        report.unwrap_or_else(|| {
            ScratchRelease::Unexamined(io::Error::other("missing scratch lease"))
        })
    }
}

impl Drop for ScratchDirectory {
    fn drop(&mut self) {
        let (_, report) = cleanup::release_owned(ScratchLease(&self.path), &mut self.lease);
        if let Some(error) = cleanup::removal_error(&report) {
            diagnostic::stderr(diagnostic::Line::Scratch(self.path.as_os_str(), error));
        }
    }
}

struct DirectoryEntries {
    entries: fs::ReadDir,
    directory: PathBuf,
}

impl prepare::Entries for DirectoryEntries {
    type Key = fs::DirEntry;
    type Error = io::Error;

    fn inspect(&mut self, marker: &[u8]) -> io::Result<Option<prepare::MarkerFile>> {
        cursor::inspect_marker(&self.directory, marker)
    }

    fn next(&mut self) -> prepare::NextEntry<fs::DirEntry, io::Error> {
        cursor::next(&mut self.entries)
    }

    fn is_directory(&mut self, entry: &fs::DirEntry) -> io::Result<bool> {
        Ok(entry.file_type()?.is_dir())
    }

    fn remove(&mut self, entry: fs::DirEntry, recursive: bool) -> io::Result<()> {
        let path = cursor::entry_path(&entry);
        if recursive {
            fs::remove_dir_all(path)
        } else {
            fs::remove_file(path)
        }
    }

    fn create(&mut self, marker: &[u8]) -> io::Result<prepare::MarkerFile> {
        let file = OpenOptions::new()
            .write(true)
            .mode(0o600)
            .create_new(true)
            .open(self.directory.join(OsStr::from_bytes(marker)))?;
        let metadata = file.metadata();
        drop(file);
        Ok(cursor::marker_file(metadata?))
    }
}

fn path_identity(path: &Path) -> io::Result<Option<FileIdentity>> {
    match fs::symlink_metadata(path) {
        Ok(info) => Ok(Some(file_identity(&info))),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e),
    }
}

struct ScratchPath(PathBuf);

const _: () = {
    assert!(rustix::io::Errno::EXIST.raw_os_error() == acquire::EEXIST);
    assert!(rustix::io::Errno::NOENT.raw_os_error() == acquire::ENOENT);
};

impl acquire::CandidateDirectory for ScratchPath {
    type Context = ();
    type Handle = File;
    type Error = io::Error;

    fn errno(error: &io::Error) -> Option<i32> {
        error.raw_os_error()
    }

    fn create(&mut self, (): ()) -> io::Result<()> {
        DirBuilder::new().mode(0o700).create(&self.0)
    }

    fn open(&mut self, (): ()) -> io::Result<File> {
        open_directory(CWD, &self.0)
    }
}

impl acquire::Acquire for ScratchPath {
    type Handle = File;
    type Error = io::Error;
    type Listing = DirectoryEntries;

    fn anchor(&mut self) -> Result<(), ScratchFailure> {
        let entry = acquire::directory_entry(self.0.as_os_str().as_bytes())
            .ok_or(ScratchFailure::InvalidDirectoryPath)?;
        self.0 = absolute(OsStr::from_bytes(entry))?;
        Ok(())
    }

    fn open(&mut self) -> io::Result<Option<File>> {
        acquire::open_candidate(self, ())
    }

    fn discard(&mut self, dir: File) {
        drop(dir);
    }

    fn metadata(&mut self, dir: &File) -> io::Result<acquire::Directory> {
        let info = dir.metadata()?;
        Ok(acquire::Directory {
            identity: file_identity(&info),
            uid: info.uid(),
            mode: info.mode(),
        })
    }

    fn lock(&mut self, dir: &File) -> io::Result<()> {
        dir.lock()
    }

    fn path_identity(&mut self) -> io::Result<Option<FileIdentity>> {
        path_identity(&self.0)
    }

    fn entries(&mut self, path: Vec<u8>, _: u32, _: &[u8]) -> io::Result<DirectoryEntries> {
        let (entries, directory) = cursor::open(path)?;
        Ok(DirectoryEntries { entries, directory })
    }

    fn finish_entries(&mut self, list: DirectoryEntries) {
        drop(list);
    }
}

struct ScratchLease<'a>(&'a Path);

impl cleanup::Release for ScratchLease<'_> {
    type Handle = File;
    type Error = io::Error;

    fn independent(&mut self, lease: &File) -> io::Result<File> {
        // The vendor or another invocation can still hold the original lease.
        open_directory(lease, Path::new("."))
    }

    fn relinquish(&mut self, lease: File) {
        drop(lease);
    }

    fn try_lock(&mut self, file: &File) -> io::Result<bool> {
        match file.try_lock() {
            Ok(()) => Ok(true),
            Err(fs::TryLockError::WouldBlock) => Ok(false),
            Err(fs::TryLockError::Error(e)) => Err(e),
        }
    }

    fn opened_identity(&mut self, file: &File) -> io::Result<FileIdentity> {
        Ok(file_identity(&file.metadata()?))
    }

    fn path_identity(&mut self, _: &File) -> io::Result<Option<FileIdentity>> {
        path_identity(self.0)
    }

    fn remove(self, _: &File) -> (Self, io::Result<()>) {
        let reply = fs::remove_dir_all(self.0);
        (self, reply)
    }

    fn retire(&mut self, file: File) {
        drop(file);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    type TestResult = Result<(), Box<dyn std::error::Error>>;

    #[test]
    fn acquisition_rechecks_permissions_after_the_blocking_lock() -> TestResult {
        use acquire::Acquire;
        use std::os::unix::fs::PermissionsExt;

        // The previous lessee changes the mode after the first fstat. All
        // filesystem observations and the lock itself use the native adapter.
        struct Handoff(ScratchPath);
        impl Acquire for Handoff {
            type Handle = File;
            type Error = io::Error;
            type Listing = DirectoryEntries;
            fn anchor(&mut self) -> Result<(), ScratchFailure> {
                self.0.anchor()
            }
            fn open(&mut self) -> io::Result<Option<File>> {
                self.0.open()
            }
            fn discard(&mut self, h: File) {
                self.0.discard(h);
            }
            fn metadata(&mut self, h: &File) -> io::Result<acquire::Directory> {
                self.0.metadata(h)
            }
            fn lock(&mut self, h: &File) -> io::Result<()> {
                h.set_permissions(fs::Permissions::from_mode(0o750))?;
                self.0.lock(h)
            }
            fn path_identity(&mut self) -> io::Result<Option<FileIdentity>> {
                self.0.path_identity()
            }
            fn entries(
                &mut self,
                path: Vec<u8>,
                owner: u32,
                marker: &[u8],
            ) -> io::Result<DirectoryEntries> {
                self.0.entries(path, owner, marker)
            }
            fn finish_entries(&mut self, list: DirectoryEntries) {
                self.0.finish_entries(list);
            }
        }
        let temp = tempfile::tempdir()?;
        let path = temp.path().join("work");
        fs::DirBuilder::new().mode(0o700).create(&path)?;
        fs::write(path.join("marker"), [])?;
        fs::write(path.join("keep"), b"untouched")?;
        let mut io = Handoff(ScratchPath(path.clone()));
        let result = acquire::acquire(&mut io, rustix::process::geteuid().as_raw(), b"marker");
        assert!(matches!(result, Err(ScratchFailure::UnsafeDirectory)));
        assert_eq!(fs::read(path.join("keep"))?, b"untouched");
        Ok(())
    }

    #[test]
    fn acquisition_samples_the_open_inode_and_does_not_follow_a_rebound_name() -> TestResult {
        use acquire::Acquire;

        let temp = tempfile::tempdir()?;
        let path = temp.path().join("work");
        let moved = temp.path().join("moved");
        let mut location = ScratchPath(path.clone());
        let file = location.open()?.expect("open creates the directory");
        let before = location.metadata(&file)?;
        location.lock(&file)?;
        fs::rename(&path, &moved)?;
        fs::create_dir(&path)?;
        assert_eq!(before.identity, location.metadata(&file)?.identity);
        assert_ne!(Some(before.identity), location.path_identity()?);
        fs::remove_dir(&path)?;
        std::os::unix::fs::symlink(&moved, &path)?;
        let binding = location.path_identity()?.expect("the symlink exists");
        assert_ne!(before.identity, binding);
        Ok(())
    }

    #[test]
    fn newly_created_marker_must_have_the_requested_owner() -> TestResult {
        let temp = tempfile::tempdir()?;
        let mut listing = DirectoryEntries {
            entries: fs::read_dir(temp.path())?,
            directory: temp.path().to_owned(),
        };
        let requested_owner = temp.path().metadata()?.uid() ^ 1;
        let result = prepare::prepare(&mut listing, b"marker", requested_owner);
        assert!(matches!(result, Err(ScratchFailure::InvalidMarker)));
        let created = temp.path().join("marker").metadata()?;
        assert_ne!(created.uid(), requested_owner);
        assert_eq!(created.len(), 0);
        Ok(())
    }

    #[test]
    fn marker_must_be_the_regular_entry_itself() -> TestResult {
        let temp = tempfile::tempdir()?;
        let work = temp.path().join("work");
        let target = temp.path().join("empty");
        let marker = work.join(OsStr::from_bytes(acquire::default_marker()));
        fs::DirBuilder::new().mode(0o700).create(&work)?;
        fs::write(&target, [])?;
        fs::write(work.join("keep"), b"untouched")?;
        std::os::unix::fs::symlink(&target, &marker)?;

        let error = ScratchDirectory::acquire(work.clone()).err().unwrap();
        assert!(matches!(error.reason, ScratchFailure::InvalidMarker));
        assert_eq!(fs::read_link(marker)?, target);
        assert_eq!(fs::read(work.join("keep"))?, b"untouched");
        Ok(())
    }

    #[test]
    fn invalid_marker_does_not_create_a_directory() -> TestResult {
        let temp = tempfile::tempdir()?;
        let path = temp.path().join("work");
        let error = ScratchDirectory::acquire_with_marker(PathBuf::new(), ".")
            .err()
            .unwrap();
        assert!(matches!(error.reason, ScratchFailure::InvalidMarkerName));
        assert!(error.path.as_os_str().is_empty());
        for marker in ["", ".", "..", "a/b", "a\0b"] {
            let error = ScratchDirectory::acquire_with_marker(path.clone(), marker)
                .err()
                .unwrap();
            assert!(matches!(error.reason, ScratchFailure::InvalidMarkerName));
            assert!(!path.exists());
        }
        Ok(())
    }

    #[test]
    fn acquisition_names_one_directory_entry() -> TestResult {
        let temp = tempfile::tempdir()?;
        let work = temp.path().join("work");
        for suffix in ["/.", "/..", "/.//"] {
            let spelling = PathBuf::from(format!("{}{suffix}", work.display()));
            let error = ScratchDirectory::acquire(spelling.clone()).err().unwrap();
            assert_eq!(
                error.path.as_os_str().as_bytes(),
                spelling.as_os_str().as_bytes()
            );
            assert!(matches!(error.reason, ScratchFailure::InvalidDirectoryPath));
            assert!(!work.exists());
        }
        let spelling = PathBuf::from(format!("{}//", work.display()));
        let lease = ScratchDirectory::acquire(spelling)?;
        assert_eq!(
            lease.path().as_os_str().as_bytes(),
            work.as_os_str().as_bytes()
        );
        Ok(())
    }

    #[test]
    fn acquisition_preserves_the_path_and_original_os_error() -> TestResult {
        let temp = tempfile::tempdir()?;
        let file = temp.path().join("ordinary-\"file\n");
        fs::write(&file, [])?;
        let path = file.join("work");
        let error = ScratchDirectory::acquire(path.clone()).err().unwrap();
        assert_eq!(error.path, path);
        assert!(
            matches!(&error.reason, ScratchFailure::Io(e) if e.raw_os_error() == Some(libc::ENOTDIR))
        );
        let cause = std::error::Error::source(&error)
            .unwrap()
            .downcast_ref::<io::Error>()
            .unwrap();
        let ScratchFailure::Io(original) = &error.reason else {
            panic!("expected an I/O failure");
        };
        assert!(std::ptr::eq(cause, original));
        assert_eq!(
            error.to_string(),
            format!("scratch directory {path:?}: {original}")
        );

        let path = temp.path().join("invalid\0name").join("work");
        let error = ScratchDirectory::acquire(path.clone()).err().unwrap();
        assert_eq!(error.path, path);
        assert!(matches!(&error.reason, ScratchFailure::Io(e)
                if e.kind() == io::ErrorKind::InvalidInput && e.raw_os_error().is_none()));
        assert!(!temp.path().join("invalid").exists());
        Ok(())
    }

    #[test]
    fn release_reports_a_retained_lock_and_preserves_its_contents() -> TestResult {
        let temp = tempfile::tempdir()?;
        let path = temp.path().join("work");
        let scratch = ScratchDirectory::acquire(path.clone())?;
        let other_holder = scratch.lease().unwrap().try_clone()?;
        fs::write(path.join("keep"), b"still in use")?;
        assert!(matches!(scratch.release(), ScratchRelease::InUse));
        assert_eq!(fs::read(path.join("keep"))?, b"still in use");
        drop(other_holder);
        Ok(())
    }

    #[test]
    fn cleanup_reopens_the_locked_inode_after_its_path_is_rebound() -> TestResult {
        use cleanup::Release;
        use rustix::io::{FdFlags, fcntl_getfd};

        let temp = tempfile::tempdir()?;
        let path = temp.path().join("work");
        fs::create_dir(&path)?;
        let original = File::open(&path)?;
        original.lock()?;
        let duplicate = original.try_clone()?;
        fs::rename(&path, temp.path().join("moved"))?;
        fs::create_dir(&path)?;

        let mut lease = ScratchLease(&path);
        let file = lease.independent(&original)?;
        let reopened = file_identity(&file.metadata()?);
        assert_eq!(reopened, file_identity(&original.metadata()?));
        assert_ne!(Some(reopened), path_identity(&path)?);
        assert!(fcntl_getfd(&file)?.contains(FdFlags::CLOEXEC));
        lease.relinquish(original);
        assert!(!lease.try_lock(&file)?);
        duplicate.unlock()?;
        assert!(lease.try_lock(&file)?);
        Ok(())
    }

    #[test]
    fn failed_reopen_consumes_the_owner_once() -> TestResult {
        let temp = tempfile::tempdir()?;
        let path = temp.path().join("ordinary");
        let mut original = Some(File::create(&path)?);
        let (lease, result) = cleanup::release_owned(ScratchLease(&path), &mut original);
        assert!(
            matches!(result, Some(ScratchRelease::Unexamined(e)) if e.raw_os_error() == Some(libc::ENOTDIR))
        );
        assert!(original.is_none());
        assert!(cleanup::release_owned(lease, &mut original).1.is_none());
        Ok(())
    }

    #[test]
    fn dropping_a_lease_preserves_a_replacement_directory() -> TestResult {
        let temp = tempfile::tempdir()?;
        let path = temp.path().join("work");
        let lease = ScratchDirectory::acquire(path.clone())?;
        fs::rename(&path, temp.path().join("original"))?;
        fs::create_dir(&path)?;
        fs::write(path.join("keep"), b"replacement")?;
        drop(lease);
        assert_eq!(fs::read(path.join("keep"))?, b"replacement");
        Ok(())
    }

    #[test]
    fn recovery_unlinks_symlinks_and_removes_subtrees() -> TestResult {
        let temp = tempfile::tempdir()?;
        let work = temp.path().join("work");
        DirBuilder::new().mode(0o700).create(&work)?;
        let outside = temp.path().join("keep");
        fs::create_dir(&outside)?;
        fs::write(outside.join("file"), b"outside")?;
        std::os::unix::fs::symlink(&outside, work.join("link"))?;
        let nested = work.join("ordinary");
        fs::create_dir(&nested)?;
        fs::write(nested.join("file"), b"scratch")?;
        // Some mounted filesystems reject non-UTF-8 names at creation.
        let arbitrary_name = work.join(OsStr::from_bytes(b"directory-\xff"));
        match fs::create_dir(&arbitrary_name) {
            Ok(()) => fs::write(arbitrary_name.join("file"), b"scratch")?,
            Err(e) if e.raw_os_error() == Some(libc::EILSEQ) => (),
            Err(e) => return Err(e.into()),
        }
        fs::write(work.join("marker"), [])?;
        let _lease = ScratchDirectory::acquire_with_marker(work.clone(), "marker")?;
        assert_eq!(fs::read_dir(&work)?.count(), 1);
        assert!(work.join("marker").is_file());
        assert_eq!(fs::read(outside.join("file"))?, b"outside");
        Ok(())
    }

    #[test]
    fn a_stale_lease_can_be_recovered_but_foreign_contents_are_preserved() -> TestResult {
        let temp = tempfile::tempdir()?;
        let path = temp.path().join("work");
        DirBuilder::new().mode(0o700).create(&path)?;
        let content = path.join("output");
        fs::write(&content, b"foreign")?;

        let err = ScratchDirectory::acquire(path.clone()).err().unwrap();
        assert!(matches!(err.reason, ScratchFailure::UnmarkedContents));
        assert_eq!(fs::read(&content)?, b"foreign");

        let marker = path.join(".tool-wrapper");
        fs::write(&marker, b"")?;
        let scratch = ScratchDirectory::acquire(path.clone())?;
        assert!(!content.exists());
        assert!(marker.is_file());
        drop(scratch);
        // Other tests may be spawning children when we drop the lease. Verify
        // recovery through acquisition, which checks for and waits on holders.
        assert_eq!(ScratchDirectory::acquire(path.clone())?.path(), path);
        Ok(())
    }
}

#[cfg(kani)]
pub(crate) fn runner_scratch(lease: File) -> ScratchDirectory {
    ScratchDirectory {
        path: PathBuf::new(),
        lease: Some(lease),
    }
}
