//! Deterministic scratch paths and their process-scoped directory leases.

mod acquire;
mod cleanup;
mod prepare;
mod stable_id;
pub use stable_id::StableId;

use crate::file_identity::FileIdentity;
use crate::files::{descriptor_path, file_identity, quoted_path};
use rustix::fs::{CWD, Mode, OFlags, openat};
use rustix::io::retry_on_intr;
use std::ffi::OsStr;
use std::fs::{self, DirBuilder, File, OpenOptions};
use std::io::{self, Write};
use std::os::fd::AsFd;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf, absolute};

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
    pub fn acquire(path: PathBuf) -> io::Result<Self> {
        Self::acquire_with_marker(path, ".tool-wrapper")
    }

    /// Use the same marker as a previous implementation when migrating scratch directories.
    /// Keep path bindings stable during cleanup. Recursive removal can traverse
    /// mount points, so the directory should contain only scratch data.
    ///
    /// # Errors
    /// Rejects invalid marker names (including NUL bytes), unsafe permissions, and unrecognized
    /// contents. Returns errors from resolving, creating, locking, or clearing the directory.
    pub fn acquire_with_marker(path: PathBuf, marker: &str) -> io::Result<Self> {
        let path = absolute(path)?;
        let lease = Self::lock(&path, marker).map_err(|error| {
            io::Error::new(
                error.kind(),
                format!("scratch directory {}: {error}", path.display()),
            )
        })?;
        Ok(Self {
            path,
            lease: Some(lease),
        })
    }

    fn lock(path: &Path, marker: &str) -> io::Result<File> {
        acquire::acquire(
            &mut ScratchPath { path },
            rustix::process::geteuid().as_raw(),
            marker.as_bytes(),
            #[cfg(verus_keep_ghost)]
            &mut vstd::prelude::verus_exec_expr!(vstd::prelude::Ghost(None)),
        )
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
}

impl Drop for ScratchDirectory {
    fn drop(&mut self) {
        let Some(lease) = self.lease.take() else {
            return;
        };
        if let Some((_directory, Err(error))) =
            cleanup::release(&mut ScratchLease(&self.path), lease)
        {
            let _ = writeln!(
                io::stderr().lock(),
                "tool wrapper: cannot remove {}: {error}",
                quoted_path(&self.path)
            );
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

    fn inspect(&self, marker: &[u8]) -> io::Result<Option<prepare::MarkerFile>> {
        match self
            .directory
            .join(OsStr::from_bytes(marker))
            .symlink_metadata()
        {
            Ok(info) => Ok(Some(prepare::MarkerFile {
                regular: info.is_file(),
                uid: info.uid(),
                links: info.nlink(),
                size: info.len(),
            })),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(e),
        }
    }

    fn next(&mut self) -> prepare::NextEntry<fs::DirEntry, io::Error> {
        Ok(self.entries.next().transpose()?.map(|entry| {
            let name = entry.file_name().into_vec();
            (entry, name)
        }))
    }

    fn is_directory(&self, entry: &fs::DirEntry) -> io::Result<bool> {
        Ok(entry.file_type()?.is_dir())
    }

    fn remove_tree(&mut self, entry: fs::DirEntry) -> io::Result<()> {
        fs::remove_dir_all(entry.path())
    }

    fn unlink(&mut self, entry: fs::DirEntry) -> io::Result<()> {
        fs::remove_file(entry.path())
    }

    fn create(&mut self, marker: &[u8]) -> io::Result<()> {
        OpenOptions::new()
            .write(true)
            .mode(0o600)
            .create_new(true)
            .open(self.directory.join(OsStr::from_bytes(marker)))?;
        Ok(())
    }

    fn unmarked(&self) -> io::Error {
        io::Error::other("contains files but has no scratch marker")
    }

    fn invalid(&self) -> io::Error {
        io::Error::other("invalid scratch marker")
    }
}

struct ScratchPath<'a> {
    path: &'a Path,
}

impl acquire::Acquire for ScratchPath<'_> {
    type Handle = File;
    type Error = io::Error;
    type Listing = DirectoryEntries;

    fn open(&mut self) -> io::Result<Option<File>> {
        match DirBuilder::new().mode(0o700).create(self.path) {
            Ok(()) => {}
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
            Err(e) => return Err(e),
        }
        match open_directory(CWD, self.path) {
            Ok(dir) => Ok(Some(dir)),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(e),
        }
    }

    fn metadata(&self, dir: &File) -> io::Result<acquire::Directory> {
        let info = dir.metadata()?;
        Ok(acquire::Directory {
            identity: file_identity(&info),
            uid: info.uid(),
            mode: info.mode(),
        })
    }

    fn denied(&self) -> io::Error {
        io::Error::new(
            io::ErrorKind::PermissionDenied,
            "not a private directory owned by the caller",
        )
    }

    fn lock(&mut self, dir: &File) -> io::Result<()> {
        dir.lock()
    }

    fn path_identity(&self) -> io::Result<Option<FileIdentity>> {
        match fs::symlink_metadata(self.path) {
            Ok(info) => Ok(Some(file_identity(&info))),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(e),
        }
    }

    fn invalid_marker(&self) -> io::Error {
        io::Error::new(io::ErrorKind::InvalidInput, "invalid marker name")
    }

    fn entries(&self, dir: &File, _: u32, _: &[u8]) -> io::Result<DirectoryEntries> {
        // Anchor both the listing and marker lookup to the still-locked descriptor.
        let directory = PathBuf::from(descriptor_path(dir));
        Ok(DirectoryEntries {
            entries: fs::read_dir(&directory)?,
            directory,
        })
    }
}

struct ScratchLease<'a>(&'a Path);

impl<'a> cleanup::Reopen for ScratchLease<'a> {
    type Lease = File;
    type Directory = LockedDirectory<'a>;

    fn independent(&mut self, lease: &File) -> Option<LockedDirectory<'a>> {
        // The vendor or another invocation can still hold the original lease.
        let file = open_directory(lease, Path::new(".")).ok()?;
        Some(LockedDirectory { file, path: self.0 })
    }

    fn relinquish(&mut self, lease: File) {
        drop(lease);
    }
}

struct LockedDirectory<'a> {
    file: File,
    path: &'a Path,
}

impl cleanup::Cleanup for LockedDirectory<'_> {
    type Error = io::Error;

    fn try_lock(&mut self) -> bool {
        self.file.try_lock().is_ok()
    }

    fn opened_identity(&mut self) -> Option<FileIdentity> {
        Some(file_identity(&self.file.metadata().ok()?))
    }

    fn path_identity(&mut self) -> Option<FileIdentity> {
        Some(file_identity(&fs::symlink_metadata(self.path).ok()?))
    }

    fn remove(&mut self) -> io::Result<()> {
        fs::remove_dir_all(self.path)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn invalid_marker_does_not_create_a_directory() -> io::Result<()> {
        let temp = tempfile::tempdir()?;
        let path = temp.path().join("work");
        for marker in ["", ".", "..", "a/b", "a\0b"] {
            let error = ScratchDirectory::acquire_with_marker(path.clone(), marker)
                .err()
                .unwrap();
            assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
            assert!(!path.exists());
        }
        Ok(())
    }

    #[test]
    fn dropping_a_lease_preserves_a_replacement_directory() -> io::Result<()> {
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
    fn recovery_unlinks_symlinks_and_removes_subtrees() -> io::Result<()> {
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
            Err(e) => return Err(e),
        }
        fs::write(work.join("marker"), [])?;
        let _lease = ScratchDirectory::acquire_with_marker(work.clone(), "marker")?;
        assert_eq!(fs::read_dir(&work)?.count(), 1);
        assert!(work.join("marker").is_file());
        assert_eq!(fs::read(outside.join("file"))?, b"outside");
        Ok(())
    }

    #[test]
    fn a_stale_lease_can_be_recovered_but_foreign_contents_are_preserved() -> io::Result<()> {
        let temp = tempfile::tempdir()?;
        let path = temp.path().join("work");
        DirBuilder::new().mode(0o700).create(&path)?;
        let content = path.join("output");
        fs::write(&content, b"foreign")?;

        let err = ScratchDirectory::acquire(path.clone()).err().unwrap();
        assert!(err.to_string().contains("has no scratch marker"));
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
