//! Deterministic scratch paths and their process-scoped directory leases.

use crate::files::{descriptor_path, quoted_path, same_file};
use rustix::fs::{CWD, Mode, OFlags, openat};
use rustix::io::retry_on_intr;
use std::fs::{self, DirBuilder, File, OpenOptions};
use std::io::{self, Write};
use std::os::fd::AsFd;
use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf, absolute};

/// A deterministic FNV-1a identifier for a sequence of NUL-free fields.
/// Fields containing NUL can be indistinguishable from multiple shorter fields.
pub struct StableId(u64);

impl StableId {
    /// Seed the identifier with its first field, usually a namespace prefix.
    #[must_use]
    pub fn new(prefix: &[u8]) -> Self {
        let mut id = Self(14_695_981_039_346_656_037);
        id.push(prefix);
        id
    }

    /// Add a field followed by its NUL delimiter.
    pub fn push(&mut self, bytes: &[u8]) {
        for byte in bytes.iter().copied().chain([0]) {
            self.0 = (self.0 ^ u64::from(byte)).wrapping_mul(1_099_511_628_211);
        }
    }

    /// Return the current identifier as 16 lowercase hexadecimal digits.
    #[must_use]
    pub fn finish(&self) -> String {
        format!("{:016x}", self.0)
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
    pub fn acquire(path: PathBuf) -> io::Result<Self> {
        Self::acquire_with_marker(path, ".tool-wrapper")
    }

    /// Use the same marker as a previous implementation when migrating scratch directories.
    ///
    /// # Errors
    /// Rejects invalid marker names, unsafe permissions, and unrecognized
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
        if Path::new(marker).file_name() != Some(marker.as_ref()) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "invalid marker name",
            ));
        }
        let uid = rustix::process::geteuid().as_raw();
        loop {
            match DirBuilder::new().mode(0o700).create(path) {
                Ok(()) => {}
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
                Err(error) => return Err(error),
            }
            let dir = match open_directory(CWD, path) {
                Ok(dir) => dir,
                Err(error) if error.kind() == io::ErrorKind::NotFound => continue,
                Err(error) => return Err(error),
            };
            let opened = dir.metadata()?;
            if opened.uid() != uid || opened.mode() & 0o777 != 0o700 {
                return Err(io::Error::new(
                    io::ErrorKind::PermissionDenied,
                    "not a private directory owned by the caller",
                ));
            }
            dir.lock()?;
            match fs::symlink_metadata(path) {
                Ok(current) if same_file(&current, &opened) => {
                    Self::prepare(&dir, uid, marker)?;
                    return Ok(dir);
                }
                Ok(_) => {}
                Err(error) if error.kind() == io::ErrorKind::NotFound => {}
                Err(error) => return Err(error),
            }
        }
    }

    fn prepare(dir: &File, uid: u32, marker: &str) -> io::Result<()> {
        let dir = PathBuf::from(descriptor_path(dir));
        let marker_path = dir.join(marker);
        let mut entries = fs::read_dir(dir)?;
        match marker_path.symlink_metadata() {
            Ok(info)
                if info.is_file() && info.uid() == uid && info.nlink() == 1 && info.len() == 0 =>
            {
                for entry in entries {
                    let entry = entry?;
                    if entry.file_name() != marker {
                        if entry.file_type()?.is_dir() {
                            fs::remove_dir_all(entry.path())?;
                        } else {
                            fs::remove_file(entry.path())?;
                        }
                    }
                }
            }
            Err(error) if error.kind() == io::ErrorKind::NotFound => {
                if entries.next().transpose()?.is_some() {
                    return Err(io::Error::other("contains files but has no scratch marker"));
                }
                OpenOptions::new()
                    .write(true)
                    .mode(0o600)
                    .create_new(true)
                    .open(marker_path)?;
            }
            Ok(_) => return Err(io::Error::other("invalid scratch marker")),
            Err(error) => return Err(error),
        }
        Ok(())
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
        // A fresh open holds an independent lock. The vendor process tree
        // or a later invocation may still hold the original lease.
        let cleanup = open_directory(&lease, Path::new("."));
        drop(lease);
        let Ok(cleanup) = cleanup else { return };
        if cleanup.try_lock().is_err() {
            return;
        }
        if let (Ok(opened), Ok(current)) = (cleanup.metadata(), fs::symlink_metadata(&self.path))
            && same_file(&opened, &current)
            && let Err(error) = fs::remove_dir_all(&self.path)
        {
            let _ = writeln!(
                io::stderr().lock(),
                "tool wrapper: cannot remove {}: {error}",
                quoted_path(&self.path)
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
