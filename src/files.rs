//! Stage inputs for child commands and inspect files for byte-preserving edits.

use crate::artifact::Artifact;
use crate::path_prefix_map::PathPrefixMap;
use rustix::fs::{MemfdFlags, Mode, OFlags};
use rustix::io::{FdFlags, fcntl_setfd, retry_on_intr};
use std::env;
use std::ffi::{CStr, OsStr, OsString};
use std::fmt;
use std::fs::{self, File, Metadata};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::os::fd::{AsRawFd, IntoRawFd};
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::{FileExt, MetadataExt};
use std::path::{Path, PathBuf};
use std::sync::Arc;

pub(crate) fn quoted_path(path: &Path) -> impl fmt::Display + '_ {
    // Keep quotes and escapes, including for paths with non-UTF-8 bytes.
    fmt::from_fn(move |f| fmt::Debug::fmt(path, f))
}

/// Return the procfs path for the open descriptor. It is valid while the
/// descriptor remains open in the process that resolves the path.
#[must_use]
pub fn descriptor_path(file: &File) -> String {
    format!("/proc/self/fd/{}", file.as_raw_fd())
}

/// Create an empty, seekable file with close-on-exec set. It can be passed
/// to `Command` as standard I/O without inheriting its original descriptor.
///
/// # Errors
/// Returns an error if the kernel cannot create the anonymous file.
pub fn anonymous_file(name: &CStr) -> io::Result<File> {
    Ok(File::from(rustix::fs::memfd_create(
        name,
        MemfdFlags::CLOEXEC,
    )?))
}

/// Create an anonymous input whose descriptor is inherited by all children
/// while the file is open. Use `InputFiles::stage` for command-scoped inheritance.
///
/// # Errors
/// Returns an error if creating the anonymous file or writing its contents fails.
pub fn anonymous_input(name: &CStr, contents: &[u8]) -> io::Result<File> {
    let mut file = File::from(rustix::fs::memfd_create(name, MemfdFlags::empty())?);
    file.write_all(contents)?;
    Ok(file)
}

/// Owns anonymous files named in arguments. Commands prepared by
/// `Tool::command` inherit them and keep their descriptor paths valid.
#[derive(Clone, Default)]
pub struct InputFiles(Vec<Arc<File>>);

impl InputFiles {
    /// Store the contents and return the inherited file's path as argument bytes.
    ///
    /// # Errors
    /// Returns an error if creating the file or writing its contents fails.
    pub fn stage(&mut self, name: &CStr, contents: &[u8]) -> io::Result<Vec<u8>> {
        let file = anonymous_file(name)?;
        file.write_all_at(contents, 0)?;
        Ok(self.register(file))
    }

    /// Reserve a path now and fill it through the returned handle before launch.
    /// Positioned writes leave the command's file offset at the beginning.
    ///
    /// # Errors
    /// Returns an error if creating the file or duplicating its descriptor fails.
    pub fn reserve(&mut self, name: &CStr) -> io::Result<(Vec<u8>, File)> {
        let file = anonymous_file(name)?;
        Ok((self.register(file.try_clone()?), file))
    }

    fn register(&mut self, file: File) -> Vec<u8> {
        let path = descriptor_path(&file).into_bytes();
        self.0.push(Arc::new(file));
        path
    }

    /// Read a regular input and stage the replacement returned by the editor.
    /// `Ok(None)` leaves the original argument in use.
    ///
    /// # Errors
    /// Returns errors from reading the input, editing its bytes, or staging the replacement.
    pub fn stage_rewrite(
        &mut self,
        name: &CStr,
        path: &OsStr,
        rewrite: impl FnOnce(&[u8]) -> io::Result<Option<Vec<u8>>>,
    ) -> io::Result<Option<Vec<u8>>> {
        let mut remaining = usize::MAX;
        let contents = read_regular(path, &mut remaining)?;
        rewrite(&contents)?
            .map(|contents| self.stage(name, &contents))
            .transpose()
    }

    pub(crate) const fn len(&self) -> usize {
        self.0.len()
    }

    pub(crate) fn truncate(&mut self, len: usize) {
        self.0.truncate(len);
    }

    pub(crate) fn set_flags(&self, flags: FdFlags) -> io::Result<()> {
        for file in &self.0 {
            fcntl_setfd(&**file, flags)?;
        }
        Ok(())
    }

    pub(crate) fn append(&mut self, mut other: Self) {
        self.0.append(&mut other.0);
    }
}

/// Return an absolute mapped path that names the current working directory.
#[must_use]
pub fn mapped_working_directory(paths: &PathPrefixMap) -> Option<PathBuf> {
    let cwd = env::current_dir().ok()?;
    let mapped = PathBuf::from(OsString::from_vec(paths.remap(cwd.as_os_str().as_bytes())?));
    if !mapped.is_absolute() {
        return None;
    }
    same_file(&fs::metadata(".").ok()?, &mapped.metadata().ok()?).then_some(mapped)
}

/// Compare the device and inode numbers reported by two metadata snapshots.
#[must_use]
pub fn same_file(a: &Metadata, b: &Metadata) -> bool {
    a.dev() == b.dev() && a.ino() == b.ino()
}

fn same_version(a: &Metadata, b: &Metadata) -> bool {
    same_file(a, b)
        && a.len() == b.len()
        && (a.mtime(), a.mtime_nsec(), a.ctime(), a.ctime_nsec())
            == (b.mtime(), b.mtime_nsec(), b.ctime(), b.ctime_nsec())
}

/// Check whether the existing path resolves to a nonregular entry.
/// A missing path or failed metadata lookup returns `false`.
#[must_use]
pub fn special_file(path: &Path) -> bool {
    fs::metadata(path).is_ok_and(|info| !info.is_file())
}

pub(crate) fn open_nonblocking(path: impl AsRef<Path>, flags: OFlags) -> io::Result<File> {
    let flags = flags | OFlags::NONBLOCK | OFlags::CLOEXEC;
    let fd = retry_on_intr(|| rustix::fs::open(path.as_ref(), flags, Mode::empty()))?;
    Ok(File::from(fd))
}

/// Open a regular input and return its descriptor and the metadata verified on it.
///
/// # Errors
/// Rejects nonregular inputs and returns errors from opening or inspecting the file.
pub fn open_regular(path: impl AsRef<Path>) -> io::Result<(File, Metadata)> {
    let path = path.as_ref();
    let not_regular = || {
        io::Error::other(format!(
            "input file {} is not a regular file",
            path.display()
        ))
    };
    // Avoid opening devices, which can have side effects even with O_NONBLOCK.
    if !fs::metadata(path)?.is_file() {
        return Err(not_regular());
    }
    let file = open_nonblocking(path, OFlags::RDONLY | OFlags::NOCTTY)?;
    let metadata = file.metadata()?;
    if !metadata.is_file() {
        return Err(not_regular());
    }
    Ok((file, metadata))
}

/// Read a regular tool input whose seekable length agrees with its bytes at EOF.
/// Charge the budget only after a complete, unambiguous read.
///
/// # Errors
/// Returns errors from opening, seeking, or reading. An input larger than the
/// remaining budget or with a length inconsistent with its contents is rejected.
pub fn read_regular(path: &OsStr, remaining: &mut usize) -> io::Result<Vec<u8>> {
    let (mut file, _) = open_regular(path)?;
    let length = file.seek(SeekFrom::End(0))?;
    if length > *remaining as u64 {
        return Err(io::Error::new(
            io::ErrorKind::FileTooLarge,
            "input exceeds the inspection size limit",
        ));
    }
    file.rewind()?;
    let mut bytes = Vec::new();
    // Length-based and streaming tools disagree on some generated regular files.
    file.take(length.saturating_add(1))
        .read_to_end(&mut bytes)?;
    if bytes.len() as u64 != length {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "input length differs from its contents",
        ));
    }
    *remaining -= bytes.len();
    Ok(bytes)
}

/// Observe a direct output path before a tool starts and edit the new version.
///
/// The final path component must be absent or a regular file with one link.
/// Keep the output path and its ancestors stable during editing and cleanup.
/// A relative path requires the working directory to stay the same.
pub struct GeneratedFile {
    path: PathBuf,
    before: Option<Metadata>,
}

fn output_metadata(path: &Path) -> io::Result<Option<Metadata>> {
    match path.symlink_metadata() {
        Ok(info) if !info.is_file() => Err(io::Error::other(format!(
            "{} is not a regular file",
            path.display()
        ))),
        Ok(info) if info.nlink() != 1 => Err(io::Error::other(format!(
            "{} has more than one link",
            path.display()
        ))),
        Ok(info) => Ok(Some(info)),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(error),
    }
}

impl GeneratedFile {
    /// Record the initial state so an unchanged output can be recognized.
    ///
    /// # Errors
    ///
    /// Returns an error for an existing nonregular or multiply linked entry
    /// or a failed metadata lookup other than a missing path.
    pub fn new(path: PathBuf) -> io::Result<Self> {
        let before = output_metadata(&path)?;
        Ok(Self { path, before })
    }

    /// Apply an in-place edit to the generated output.
    ///
    /// # Errors
    ///
    /// Returns an error if the output is absent, unchanged, unsuitable, or
    /// cannot be opened and verified. After an editor or close error, attempts
    /// to remove the output if the path still names the verified regular file
    /// and it has one link.
    pub fn edit(
        self,
        tool: &str,
        update: impl FnOnce(&mut Artifact<'_>) -> io::Result<()>,
    ) -> io::Result<()> {
        let path = &self.path;
        let after = output_metadata(path)?
            .filter(|info| {
                self.before
                    .as_ref()
                    .is_none_or(|before| !same_version(before, info))
            })
            .ok_or_else(|| io::Error::other(format!("{tool} didn't write {}", path.display())))?;
        let file = open_nonblocking(path, OFlags::RDWR | OFlags::NOFOLLOW | OFlags::NOCTTY)?;
        let info = file.metadata()?;
        if !info.is_file() || info.nlink() != 1 || !same_version(&after, &info) {
            return Err(io::Error::other(format!(
                "{} changed before it could be opened",
                quoted_path(path)
            )));
        }
        (|| {
            update(&mut Artifact::File {
                file: &file,
                size: info.len(),
            })?;
            // SAFETY: into_raw_fd consumes the sole owner, and Linux closes
            // the descriptor even if close reports EINTR.
            if unsafe { libc::close(file.into_raw_fd()) } < 0 {
                let error = io::Error::last_os_error();
                if error.kind() != io::ErrorKind::Interrupted {
                    return Err(error);
                }
            }
            Ok(())
        })()
        .inspect_err(|_| {
            if let Ok(Some(current)) = output_metadata(path)
                && same_file(&info, &current)
            {
                let _ = fs::remove_file(path);
            }
        })
    }

    /// Rewrite a fresh output if the editor returns replacement bytes.
    /// `Ok(None)` leaves the generated bytes unchanged.
    ///
    /// # Errors
    /// Returns errors from verifying or reading the output, the editor, or writing the replacement.
    /// See [`Self::edit`] for the cleanup behavior.
    pub fn rewrite_text(
        self,
        tool: &str,
        rewrite: impl FnOnce(&[u8]) -> io::Result<Option<Vec<u8>>>,
    ) -> io::Result<()> {
        self.edit(tool, |output| output.rewrite(rewrite))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::symlink;

    #[test]
    fn staged_rewrite_preserves_no_edits_and_propagates_errors() -> io::Result<()> {
        let directory = tempfile::tempdir()?;
        let path = directory.path().join("input");
        let path = path.as_os_str();
        let mut inputs = InputFiles::default();
        let name = c"staged-rewrite";

        let error = inputs.stage_rewrite(name, path, |_| panic!("edited missing input"));
        assert_eq!(error.unwrap_err().kind(), io::ErrorKind::NotFound);

        fs::write(path, b"input")?;
        assert!(inputs.stage_rewrite(name, path, |_| Ok(None))?.is_none());
        let error = inputs.stage_rewrite(name, path, |_| Err(io::ErrorKind::InvalidData.into()));
        assert_eq!(error.unwrap_err().kind(), io::ErrorKind::InvalidData);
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
    fn generated_rewrite_cleans_up_on_editor_error() -> io::Result<()> {
        let directory = tempfile::tempdir()?;
        let output = directory.path().join("output");
        let tracked = GeneratedFile::new(output.clone())?;
        fs::write(&output, b"generated")?;

        let error = tracked.rewrite_text("test", |bytes| {
            assert_eq!(bytes, b"generated");
            Err(io::ErrorKind::InvalidData.into())
        });
        assert_eq!(error.unwrap_err().kind(), io::ErrorKind::InvalidData);
        assert!(!output.exists());
        Ok(())
    }

    #[test]
    fn direct_output_refuses_symlinks_and_hard_links() -> io::Result<()> {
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
            assert!(
                tracked
                    .edit("test", |_| panic!("followed an alias"))
                    .is_err()
            );
            assert!(output.symlink_metadata().is_ok());
            assert_eq!(fs::read(&target)?, b"original");
            fs::remove_file(&output)?;
        }

        symlink(target.join("absent"), &output)?;
        assert!(GeneratedFile::new(output).is_err());
        assert_eq!(
            GeneratedFile::new(target.join("child"))
                .err()
                .unwrap()
                .kind(),
            io::ErrorKind::NotADirectory,
        );
        Ok(())
    }

    #[test]
    fn direct_output_keeps_an_unchanged_file_and_removes_a_failed_edit() -> io::Result<()> {
        let directory = tempfile::tempdir()?;
        let output = directory.path().join("output");
        fs::write(&output, b"original")?;
        let tracked = GeneratedFile::new(output.clone())?;
        assert!(
            tracked
                .edit("test", |_| panic!("edited unchanged output"))
                .is_err()
        );
        assert_eq!(fs::read(&output)?, b"original");

        let tracked = GeneratedFile::new(output.clone())?;
        fs::write(&output, b"longer result")?;
        let error = tracked.edit("test", |file| {
            file.write(0, b"partial")?;
            Err(io::Error::other("edit failed"))
        });
        assert_eq!(error.unwrap_err().to_string(), "edit failed");
        assert!(!output.exists());
        Ok(())
    }
}
