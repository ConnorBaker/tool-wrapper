//! Track and edit the fresh output of a producer.

use super::{DirectCleanup, DirectEditCause, DirectEditOutcome, RejectedEntry, direct};
use crate::artifact::{Artifact, Editor, edit_checked};
use crate::file_identity::{Entry, StatusSource, Version, same_identity, status};
use crate::installed_open::{close_output, open_generated, retire_file, unlink_file};
use crate::process::{RunReport, run_command};
use std::ffi::OsString;
use std::fmt;
use std::fs::File;
use std::io::{self, Error as FileError};
use std::mem::drop as discard_editor;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::path::{Path, PathBuf};
use std::process::Command;

#[path = "edit.rs"]
mod edit;
pub use edit::{DirectEditError, GeneratedFile};

pub(super) fn output_metadata(path: &Path) -> io::Result<Option<Entry>> {
    match status(StatusSource::Path(None, path.as_os_str().as_bytes(), false)) {
        Ok(entry) => Ok(Some(entry)),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(error),
    }
}

// The edited inode must stay alive through the unlink.
pub(super) fn unlink_output(path: &Path, _file: &File) -> io::Result<()> {
    unlink_file(path.as_os_str().as_bytes())
}

impl fmt::Display for DirectEditError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use DirectEditCause::*;
        write!(f, "{:?}: ", self.path)?;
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
        self.primary()
            .map(|error| error as &(dyn std::error::Error + 'static))
    }
}

/// Edit a freshly generated output after a successful run. Relative
/// paths are interpreted in the command's working directory.
///
/// # Errors
///
/// The output must satisfy [`GeneratedFile`]'s path and file requirements.
/// A filesystem or editor failure returns [`DirectEditError`].
/// If the command or signal restoration prevents editing, [`DirectEditOutcome::ProducerReturned`]
/// retains the complete [`RunReport`]. A CLI can call `report.into_cli_status()`.
/// Any output written by a skipped producer remains at its path.
pub fn edit_output(
    command: Command,
    output: PathBuf,
    edit: impl FnOnce(&mut Artifact<'_>) -> io::Result<()>,
) -> Result<DirectEditOutcome<RunReport>, DirectEditError> {
    let cwd = command
        .get_current_dir()
        .map(|dir| dir.as_os_str().as_bytes());
    let path = PathBuf::from(OsString::from_vec(crate::unix_path::output_path(
        cwd,
        output.into_os_string().into_vec(),
    )));
    let file = GeneratedFile::new(path)?;
    let report = run_command(command, None);
    edit::edit_produced(file, report, edit)
}

impl GeneratedFile {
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
        edit::edit_fresh(self, update)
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
    use crate::files::same_file;
    use std::ffi::OsStr;
    use std::fs;
    use std::io::Read;
    use std::os::fd::AsRawFd;
    use std::os::unix::{ffi::OsStrExt, fs::symlink};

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
                descriptor = Some(file.file.as_raw_fd());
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
        check_truncation(8)?;
        // After truncation to one byte, only the high bits distinguish the lengths.
        check_truncation((1_u64 << 32) + 1)
    }

    fn check_truncation(initial: u64) -> io::Result<()> {
        use std::cell::Cell;

        struct Capture<'a> {
            output: PathBuf,
            descriptor: PathBuf,
            retired: &'a Cell<bool>,
        }

        impl Drop for Capture<'_> {
            fn drop(&mut self) {
                assert_eq!(fs::read_link(&self.descriptor).unwrap(), self.output);
                self.retired.set(true);
            }
        }

        let root = tempfile::tempdir()?;
        let path = root.path().join("output");
        fs::write(&path, b"produced")?;
        File::options().write(true).open(&path)?.set_len(initial)?;
        let retired = Cell::new(false);
        use std::os::fd::AsRawFd;
        let (file, entry) = open_generated(&path)?;
        file.set_len(1)?;
        let capture = Capture {
            descriptor: format!("/proc/self/fd/{}", file.as_raw_fd()).into(),
            output: path.clone(),
            retired: &retired,
        };
        let result = edit::edit_opened(&path, file, entry, move |_: &mut Artifact<'_>| {
            drop(capture);
            panic!("called editor after the file changed")
        });
        assert!(
            matches!(result, Err(DirectEditCause::BeforeEdit(error)) if error.to_string() == "the artifact length changed before editing")
        );
        assert!(retired.get());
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
