//! Publish a newly generated artifact through a same-filesystem rename.

use crate::artifact::Artifact;
use crate::file_identity::{Entry, StatusSource, status};
use crate::files::{OpenMode, open_file, retire_file, sync_file};
use crate::process::{RunReport, Tool, completion};
use crate::scratch::ScratchDirectory;
use rustix::fs::{CWD, RenameFlags, renameat, renameat_with};
use std::ffi::{OsStr, OsString};
use std::fs::{File, Permissions};
use std::io;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf, absolute};
use std::process::Command;
use tempfile::{Builder, TempDir};

mod publication;
mod reservation;
use publication::{Lookup, PublicationError, PublicationPath};
pub use publication::{PublicationOperation, StagingCleanup, UnpublishedCause};
/// `PublishedDurably` means both syncs and the installation succeeded.
/// `ProducerReturned(report)` carries the original [`RunReport`] when the producer skipped publication.
pub type PublishOutcome = publication::PublishOutcome<RunReport>;

/// `NotPublished(cause)` means the invocation stopped before rename. An I/O
/// cause identifies the failed operation and preserves its original error.
/// `PublicationUnknown(error)` preserves a failed rename's error. A remote server may have installed the file.
/// `PublishedDurabilityUnknown(error)` preserves the directory-sync error after successful rename.
pub type PublishError = PublicationError<io::Error>;

/// The publication outcome and the independent result of removing its staging directory.
pub type PublishReport<T> = publication::PublicationReport<T, io::Error>;

/// A private path for a producer that writes a fresh, single-file output.
///
/// Reservation records whether the destination exists. Keep its parent directory
/// and the staged pathname binding stable during the operation. The staged
/// path has the requested basename in a new sibling directory. Tools can
/// record that directory in outputs.
pub struct PendingOutput(reservation::Reserved<PathBuf, TempDir>);

impl PendingOutput {
    /// Reserve a private sibling directory and return a fresh output path within it.
    ///
    /// # Errors
    /// Rejects invalid paths and existing nonregular destinations. A trailing
    /// slash or a final `.` or `..` component denotes a directory. Returns errors
    /// from resolving the working directory, inspecting the destination, or creating the directory.
    pub fn new(destination: &Path) -> Result<Self, PublishError> {
        reservation::reserve(&mut Filesystem, destination.as_os_str().as_bytes()).map(Self)
    }

    /// Pass this path to the producer in place of the destination.
    #[must_use]
    pub fn path(&self) -> &Path {
        self.0.staged.path()
    }

    /// Edit, sync, and rename the produced file. The producer must finish its
    /// writes, report write errors, and release the contents for exclusive
    /// editing before publication. Readers see a complete file at
    /// the destination. If reservation observed an absent destination, Linux
    /// publishes with `RENAME_NOREPLACE`. If it observed a regular file,
    /// successful publishers replace the destination in rename order.
    /// Success requires syncing both the edited file and the destination directory.
    /// The report includes the result of removing the temporary staging directory.
    ///
    /// Rejects a staged entry that is nonregular, multiply linked, or changed
    /// before publication. Editing, syncing the staged file, or opening the
    /// destination directory for reading can fail before the rename.
    /// Creating a destination that another writer has already published returns
    /// [`UnpublishedCause::DestinationExists`] if the final check observes it.
    /// A destination-directory sync error is returned after a successful rename.
    /// The new entry is visible and its crash durability is uncertain.
    /// Any rename syscall error, including a racing create-only collision, yields
    /// `PublishError::PublicationUnknown` with its original error. A remote
    /// filesystem can install the file and then report failure.
    ///
    /// # Panics
    ///
    /// An editor panic propagates before sync or installation. Unwinding
    /// drops the staged file descriptor and attempts to remove the staging
    /// directory. Writes already performed by the editor can remain visible
    /// through other open handles.
    pub fn publish(
        self,
        edit: impl FnOnce(&mut Artifact<'_>) -> io::Result<()>,
    ) -> PublishReport<()> {
        let outcome = self.0.publish(&mut Filesystem, edit);
        publication::remove_attempt(outcome, close_stage(self.0._directory))
    }
}

struct Filesystem;

pub(crate) fn produce(
    mut tool: &Tool,
    destination: &Path,
    command: impl FnOnce(&Path) -> io::Result<Command>,
    edit: impl FnOnce(&mut Artifact<'_>) -> io::Result<()>,
) -> PublishReport<PublishOutcome> {
    reservation::produce(
        &mut Filesystem,
        &mut Filesystem,
        &mut tool,
        &mut OutputCompletion,
        destination.as_os_str().as_bytes(),
        |staged: &PathBuf| command(staged),
        None,
        edit,
    )
}

struct OutputCompletion;

fn close_stage(directory: TempDir) -> io::Result<()> {
    directory.close()
}

impl<C> completion::Resources<(reservation::Reserved<PathBuf, TempDir>, C)> for OutputCompletion {
    type Scratch = Option<ScratchDirectory>;
    type Error = io::Error;
    type Discarded = io::Result<()>;

    fn release_scratch(&mut self, scratch: Self::Scratch) {
        drop(scratch);
    }

    fn discard(
        &mut self,
        (reserved, editor): (reservation::Reserved<PathBuf, TempDir>, C),
    ) -> Self::Discarded {
        let reply = close_stage(reserved._directory);
        drop(editor);
        reply
    }
}

impl<C> reservation::Retire<PathBuf, TempDir, C, io::Error> for OutputCompletion {
    fn retire(&mut self, directory: TempDir) -> io::Result<()> {
        close_stage(directory)
    }
}

fn lookup<T>(result: io::Result<T>) -> Lookup<T, io::Error> {
    match result {
        Ok(value) => Lookup::Present(value),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Lookup::Missing(e),
        Err(e) => Lookup::Failed(e),
    }
}

impl std::fmt::Display for PublishError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        use UnpublishedCause::*;
        match self {
            Self::NotPublished(cause) => {
                f.write_str("output not published: ")?;
                match cause {
                    Io(operation, e) => write!(f, "{operation}: {e}"),
                    InvalidPath => f.write_str("invalid output path"),
                    InvalidStaged => f.write_str("expected a new regular output file"),
                    ChangedStaged => f.write_str("staged output changed before publication"),
                    InvalidDestination => f.write_str("output path must name a regular file"),
                    DestinationExists => f.write_str("destination already exists"),
                }
            }
            Self::PublicationUnknown(e) => write!(f, "output publication unknown: {e}"),
            Self::PublishedDurabilityUnknown(e) => {
                write!(f, "output published, durability unknown: {e}")
            }
        }
    }
}

impl std::fmt::Display for PublicationOperation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        use PublicationOperation::*;
        f.write_str(match self {
            ResolveDestination => "resolve destination",
            InspectDestination => "inspect destination",
            CreateStagingDirectory => "create staging directory",
            BuildProducerCommand => "build producer command",
            OpenStagedFile => "open staged file",
            InspectStagedFile => "inspect staged file",
            PrepareArtifact => "prepare staged artifact",
            EditArtifact => "edit staged artifact",
            SyncStagedFile => "sync staged file",
            RecheckStagedFile => "recheck staged file",
            OpenDestinationDirectory => "open destination directory",
            RecheckDestination => "recheck destination",
        })
    }
}

impl std::error::Error for PublishError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::NotPublished(UnpublishedCause::Io(_, e))
            | Self::PublicationUnknown(e)
            | Self::PublishedDurabilityUnknown(e) => Some(e),
            Self::NotPublished(_) => None,
        }
    }
}

impl PublicationPath for PathBuf {
    fn as_bytes(&self) -> &[u8] {
        self.as_os_str().as_bytes()
    }

    fn split(&self) -> Option<(&[u8], &[u8])> {
        Some((
            self.parent()?.as_os_str().as_bytes(),
            self.file_name()?.as_bytes(),
        ))
    }
}

impl reservation::Reservation for Filesystem {
    type Path = PathBuf;
    type Directory = TempDir;
    type Error = io::Error;

    fn resolve(&mut self, input: &[u8]) -> io::Result<PathBuf> {
        absolute(OsStr::from_bytes(input))
    }

    fn lookup(&mut self, path: &PathBuf) -> Lookup<bool, io::Error> {
        lookup(
            status(StatusSource::Path(None, path.as_os_str().as_bytes(), false))
                .map(Entry::is_regular),
        )
    }

    fn create(&mut self, parent: &[u8], stem: &[u8], mode: u32) -> io::Result<TempDir> {
        Builder::new()
            .prefix(OsStr::from_bytes(stem))
            .permissions(Permissions::from_mode(mode))
            .tempdir_in(OsStr::from_bytes(parent))
    }

    fn directory_path(directory: &TempDir) -> &[u8] {
        directory.path().as_os_str().as_bytes()
    }

    fn from_bytes(bytes: Vec<u8>) -> PathBuf {
        PathBuf::from(OsString::from_vec(bytes))
    }
}

impl<Editor: FnOnce(&mut Artifact<'_>) -> io::Result<()>>
    publication::Publication<PathBuf, File, Editor, io::Error> for Filesystem
{
    fn open(&mut self, path: &PathBuf) -> io::Result<File> {
        open_file(path, OpenMode::Generated)
    }

    fn retire(&mut self, file: File) {
        retire_file(file);
    }

    fn stat(&mut self, file: &File) -> io::Result<Entry> {
        status(StatusSource::Descriptor(file))
    }

    fn edit(&mut self, file: &File, size: u64, edit: Editor) -> io::Result<io::Result<()>> {
        Artifact::edit_checked(file, size, edit)
    }

    fn sync(&mut self, file: &File) -> io::Result<()> {
        sync_file(file)
    }

    fn lookup(&mut self, path: &PathBuf) -> Lookup<Entry, io::Error> {
        lookup(status(StatusSource::Path(
            None,
            path.as_os_str().as_bytes(),
            false,
        )))
    }

    fn parent(&mut self, directory: &[u8]) -> io::Result<File> {
        open_file(Path::new(OsStr::from_bytes(directory)), OpenMode::Directory)
    }

    fn destination(&mut self, parent: &File, name: &[u8]) -> Lookup<bool, io::Error> {
        lookup(status(StatusSource::Path(Some(parent), name, false)).map(Entry::is_regular))
    }

    fn rename(
        &mut self,
        from: &PathBuf,
        parent: &File,
        name: &[u8],
        exclusive: bool,
    ) -> io::Result<()> {
        let name = OsStr::from_bytes(name);
        if exclusive {
            renameat_with(CWD, from, parent, name, RenameFlags::NOREPLACE)
        } else {
            renameat(CWD, from, parent, name)
        }
        .map_err(io::Error::from)
    }
}

#[cfg(test)]
mod tests;

#[cfg(kani)]
#[path = "../proof/native_publication.rs"]
mod native_publication;

#[cfg(kani)]
#[doc(hidden)]
pub use native_publication::check_sync as check_publication_sync;
