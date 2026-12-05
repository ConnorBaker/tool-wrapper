//! Publish a newly generated artifact through a same-filesystem rename.

use crate::artifact::Artifact;
use crate::files::{file_identity, open_nonblocking};
use crate::process::{RunCompletion, RunReport, Tool};
use rustix::fs::{AtFlags, CWD, FileType, OFlags, RenameFlags, renameat, renameat_with, statat};
use std::ffi::{OsStr, OsString};
use std::fs::{File, Metadata, Permissions};
use std::io;
use std::os::fd::AsFd;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf, absolute};
use std::process::Command;
use tempfile::{Builder, TempDir};

mod publication;
mod reservation;
use publication::{Entry, Lookup, PublicationError, RenameMode};
pub use publication::{PublicationOperation, UnpublishedCause};
/// `PublishedDurably` means both syncs and the installation succeeded.
/// `ProducerReturned(report)` carries the original [`RunReport`] when the producer skipped publication.
pub type PublishOutcome = publication::PublishOutcome<RunReport>;

/// `NotPublished(cause)` means the invocation stopped before rename. An I/O
/// cause identifies the failed operation and preserves its original error.
/// `PublicationUnknown(error)` preserves a failed rename's error. A remote server may have installed the file.
/// `PublishedDurabilityUnknown(error)` preserves the directory-sync error after successful rename.
pub type PublishError = PublicationError<io::Error>;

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
    /// Rejects invalid paths and existing nonregular destinations. Returns errors
    /// from resolving the working directory, inspecting the destination, or creating the directory.
    pub fn new(destination: &Path) -> Result<Self, PublishError> {
        reservation::reserve(&mut Filesystem, destination.as_os_str().as_bytes()).map(Self)
    }

    /// Pass this path to the producer in place of the destination.
    #[must_use]
    pub fn path(&self) -> &Path {
        &self.0.staged
    }

    /// Edit, sync, and rename the produced file. The producer must finish its
    /// writes, report write errors, and release the contents for exclusive
    /// editing before publication. Readers see a complete file at
    /// the destination. If reservation observed an absent destination, Linux
    /// publishes with `RENAME_NOREPLACE`. If it observed a regular file,
    /// successful publishers replace the destination in rename order.
    /// Success requires syncing both the edited file and the destination directory.
    /// The subsequent removal of the temporary staging directory is best effort.
    ///
    /// # Errors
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
    pub fn publish(
        self,
        edit: impl FnOnce(&mut Artifact<'_>) -> io::Result<()>,
    ) -> Result<(), PublishError> {
        publication::publish(
            &mut Filesystem,
            &self.0.staged,
            &self.0.destination,
            self.0.mode,
            edit,
        )
    }
}

struct Filesystem;

pub(crate) fn produce(
    mut tool: &Tool,
    destination: &Path,
    command: impl FnOnce(&Path) -> io::Result<Command>,
    edit: impl FnOnce(&mut Artifact<'_>) -> io::Result<()>,
) -> Result<PublishOutcome, PublishError> {
    reservation::produce(
        &mut Filesystem,
        &mut Filesystem,
        &mut tool,
        &mut RunCompletion,
        destination.as_os_str().as_bytes(),
        |staged: &PathBuf| command(staged),
        None,
        edit,
    )
    .map(|result| match result {
        publication::PublishOutcome::PublishedDurably => PublishOutcome::PublishedDurably,
        publication::PublishOutcome::ProducerReturned(report) => {
            PublishOutcome::ProducerReturned(report.into_public())
        }
    })
}

fn entry(metadata: &Metadata) -> Entry {
    Entry {
        identity: file_identity(metadata),
        regular: metadata.is_file(),
        links: metadata.nlink(),
        size: metadata.len(),
    }
}

fn lookup<T>(result: io::Result<T>) -> Lookup<T, io::Error> {
    match result {
        Ok(value) => Lookup::Present(value),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Lookup::Missing(e),
        Err(e) => Lookup::Failed(e),
    }
}

fn regular_at(parent: impl AsFd, path: &Path) -> io::Result<bool> {
    let stat = statat(parent, path, AtFlags::SYMLINK_NOFOLLOW)?;
    Ok(FileType::from_raw_mode(stat.st_mode) == FileType::RegularFile)
}

fn basename(path: &Path) -> io::Result<&Path> {
    path.file_name()
        .map(Path::new)
        .ok_or(io::ErrorKind::InvalidInput.into())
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

impl reservation::Reservation for Filesystem {
    type Path = PathBuf;
    type Directory = TempDir;
    type Error = io::Error;

    fn resolve(&mut self, input: &[u8]) -> io::Result<PathBuf> {
        absolute(OsStr::from_bytes(input))
    }

    fn split(path: &PathBuf) -> Option<(&[u8], &[u8])> {
        Some((
            path.parent()?.as_os_str().as_bytes(),
            path.file_name()?.as_bytes(),
        ))
    }

    fn lookup(&mut self, path: &PathBuf) -> Lookup<bool, io::Error> {
        lookup(regular_at(CWD, path))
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

impl<Editor: FnOnce(&mut Artifact<'_>) -> io::Result<()>> publication::Publication<Editor>
    for Filesystem
{
    type Path = PathBuf;
    type File = File;
    type Error = io::Error;

    fn open(&mut self, path: &PathBuf) -> io::Result<File> {
        open_nonblocking(path, OFlags::RDWR | OFlags::NOFOLLOW | OFlags::NOCTTY)
    }

    fn stat(&mut self, file: &File) -> io::Result<Entry> {
        Ok(entry(&file.metadata()?))
    }

    fn edit(&mut self, file: &File, size: u64, edit: Editor) -> io::Result<io::Result<()>> {
        Ok(edit(&mut Artifact::checked_file(file, size)?))
    }

    fn sync(&mut self, file: &File) -> io::Result<()> {
        file.sync_all()
    }

    fn lookup(&mut self, path: &PathBuf) -> Lookup<Entry, io::Error> {
        lookup(path.symlink_metadata().map(|stat| entry(&stat)))
    }

    fn parent(&mut self, path: &PathBuf) -> io::Result<File> {
        let parent = path.parent().ok_or(io::ErrorKind::InvalidInput)?;
        open_nonblocking(parent, OFlags::RDONLY | OFlags::DIRECTORY)
    }

    fn destination(&mut self, parent: &File, path: &PathBuf) -> Lookup<bool, io::Error> {
        lookup(basename(path).and_then(|name| regular_at(parent, name)))
    }

    fn rename(
        &mut self,
        from: &PathBuf,
        to: &PathBuf,
        parent: &File,
        mode: RenameMode,
    ) -> io::Result<()> {
        let name = basename(to)?;
        match mode {
            RenameMode::Create => renameat_with(CWD, from, parent, name, RenameFlags::NOREPLACE),
            RenameMode::Replace => renameat(CWD, from, parent, name),
        }
        .map_err(io::Error::from)
    }
}

#[cfg(test)]
mod tests;
