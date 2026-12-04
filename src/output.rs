//! Publish a newly generated artifact through a same-filesystem rename.

use crate::artifact::Artifact;
use crate::files::{file_identity, open_nonblocking};
use crate::process::{LinuxExit, RunCompletion, Tool, producer};
use rustix::fs::OFlags;
use std::ffi::{OsStr, OsString};
use std::fs::{self, File, Metadata, Permissions};
use std::io;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf, absolute};
use std::process::Command;
use tempfile::{Builder, TempDir};

mod publication;
mod reservation;
use publication::{Entry, Failure, Lookup};

/// A private path for a producer that writes a fresh, single-file output.
///
/// Publishing replaces the destination entry. Keep its parent directory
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
    pub fn new(destination: &Path) -> io::Result<Self> {
        reservation::reserve(&mut Filesystem, destination.as_os_str().as_bytes())
            .map(Self)
            .map_err(publication_error)
    }

    /// Pass this path to the producer in place of the destination.
    #[must_use]
    pub fn path(&self) -> &Path {
        &self.0.staged
    }

    /// Edit, sync, and rename the produced file. Keep the staged file
    /// unchanged after the editor returns. Readers see a complete file at
    /// the destination. Concurrent successful publishers replace it in
    /// rename order. Durability covers the staged file's sync.
    ///
    /// # Errors
    ///
    /// Rejects a staged entry that is nonregular, multiply linked, or changed
    /// before publication. An editing or sync error prevents the rename.
    /// A rename error is returned unchanged. A filesystem such as NFS may
    /// report a rename error after replacing the destination.
    pub fn publish(self, edit: impl FnOnce(&mut Artifact<'_>) -> io::Result<()>) -> io::Result<()> {
        publication::publish(&mut Filesystem, &self.0.staged, &self.0.destination, edit)
            .map_err(publication_error)
    }
}

struct Filesystem;

pub(crate) fn produce(
    mut tool: &Tool,
    destination: &Path,
    command: impl FnOnce(&Path) -> io::Result<Command>,
    edit: impl FnOnce(&mut Artifact<'_>) -> io::Result<()>,
) -> io::Result<i32> {
    reservation::produce(
        &mut Filesystem,
        &mut Filesystem,
        &mut tool,
        &mut RunCompletion,
        &mut LinuxExit,
        destination.as_os_str().as_bytes(),
        |staged: &PathBuf| command(staged),
        None,
        edit,
    )
    .map_err(|error| match error {
        producer::Error::Run(e) => e,
        producer::Error::Output(e) => publication_error(e),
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

fn lookup(path: &Path) -> Lookup<io::Error> {
    match path.symlink_metadata() {
        Ok(metadata) => Lookup::Present(entry(&metadata)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Lookup::Missing(e),
        Err(e) => Lookup::Failed(e),
    }
}

fn publication_error(failure: Failure<io::Error>) -> io::Error {
    match failure {
        Failure::Io(error) => error,
        Failure::InvalidPath => io::Error::new(io::ErrorKind::InvalidInput, "invalid output path"),
        Failure::InvalidStaged => io::Error::new(
            io::ErrorKind::InvalidData,
            "expected a new regular output file",
        ),
        Failure::ChangedStaged => io::Error::other("staged output changed before publication"),
        Failure::InvalidDestination => io::Error::new(
            io::ErrorKind::InvalidInput,
            "output path must name a regular file",
        ),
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

    fn lookup(&mut self, path: &PathBuf) -> Lookup<io::Error> {
        lookup(path)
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

    fn lookup(&mut self, path: &PathBuf) -> Lookup<io::Error> {
        lookup(path)
    }

    fn rename(&mut self, from: &PathBuf, to: &PathBuf) -> io::Result<()> {
        fs::rename(from, to)
    }
}

#[cfg(test)]
mod tests;
