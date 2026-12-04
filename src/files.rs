//! Stage inputs for child commands and inspect files for byte-preserving edits.

mod direct;
mod hook;
mod inheritance;
mod inputs;
#[cfg(kani)]
#[path = "../proof/response_owners.rs"]
mod response_owners;
use crate::read_budget;
mod staged;

use crate::artifact::Artifact;
use crate::file_identity::{FileIdentity, same_identity};
use crate::path_prefix_map::PathPrefixMap;
use crate::process::{LinuxExit, RunCompletion, Tool, producer};
use rustix::fs::{MemfdFlags, Mode, OFlags};
use rustix::io::{FdFlags, fcntl_dupfd_cloexec, fcntl_setfd, retry_on_intr};
use std::env;
use std::ffi::{CStr, OsStr, OsString};
use std::fmt;
use std::fs::{self, File, Metadata};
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
    staged::Storage::create(&LinuxDescriptors, name)
}

/// Owns anonymous files named in arguments. Commands prepared by
/// `Tool::command` inherit them and keep their descriptor paths valid.
#[derive(Default)]
pub struct InputFiles(Vec<Arc<File>>);

impl InputFiles {
    /// Store the contents and return the inherited file's path as argument bytes.
    ///
    /// # Errors
    /// Returns an error if creating the file or writing its contents fails.
    pub fn stage(&mut self, name: &CStr, contents: &[u8]) -> io::Result<Vec<u8>> {
        staged::store(&LinuxDescriptors, &mut self.0, name, contents)
    }

    pub(crate) fn stage_encoded(
        &mut self,
        name: &CStr,
        words: &[Vec<u8>],
        accepts: impl Fn(&Vec<u8>) -> bool,
        encode: impl FnOnce(&[Vec<u8>]) -> Vec<u8>,
    ) -> io::Result<Option<Vec<u8>>> {
        staged::encode_store(&LinuxDescriptors, &mut self.0, name, words, accepts, encode)
    }

    /// Reserve a path now and fill it through the returned handle before launch.
    /// Positioned writes leave the command's file offset at the beginning.
    ///
    /// # Errors
    /// Returns an error if creating the file or duplicating its descriptor fails.
    pub fn reserve(&mut self, name: &CStr) -> io::Result<(Vec<u8>, File)> {
        inputs::reserve(&LinuxDescriptors, &mut self.0, name)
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
        inputs::rewrite(
            &mut RegularInput,
            &LinuxDescriptors,
            &mut self.0,
            name,
            path.as_bytes(),
            rewrite,
        )
    }

    #[cfg(test)]
    pub(crate) const fn len(&self) -> usize {
        self.0.len()
    }

    pub(crate) fn finish_group<R, E>(
        &mut self,
        staged: &mut Self,
        decision: Result<std::ops::ControlFlow<(), Option<R>>, E>,
    ) -> Result<std::ops::ControlFlow<(), Option<R>>, E> {
        staged::finish_group(&mut self.0, &mut staged.0, decision)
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

pub(crate) fn attach_lease(command: &mut Command, lease: &File) -> io::Result<()> {
    inheritance::attach_lease(&LinuxDescriptors, command, lease)
}

struct LinuxDescriptors;

impl staged::Duplicate for LinuxDescriptors {
    type File = File;
    type Error = io::Error;

    fn above_stdio(&self, file: &File) -> io::Result<File> {
        Ok(fcntl_dupfd_cloexec(file, libc::STDERR_FILENO + 1)?.into())
    }
}

impl staged::Storage<&CStr> for LinuxDescriptors {
    fn create(&self, name: &CStr) -> io::Result<File> {
        Ok(File::from(rustix::fs::memfd_create(
            name,
            MemfdFlags::CLOEXEC,
        )?))
    }

    fn write_at_zero(&self, file: &mut File, contents: &[u8]) -> io::Result<()> {
        file.write_all_at(contents, 0)
    }
}

impl inheritance::DescriptorFlags for LinuxDescriptors {
    type File = File;
    type Error = io::Error;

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
    read_budget::open(&mut RegularInput, path.as_ref().as_os_str().as_bytes())
}

pub(crate) struct RegularInput;

impl read_budget::RegularFiles for RegularInput {
    type File = File;
    type Error = io::Error;
    type Metadata = Metadata;

    fn path_regular(&mut self, path: &[u8]) -> io::Result<bool> {
        Ok(fs::metadata(OsStr::from_bytes(path))?.is_file())
    }

    fn open(&mut self, path: &[u8]) -> io::Result<File> {
        open_nonblocking(OsStr::from_bytes(path), OFlags::RDONLY | OFlags::NOCTTY)
    }

    fn stat(&mut self, file: &File) -> io::Result<(Metadata, bool)> {
        let metadata = file.metadata()?;
        let regular = metadata.is_file();
        Ok((metadata, regular))
    }

    fn close(&mut self, file: File) {
        drop(file);
    }

    fn not_regular(path: &[u8]) -> io::Error {
        let path = Path::new(OsStr::from_bytes(path));
        io::Error::other(format!(
            "input file {} is not a regular file",
            path.display()
        ))
    }

    fn too_large() -> io::Error {
        io::Error::new(
            io::ErrorKind::FileTooLarge,
            "input exceeds the inspection size limit",
        )
    }

    fn mismatch() -> io::Error {
        io::Error::new(
            io::ErrorKind::InvalidData,
            "input length differs from its contents",
        )
    }
}

/// Read a regular tool input whose seekable length agrees with its bytes at EOF.
/// Charge the budget only after a complete, unambiguous read.
///
/// # Errors
/// Returns errors from opening, seeking, or reading. An input larger than the
/// remaining budget or with a length inconsistent with its contents is rejected.
pub fn read_regular(path: &OsStr, remaining: &mut usize) -> io::Result<Vec<u8>> {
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
    before: Option<direct::Version>,
}

fn output_entry(info: &Metadata) -> direct::Entry {
    direct::Entry {
        version: direct::Version {
            identity: file_identity(info),
            size: info.len(),
            modified: (info.mtime(), info.mtime_nsec()),
            changed: (info.ctime(), info.ctime_nsec()),
        },
        regular: info.is_file(),
        links: info.nlink(),
    }
}

fn output_metadata(path: &Path) -> io::Result<Option<direct::Entry>> {
    match path.symlink_metadata() {
        Ok(info) => Ok(Some(output_entry(&info))),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(error),
    }
}

fn rejected_output(fault: direct::Fault, path: &Path) -> io::Error {
    io::Error::other(match fault {
        direct::Fault::Nonregular => format!("{} is not a regular file", path.display()),
        direct::Fault::MultipleLinks => format!("{} has more than one link", path.display()),
    })
}

struct DirectOutput;

impl<C: FnOnce(&mut Artifact<'_>) -> io::Result<()>> direct::Output<C> for DirectOutput {
    type Path = PathBuf;
    type File = File;
    type Error = io::Error;

    fn lookup(&mut self, path: &PathBuf) -> io::Result<Option<direct::Entry>> {
        output_metadata(path)
    }

    fn open(&mut self, path: &PathBuf) -> io::Result<(File, direct::Entry)> {
        let file = open_nonblocking(path, OFlags::RDWR | OFlags::NOFOLLOW | OFlags::NOCTTY)?;
        let entry = output_entry(&file.metadata()?);
        Ok((file, entry))
    }

    fn update(&mut self, file: &File, size: u64, editor: C) -> io::Result<io::Result<()>> {
        Ok(editor(&mut Artifact::checked_file(file, size)?))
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

    fn unlink(&mut self, path: &PathBuf) -> io::Result<()> {
        fs::remove_file(path)
    }
}

fn edit_error(error: direct::Failure<io::Error>, path: &Path, tool: &str) -> io::Error {
    match error {
        direct::Failure::Io(error) => error,
        direct::Failure::Rejected(fault) => rejected_output(fault, path),
        direct::Failure::MissingOrUnchanged => {
            io::Error::other(format!("{tool} didn't write {}", path.display()))
        }
        direct::Failure::ChangedBeforeOpen => io::Error::other(format!(
            "{} changed before it could be opened",
            quoted_path(path)
        )),
    }
}

pub(crate) fn edit_after(
    tool: &Tool,
    command: Command,
    path: &PathBuf,
    editor: impl FnOnce(&mut Artifact<'_>) -> io::Result<()>,
) -> io::Result<i32> {
    let mut runner = tool;
    direct::produce(
        &mut DirectOutput,
        &mut runner,
        &mut RunCompletion,
        &mut LinuxExit,
        (command, None),
        path,
        editor,
    )
    .map_err(|error| match error {
        producer::Error::Run(e) => e,
        producer::Error::Output(e) => edit_error(e, path, &tool.name().to_string_lossy()),
    })
}

impl GeneratedFile {
    /// Record the initial state so an unchanged output can be recognized.
    ///
    /// # Errors
    ///
    /// Returns an error for an existing nonregular or multiply linked entry
    /// or a failed metadata lookup other than a missing path.
    pub fn new(path: PathBuf) -> io::Result<Self> {
        let before = direct::check(output_metadata(&path)?)
            .map_err(|fault| rejected_output(fault, &path))?;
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
        direct::edit(&mut DirectOutput, &self.path, self.before, update)
            .map_err(|error| edit_error(error, &self.path, tool))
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
    fn reserved_input_shares_its_offset_and_keeps_both_descriptors_close_on_exec() -> io::Result<()>
    {
        let mut inputs = InputFiles::default();
        let (path, mut writer) = inputs.reserve(c"reserved")?;
        let mut retained = inputs.0[0].as_ref();
        assert_eq!(path, descriptor_path(retained).as_bytes());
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
    fn failed_editor_preserves_a_rebound_or_newly_hardlinked_output() -> io::Result<()> {
        for replace_entry in [true, false] {
            let dir = tempfile::tempdir()?;
            let output = dir.path().join("output");
            let other = dir.path().join("other");
            let tracked = GeneratedFile::new(output.clone())?;
            fs::write(&output, b"produced")?;
            let error = tracked
                .edit("test", |_| {
                    if replace_entry {
                        fs::write(&other, b"replacement")?;
                        fs::rename(&other, &output)?;
                    } else {
                        fs::hard_link(&output, &other)?;
                    }
                    Err(io::Error::other("editor failed"))
                })
                .unwrap_err();
            assert_eq!(error.to_string(), "editor failed");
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
    fn changed_length_before_editor_leaves_direct_output_in_place() -> io::Result<()> {
        type Editor = fn(&mut Artifact<'_>) -> io::Result<()>;
        struct TruncatedAfterStat;

        impl direct::Output<Editor> for TruncatedAfterStat {
            type Path = PathBuf;
            type File = File;
            type Error = io::Error;

            fn lookup(&mut self, path: &PathBuf) -> io::Result<Option<direct::Entry>> {
                output_metadata(path)
            }

            fn open(&mut self, path: &PathBuf) -> io::Result<(File, direct::Entry)> {
                let (file, entry) =
                    <DirectOutput as direct::Output<Editor>>::open(&mut DirectOutput, path)?;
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

            fn unlink(&mut self, path: &PathBuf) -> io::Result<()> {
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
            matches!(result, Err(direct::Failure::Io(error)) if error.to_string() == "the artifact length changed before editing")
        );
        assert_eq!(fs::read(path)?, b"p");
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
