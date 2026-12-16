//! Launch an adjacent or configured executable while preserving caller state.

mod caller;
mod child;
mod command_words;
pub(crate) mod completion;
mod entry;
mod exec;
mod group;
mod invocation;
mod launch;
mod linux;
pub(crate) mod producer;
mod reap;
mod signals;
mod stdio;
mod supervision;
mod wake;
pub use caller::CallerState;
#[cfg(kani)]
#[doc(hidden)]
pub use invocation::set_descriptor_flags;
pub use invocation::{Invocation, caller_state, forward_main, save_invocation, wrapper_main};

use crate::artifact::Artifact;
use crate::files::InputFiles;
use crate::scratch::ScratchDirectory;
use exec::{LinuxExec, launch_failed};
use linux::LinuxExit;
#[cfg(kani)]
#[doc(hidden)]
pub use linux::check_signal_setup_and_restoration;
use std::borrow::Cow;
use std::ffi::{OsStr, OsString};
use std::fs::File;
use std::io::{self, Write};
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::path::{Path, PathBuf};
use std::process::Command;

/// A single Unix argument's bytes, without a terminating NUL.
pub type Argument = Vec<u8>;
/// Unix arguments in command-line order, excluding `argv[0]`.
pub type Arguments = Vec<Argument>;

/// Replacement arguments and the files they refer to.
#[must_use = "attach the prepared arguments to the tool to keep their files alive"]
pub struct PreparedArgs {
    pub(crate) args: Arguments,
    pub(crate) inputs: InputFiles,
}

impl PreparedArgs {
    /// Pair argument bytes with the staged descriptors they name.
    pub const fn new(args: Arguments, inputs: InputFiles) -> Self {
        Self { args, inputs }
    }
}

/// The terminal status or launch failure observed for a command.
pub type RunOutcome = launch::CommandResult<io::Error>;
/// Both the primary command outcome and the caller's signal restoration.
pub type RunReport = launch::Report<io::Error>;
pub use child::WaitStatus;
pub use reap::ChildCleanup;
pub use signals::{SignalRestoration, UnrestoredStop};

impl RunReport {
    /// Return the child's code or propagate its signal after releasing resources.
    /// A failed launch writes its diagnostic and returns 127.
    ///
    /// # Errors
    /// Returns any setup or supervision error, or a restoration error after exact success.
    pub fn into_cli_status(self) -> io::Result<i32> {
        completion::cli_status(self, &mut LinuxExit, &mut ReportLaunchFailure)
    }
}

struct ReportLaunchFailure;

impl completion::LaunchDiagnostic for ReportLaunchFailure {
    type Error = io::Error;

    fn report(&mut self, error: &io::Error) {
        let _ = writeln!(
            io::stderr().lock(),
            "wrapper: error launching producer: {error}"
        );
    }
}

impl<E: std::fmt::Display> std::fmt::Display for ChildCleanup<E> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Reaped(s) => write!(f, "direct child reaped with {}", s.into_exit_status()),
            Self::OwnershipLost => f.write_str("supervision reported ECHILD before cleanup"),
            Self::ProbeFailed(e) => write!(f, "failed to probe the direct child: {e}"),
            Self::KillFailed(e) => write!(f, "failed to terminate the direct child: {e}"),
            Self::WaitFailed(e) => write!(f, "failed to reap the direct child: {e}"),
        }
    }
}

/// The installed wrapper, vendor executable, caller arguments, and staged inputs.
pub struct Tool {
    name: OsString,
    /// Current arguments, excluding the program name and any private launcher options.
    pub args: Arguments,
    launcher_options: Arguments,
    argv0: OsString,
    installed: PathBuf,
    vendor: PathBuf,
    inputs: InputFiles,
}

impl Tool {
    /// The tool's logical name, also used for wrapper diagnostics.
    #[must_use]
    pub fn name(&self) -> &OsStr {
        &self.name
    }

    /// Private options supplied before the installed path by a shared launcher.
    /// These bytes are never forwarded to the wrapped program.
    #[must_use]
    pub fn launcher_options(&self) -> &[Argument] {
        &self.launcher_options
    }

    /// Use staged arguments when available and retain their files for subsequent launches.
    #[must_use = "the returned tool owns the prepared invocation"]
    pub fn with_prepared_args(mut self, prepared: Option<PreparedArgs>) -> Self {
        command_words::prepared(
            &mut self.args,
            &mut self.inputs.0,
            prepared.map(|value| (value.args, value.inputs.0)),
        );
        self
    }

    /// Prepare a command with inherited standard I/O and the staged files
    /// required by the arguments. Descriptors closed at wrapper startup are
    /// absent after ordinary exec, even if the command redirects them.
    pub fn command(&self, args: &[Argument]) -> Command {
        self.command_from(command_words::borrowed(args))
    }

    /// Configure a command from borrowed argument bytes. This accepts
    /// composed iterators without copying the arguments into a temporary list.
    pub fn command_from<'a>(&self, args: impl IntoIterator<Item = &'a [u8]>) -> Command {
        command_words::command(
            self.vendor.as_os_str().as_bytes(),
            self.argv0.as_bytes(),
            caller_state(),
            &self.inputs,
            args.into_iter(),
        )
    }

    /// Pass the shim's public path to the executable as `argv[0]`.
    pub fn use_installed_name(&mut self) {
        self.argv0 = self.installed.clone().into_os_string();
    }

    /// The shim's public path: the directory it is installed in and the tool's name.
    #[must_use]
    pub fn installed_path(&self) -> &Path {
        &self.installed
    }

    /// The `argv[0]` that commands of this tool pass on: the caller's, byte for byte,
    /// unless `use_installed_name` replaced it.
    #[must_use]
    pub fn argv0(&self) -> &OsStr {
        &self.argv0
    }

    /// The executable that commands of this tool launch.
    #[must_use]
    pub fn vendor(&self) -> &Path {
        &self.vendor
    }

    /// Launch another executable than the adjacent `.<name>-wrapped` file. Use this for
    /// layouts that keep the original elsewhere, such as a shim bound over a tool in place.
    /// The installed path and `argv[0]` stay as they are.
    pub fn set_vendor(&mut self, vendor: PathBuf) {
        self.vendor = vendor;
    }

    /// Replace the wrapper with the tool using its current arguments.
    ///
    /// On failure, return the status immediately as described by [`Tool::exec`].
    #[must_use = "return the failed-exec status from the adapter"]
    pub fn forward(&self) -> i32 {
        self.exec(command_words::command_slice(
            self.vendor.as_os_str().as_bytes(),
            self.argv0.as_bytes(),
            caller_state(),
            &self.inputs,
            &self.args,
        ))
    }

    /// Replace the wrapper with the configured command.
    ///
    /// On failure, drops this command and returns 127. If its staged-input
    /// hook ran, dropping it attempts to restore close-on-exec on each
    /// descriptor it captured. Pre-exec hooks may have already changed the
    /// wrapper's standard-descriptor flags and signal dispositions. Return the
    /// status from the adapter so the wrapper exits with it.
    #[must_use = "return the failed-exec status from the adapter"]
    pub fn exec(&self, command: Command) -> i32 {
        entry::overlay(&mut LinuxExec(Cow::Borrowed(self.name())), command)
    }

    /// Run with the current arguments and propagate the tool's exit code or terminating signal.
    ///
    /// # Errors
    /// Returns supervision errors from [`Self::run_command`]. Launch failure is reported as status 127.
    pub fn supervise(&self) -> io::Result<i32> {
        self.run_then(self.command(&self.args), None, || Ok(()))
    }

    /// Run and reap a child while forwarding cancellation signals.
    ///
    /// Call this from a single-threaded wrapper with exclusive ownership of
    /// direct-child reaping and consumption of blocked SIGCHLD. It
    /// temporarily changes the process's SIGCHLD disposition and waits for
    /// blocked signals on the calling thread, consuming notifications even
    /// when they refer to another child. Setup can discard an already-pending
    /// SIGCHLD, even on launch failure. Siblings that exit during supervision
    /// may require an explicit wait despite the caller's usual automatic reaping.
    /// The wrapped program may start
    /// its own threads and subprocesses. This method waits for the direct child.
    /// Keep the descriptor table free from concurrent mutation during spawn.
    /// The launcher temporarily reserves closed standard slots with close-on-exec
    /// path handles. The parent releases them before supervision or failure.
    /// The supervisor sets the command's process group from the terminal job,
    /// overriding any earlier process-group selection on the command.
    /// An optional scratch lease is inherited by the child and its descendants.
    /// An implicit stdin pipe is closed before waiting. For stdout and stderr,
    /// redirect to a file or pass a pipe writer whose reader is drained
    /// concurrently. Implicit output pipes are detected after spawn, at which
    /// point the wrapper attempts to kill and reap the direct child.
    ///
    /// The report records setup or supervision errors, launch failure and the
    /// child's terminal status independently of any failure restoring the
    /// caller's signal state. The report records restoration before the
    /// consumed command is dropped. Caller-supplied capture destructors can
    /// change the process afterward. A destructor that does not return
    /// prevents this call from delivering the report.
    /// An implicit output pipe produces `InvalidInput`. After a fatal supervision
    /// error the wrapper probes the child, sends SIGKILL if still owned, and
    /// waits after success or ESRCH. ECHILD ends cleanup immediately.
    #[must_use]
    pub fn run_command(command: Command, lease: Option<&File>) -> RunReport {
        Self::run_command_report(command, lease, None)
    }

    fn run_command_report(
        mut command: Command,
        lease: Option<&File>,
        diagnostic_name: Option<&OsStr>,
    ) -> RunReport {
        let report = linux::supervise(&mut command, lease);
        if let (Some(name), RunOutcome::LaunchFailed(error)) = (diagnostic_name, &report.outcome) {
            launch_failed(name, command.get_program(), error);
        }
        drop(command);
        report
    }

    /// Run a command and call `complete` after exact child success and successful
    /// restoration of the parent's signal state. Release the
    /// optional scratch directory before completion or propagation of the exit
    /// status. On failure, drop the callback before propagating the status so
    /// its captured resources can be released.
    ///
    /// # Errors
    /// Returns errors from [`Self::run_command`] or from the completion callback.
    pub fn run_then(
        &self,
        command: Command,
        scratch: Option<ScratchDirectory>,
        complete: impl FnOnce() -> io::Result<()>,
    ) -> io::Result<i32> {
        let mut tool = self;
        producer::run(
            &mut tool,
            &mut RunCompletion,
            &mut LinuxExit,
            command,
            scratch,
            complete,
        )
    }

    /// Run a producer against a private output path, then publish its edited file.
    ///
    /// Command preparation receives a path in a private sibling directory.
    /// A producer that did not authorize editing returns its complete [`RunReport`]
    /// in `PublishOutcome::ProducerReturned`.
    /// The caller can inspect the child and restoration results directly or
    /// opt into CLI signal and exit handling with `RunReport::into_cli_status`.
    ///
    /// Returns staging, command preparation, or publication errors with the known
    /// publication state. The cleanup field reports whether removal of the
    /// staging directory was attempted and preserves the returned error if it failed.
    /// Publication requires read access to the destination directory. See
    /// [`PendingOutput::publish`](crate::output::PendingOutput::publish) for
    /// concurrent creation and errors reported after a successful rename.
    #[cfg(feature = "publish")]
    pub fn publish_output(
        &self,
        destination: &Path,
        command: impl FnOnce(&Path) -> io::Result<Command>,
        edit: impl FnOnce(&mut Artifact<'_>) -> io::Result<()>,
    ) -> crate::output::PublishReport<crate::output::PublishOutcome> {
        crate::output::produce(self, destination, command, edit)
    }

    /// Edit a freshly generated output after a successful run. Relative
    /// paths are interpreted in the command's working directory.
    ///
    /// # Errors
    ///
    /// The output must satisfy [`crate::files::GeneratedFile`]'s path and file requirements.
    /// A filesystem or editor failure returns [`DirectEditError`](crate::files::DirectEditError).
    /// If the command or signal restoration prevents editing, [`DirectEditOutcome::ProducerReturned`](crate::files::DirectEditOutcome::ProducerReturned)
    /// retains the complete [`RunReport`]. A CLI can call `report.into_cli_status()`.
    /// Any output written by a skipped producer remains at its path.
    pub fn edit_output(
        &self,
        command: Command,
        output: PathBuf,
        edit: impl FnOnce(&mut Artifact<'_>) -> io::Result<()>,
    ) -> Result<crate::files::DirectEditOutcome<RunReport>, crate::files::DirectEditError> {
        let cwd = command
            .get_current_dir()
            .map(|dir| dir.as_os_str().as_bytes());
        let path = PathBuf::from(OsString::from_vec(crate::unix_path::output_path(
            cwd,
            output.into_os_string().into_vec(),
        )));
        crate::files::edit_after(self, command, path, edit)
    }
}

#[cfg(feature = "publish")]
impl<O, B: FnOnce(&O) -> io::Result<Command>> producer::Builder<O> for B {
    type Command = Command;
    type Error = io::Error;

    fn command(self, output: &O) -> io::Result<Command> {
        self(output)
    }
}

impl producer::Runner for &Tool {
    type Command = Command;
    type Error = io::Error;
    type Scratch = Option<ScratchDirectory>;

    fn supervise(
        &mut self,
        command: Command,
        scratch: &Self::Scratch,
        diagnose_launch: bool,
    ) -> RunReport {
        Tool::run_command_report(
            command,
            scratch.as_ref().and_then(ScratchDirectory::lease),
            if diagnose_launch {
                Some(self.name())
            } else {
                None
            },
        )
    }
}

pub(crate) struct RunCompletion;

impl<C> completion::Resources<C> for RunCompletion {
    type Scratch = Option<ScratchDirectory>;
    type Error = io::Error;
    type Discarded = ();

    fn release_scratch(&mut self, scratch: Self::Scratch) {
        drop(scratch);
    }

    fn discard(&mut self, callback: C) {
        drop(callback);
    }
}

impl<C: FnOnce() -> io::Result<()>> completion::Completion<C> for RunCompletion {
    fn complete(&mut self, callback: C) -> io::Result<()> {
        callback()
    }
}

/// Return the exit code or attempt to propagate the terminating signal on
/// the calling thread. A returning attempt yields `128 + signal`. If libc
/// rejects the signal for the unblock mask, the attempt ends before raising.
/// Run this after releasing resources.
#[must_use = "if no signal terminates the wrapper, exit with this status"]
pub fn exit_status(status: WaitStatus) -> i32 {
    completion::propagate(&mut LinuxExit, status)
}

// Exercise the actual rustix conversion used by the receipt adapter on the
// two supported Linux ABIs. Real-time signals are outside its named set.
#[cfg(kani)]
#[kani::proof]
fn received_signal_numbers_round_trip() {
    let number: i32 = kani::any();
    use rustix::process::Signal;
    let named = Signal::from_named_raw(number);
    assert_eq!(
        named.map(Signal::as_raw),
        (1..=31).contains(&number).then_some(number)
    );
}

#[cfg(test)]
mod tests;

#[cfg(kani)]
#[doc(hidden)]
#[path = "../proof/signal_stop.rs"]
pub mod signal_stop_proof;

#[cfg(kani)]
#[doc(hidden)]
#[path = "../proof/sigwaitinfo.rs"]
pub mod sigwaitinfo_proof;

#[cfg(kani)]
#[path = "../proof/completion_kani.rs"]
mod completion_kani;
