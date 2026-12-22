//! Launch an adjacent or configured executable while preserving caller state.

mod arguments;
mod caller;
mod caller_hook;
mod child;
mod command_words;
pub(crate) mod completion;
mod entry;
mod exec;
mod forwarding;
mod group;
mod invocation;
mod launch;
pub(crate) use launch::register_hook;
mod linux;
pub(crate) mod producer;
mod reap;
mod signals;
mod stdio;
mod supervision;
pub(crate) mod tool;
mod waiting;
mod wake;
pub use caller::CallerState;
#[cfg(kani)]
#[doc(hidden)]
pub use caller_hook::set_descriptor_flags;
pub use invocation::{Invocation, caller_state, save_invocation, wrapper_main};

use crate::diagnostic;
use crate::files::InputFiles;
use crate::scratch::ScratchDirectory;
use exec::launch_failed;
use linux::LinuxExit;
#[cfg(kani)]
#[doc(hidden)]
pub use linux::check_signal_setup_and_restoration;
use std::ffi::OsStr;
use std::fs::File;
use std::io;
use std::os::unix::ffi::OsStrExt;
use std::path::PathBuf;
use std::process::Command;

/// A single Unix argument's bytes, without a terminating NUL.
pub type Argument = Vec<u8>;
/// Unix arguments in command-line order, excluding `argv[0]`.
pub type Arguments = Vec<Argument>;

/// Replacement arguments and the files they refer to.
pub type PreparedArgs = tool::PreparedArgs<InputFiles>;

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
        let directive = completion::directive(self, &mut (), |(), error| {
            diagnostic::stderr(diagnostic::Line::Producer(error));
        })?;
        Ok(apply_exit(directive))
    }
}

fn apply_exit(directive: completion::ExitDirective) -> i32 {
    completion::returning(&mut LinuxExit, directive)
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

/// The installed wrapper, vendor executable, and caller arguments.
pub use tool::Tool;

impl Tool {
    /// Private options supplied before the installed path by a shared launcher.
    /// These bytes are never forwarded to the wrapped program.
    #[must_use]
    pub fn launcher_options(&self) -> &[Argument] {
        &self.launcher_options
    }

    /// Prepare a command with inherited standard I/O. Descriptors closed at wrapper startup are
    /// absent after ordinary exec, even if the command redirects them.
    pub fn command(&self, args: &[Argument]) -> Command {
        self.command_from(command_words::borrowed(args))
    }

    /// Configure a command from borrowed argument bytes. This accepts
    /// composed iterators without copying the arguments into a temporary list.
    pub fn command_from<'a>(&self, args: impl IntoIterator<Item = &'a [u8]>) -> Command {
        self.command_with_inputs(args, InputFiles::default())
    }

    /// Prepare one command from replacement arguments and transfer their files to it.
    /// Without a replacement, use the current arguments.
    #[must_use]
    pub fn command_prepared(&self, prepared: Option<PreparedArgs>) -> Command {
        self.prepared_command(prepared, |args, owners| {
            self.command_with_inputs(command_words::borrowed(args), owners)
        })
    }

    fn command_with_inputs<'a>(
        &self,
        args: impl IntoIterator<Item = &'a [u8]>,
        inputs: InputFiles,
    ) -> Command {
        let state = caller_state();
        let (command, (), ()) = command_words::command(
            self.vendor().as_os_str().as_bytes(),
            self.argv0().as_bytes(),
            args.into_iter(),
            |mut command| {
                state.restore(&mut command);
                (command, ())
            },
            |mut command| {
                crate::inheritance::attach(&mut command, inputs.0);
                (command, ())
            },
        );
        command
    }

    /// Pass the shim's public path to the executable as `argv[0]`.
    pub fn use_installed_name(&mut self) {
        self.argv0 = self.installed.clone().into_os_string();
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
        self.exec(self.command(&self.args))
    }

    /// Replace the wrapper with the configured command.
    ///
    /// On failure, drops this command and returns 127. If its staged-input
    /// hook ran, dropping it attempts to restore close-on-exec before closing
    /// its staged files. Pre-exec hooks may have already changed the
    /// wrapper's standard-descriptor flags and signal dispositions. Return the
    /// status from the adapter so the wrapper exits with it.
    #[must_use = "return the failed-exec status from the adapter"]
    pub fn exec(&self, mut command: Command) -> i32 {
        let error = entry::unix_exec(&mut command);
        exec::after_failure(self.name(), command, error)
    }

    /// Run with the current arguments and propagate the tool's exit code or terminating signal.
    ///
    /// # Errors
    /// Returns supervision errors from [`run_command`]. Launch failure is reported as status 127.
    pub fn supervise(&self) -> io::Result<i32> {
        self.run_then(self.command(&self.args), None, producer::no_completion)
    }

    /// Run a command and call `complete` after exact child success and successful
    /// restoration of the parent's signal state. After command retirement,
    /// release scratch before invoking or dropping the callback on every path.
    /// Status propagation follows both releases.
    ///
    /// # Errors
    /// Returns errors from [`run_command`] or from the completion callback.
    pub fn run_then(
        &self,
        command: Command,
        scratch: Option<ScratchDirectory>,
        complete: impl FnOnce() -> io::Result<()>,
    ) -> io::Result<i32> {
        let lease = scratch.as_ref().and_then(ScratchDirectory::lease);
        let report = run_command_report(command, lease, Some(self.name()));
        let ((), directive) = producer::finish(
            report,
            scratch,
            complete,
            drop,
            |(), unused| drop(unused),
            |(), callback| ((), producer::call_completion(callback)),
        );
        directive.map(apply_exit)
    }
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
/// its own threads and subprocesses. This function waits for the direct child.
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
    run_command_report(command, lease, None)
}

fn run_command_report(
    mut command: Command,
    lease: Option<&File>,
    diagnostic_name: Option<&OsStr>,
) -> RunReport {
    let report = linux::supervise(&mut command, lease);
    let _ = producer::retire_command(
        (),
        command,
        diagnostic_name,
        &report,
        |(), command, name, error| {
            launch_failed(name, command.get_program(), error);
            ((), ())
        },
        |(), command| drop(command),
    );
    report
}

/// Return the exit code or attempt to propagate the terminating signal on
/// the calling thread. A returning attempt yields `128 + signal`. If libc
/// rejects the signal for the unblock mask, the attempt ends before raising.
/// Run this after releasing resources.
#[must_use = "if no signal terminates the wrapper, exit with this status"]
pub fn exit_status(status: WaitStatus) -> i32 {
    apply_exit(completion::ExitDirective::Wait(status))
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
