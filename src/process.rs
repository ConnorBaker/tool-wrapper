//! Launch an adjacent or configured executable while preserving caller state.

mod caller;
mod child;
pub(crate) mod command_words;
pub(crate) mod completion;
mod entry;
mod group;
mod invocation;
mod launch;
pub(crate) mod producer;
mod reap;
mod signals;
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
use libc::SIGCHLD;
use rustix::io::retry_on_intr;
use rustix::process::{Pid, Signal, WaitOptions, kill_process, kill_process_group, waitpid};
use rustix::termios::tcgetpgrp;
use std::borrow::Cow;
use std::ffi::{OsStr, OsString};
use std::fs::{File, OpenOptions};
use std::io::{self, Write};
use std::mem::MaybeUninit;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::OpenOptionsExt;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus};
use supervision::{Delivery, WatchedSignals};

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
pub type RunOutcome = child::Outcome<ExitStatus, io::Error>;
/// Both the primary command outcome and the caller's signal restoration.
pub type RunReport = launch::Report<ExitStatus, io::Error>;
pub use reap::ChildCleanup;
pub use signals::{SignalRestoration, UnrestoredStop};

impl RunReport {
    /// Return the child's code or propagate its signal after releasing resources.
    /// A failed launch writes its diagnostic and returns 127.
    ///
    /// # Errors
    /// Returns any setup or supervision error, or a restoration error after exact success.
    pub fn into_cli_status(self) -> io::Result<i32> {
        match self.into_outcome()? {
            RunOutcome::Exited(status) => Ok(exit_status(status)),
            RunOutcome::LaunchFailed(error) => {
                let _ = writeln!(
                    io::stderr().lock(),
                    "wrapper: error launching producer: {error}"
                );
                Ok(entry::LAUNCH_FAILED)
            }
        }
    }

    /// Project the report for a returning CLI. A zero wait word requires
    /// successful restoration. A failing status or prior error takes priority.
    ///
    /// # Errors
    /// Returns a setup or supervision error, or the first restoration error after success.
    pub fn into_outcome(self) -> io::Result<RunOutcome> {
        use std::os::unix::process::ExitStatusExt;
        let zero = matches!(&self.outcome, Ok(RunOutcome::Exited(s)) if s.into_raw() == 0);
        self.project_status(zero)
    }
}

impl launch::Report<child::WaitStatus, io::Error> {
    pub(crate) fn into_public(self) -> RunReport {
        RunReport {
            unrestored_stop: self.unrestored_stop,
            outcome: self
                .outcome
                .map(|o| o.map_status(child::WaitStatus::into_exit_status)),
            cleanup: self
                .cleanup
                .map(|c| c.map_status(child::WaitStatus::into_exit_status)),
            restoration: self.restoration,
        }
    }
}

impl<S: std::fmt::Display, E: std::fmt::Display> std::fmt::Display for ChildCleanup<S, E> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Reaped(s) => write!(f, "direct child reaped with {s}"),
            Self::OwnershipLost => f.write_str("supervision reported ECHILD before cleanup"),
            Self::ProbeFailed(e) => write!(f, "failed to probe the direct child: {e}"),
            Self::KillFailed(e) => write!(f, "failed to terminate the direct child: {e}"),
            Self::WaitFailed(e) => write!(f, "failed to reap the direct child: {e}"),
        }
    }
}

impl<S, E> ChildCleanup<S, E> {
    fn map_status<T>(self, f: impl FnOnce(S) -> T) -> ChildCleanup<T, E> {
        match self {
            Self::Reaped(s) => ChildCleanup::Reaped(f(s)),
            Self::OwnershipLost => ChildCleanup::OwnershipLost,
            Self::ProbeFailed(e) => ChildCleanup::ProbeFailed(e),
            Self::KillFailed(e) => ChildCleanup::KillFailed(e),
            Self::WaitFailed(e) => ChildCleanup::WaitFailed(e),
        }
    }
}

impl<S, E> child::Outcome<S, E> {
    fn map_status<T>(self, f: impl FnOnce(S) -> T) -> child::Outcome<T, E> {
        match self {
            Self::Exited(status) => child::Outcome::Exited(f(status)),
            Self::LaunchFailed(error) => child::Outcome::LaunchFailed(error),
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
        self.inputs.apply_args(&mut self.args, prepared);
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
        command_words::forward(
            &mut LinuxExec(Cow::Borrowed(self.name())),
            self.vendor.as_os_str().as_bytes(),
            self.argv0.as_bytes(),
            caller_state(),
            &self.inputs,
            &self.args,
        )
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
    /// caller's signal state. Inspect restoration before continuing work that
    /// requires the caller's original signal settings.
    /// An implicit output pipe produces `InvalidInput`. After a fatal supervision
    /// error the wrapper probes the child, sends SIGKILL if still owned, and
    /// waits after success or ESRCH. ECHILD ends cleanup immediately.
    #[must_use]
    pub fn run_command(mut command: Command, lease: Option<&File>) -> RunReport {
        Self::supervise_command(&mut command, lease).into_public()
    }

    fn supervise_command(
        command: &mut Command,
        lease: Option<&File>,
    ) -> launch::Report<child::WaitStatus, io::Error> {
        let mut parent = LinuxLaunch {
            command,
            lease,
            saved: None,
        };
        launch::run(
            &mut parent,
            &mut LinuxSignalIo,
            rustix::process::getpid().as_raw_pid(),
            &watched_signals(),
        )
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
    /// # Errors
    /// Returns staging, command preparation, or publication errors with the known
    /// publication state. A failed preparation or producer releases the staging directory.
    /// Publication requires read access to the destination directory. See
    /// [`PendingOutput::publish`](crate::output::PendingOutput::publish) for
    /// concurrent creation and errors reported after a successful rename.
    #[cfg(feature = "publish")]
    pub fn publish_output(
        &self,
        destination: &Path,
        command: impl FnOnce(&Path) -> io::Result<Command>,
        edit: impl FnOnce(&mut Artifact<'_>) -> io::Result<()>,
    ) -> Result<crate::output::PublishOutcome, crate::output::PublishError> {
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

impl<'a> producer::Runner for &'a Tool {
    type Command = Command;
    type Error = io::Error;
    type Scratch = Option<ScratchDirectory>;
    type Diagnostic = LaunchDiagnostic<'a>;

    fn supervise(
        &mut self,
        mut command: Command,
        scratch: &Self::Scratch,
    ) -> (Self::Diagnostic, producer::RunResult<io::Error>) {
        let outcome = Tool::supervise_command(
            &mut command,
            scratch.as_ref().and_then(ScratchDirectory::lease),
        );
        (
            LaunchDiagnostic {
                tool: self,
                command,
            },
            outcome,
        )
    }
}

pub(crate) struct LaunchDiagnostic<'a> {
    tool: &'a Tool,
    command: Command,
}

impl completion::LaunchDiagnostic for LaunchDiagnostic<'_> {
    type Error = io::Error;

    fn report(&mut self, error: &io::Error) {
        launch_failed(self.tool.name(), self.command.get_program(), error);
    }
}

pub(crate) struct RunCompletion;

impl<C> completion::Resources<C> for RunCompletion {
    type Scratch = Option<ScratchDirectory>;
    type Error = io::Error;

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

const WATCHED: WatchedSignals = WatchedSignals {
    child: libc::SIGCHLD,
    cont: libc::SIGCONT,
    stop: [libc::SIGTSTP, libc::SIGTTIN, libc::SIGTTOU],
    interrupt_quit: [libc::SIGINT, libc::SIGQUIT],
    ordinary: [libc::SIGHUP, libc::SIGTERM, libc::SIGUSR1, libc::SIGUSR2],
};

fn watched_signals() -> libc::sigset_t {
    // SAFETY: The storage is valid for sigemptyset and subsequent sigaddset calls.
    unsafe {
        let mut watched = std::mem::zeroed();
        libc::sigemptyset(&raw mut watched);
        for number in WATCHED.members() {
            libc::sigaddset(&raw mut watched, number);
        }
        watched
    }
}

struct LinuxLaunch<'a> {
    command: &'a mut Command,
    lease: Option<&'a File>,
    saved: Option<(libc::sigset_t, libc::sigaction)>,
}

impl launch::Parent for LinuxLaunch<'_> {
    type Mask = libc::sigset_t;
    type Action = libc::sigaction;
    type Child = std::process::Child;
    type Waiter = LinuxSupervision;
    type Error = io::Error;

    fn protect(&mut self, mask: &Self::Mask, action: &Self::Action) {
        self.saved = Some((*mask, *action));
    }

    fn group(&mut self) -> group::Group {
        terminal_process_group()
    }

    fn configure(&mut self, pgid: i32) {
        self.command.process_group(pgid);
    }

    fn attach_lease(&mut self) -> io::Result<()> {
        if let Some(lease) = self.lease {
            crate::files::attach_lease(self.command, lease)?;
        }
        Ok(())
    }

    fn install(&mut self, setup: launch::ChildSetup<Self::Mask, Self::Action>) {
        // SAFETY: the hook owns its copies of the saved signal state and uses
        // only the parent-death prctl, getppid, signal-state syscalls and _exit.
        unsafe {
            self.command.pre_exec(move || {
                match launch::before_exec(&mut LinuxParentDeath, &mut LinuxSignalIo, &setup)? {
                    launch::ChildStep::Exec => Ok(()),
                    launch::ChildStep::Exit(code) => libc::_exit(code),
                }
            });
        }
    }

    fn spawn(&mut self) -> io::Result<Self::Child> {
        self.command.spawn()
    }

    fn prepare_wait(
        &mut self,
        child: &mut Self::Child,
        watched: &Self::Mask,
    ) -> (LinuxSupervision, launch::OutputPipes) {
        drop(child.stdin.take());
        (
            LinuxSupervision {
                watched: *watched,
                unrestored_stop: None,
            },
            launch::OutputPipes {
                stdout: child.stdout.is_some(),
                stderr: child.stderr.is_some(),
            },
        )
    }

    fn pipe_error() -> io::Error {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "supervision requires caller-owned stdout and stderr redirections",
        )
    }

    fn release_child(
        &mut self,
        child: Self::Child,
        waiter: LinuxSupervision,
        _: &io::Result<child::WaitStatus>,
    ) -> Option<UnrestoredStop<io::Error>> {
        drop(child);
        waiter.unrestored_stop
    }

    fn release(
        &mut self,
        _: &impl signals::SignalIo<Mask = Self::Mask, Child = Self::Action, Error = Self::Error>,
    ) {
        self.saved = None;
    }
}

impl Drop for LinuxLaunch<'_> {
    fn drop(&mut self) {
        // The verified driver handles every ordinary return. Preserve restoration
        // during unwinding after the saved state has been installed.
        if let Some((mask, action)) = self.saved.take() {
            let _ = signals::restore(&mut LinuxSignalIo, &mask, &action);
        }
    }
}

struct LinuxParentDeath;

impl launch::ParentDeath for LinuxParentDeath {
    type Error = io::Error;

    fn arm_kill(&mut self) -> io::Result<()> {
        Ok(rustix::process::set_parent_process_death_signal(Some(
            Signal::KILL,
        ))?)
    }

    fn parent(&mut self) -> Option<i32> {
        rustix::process::getppid().map(Pid::as_raw_pid)
    }
}

struct LinuxSignalIo;

/// Exercise both verified drivers with the native signal adapter.
#[cfg(kani)]
#[doc(hidden)]
pub fn check_signal_setup_and_restoration(
    watched: &libc::sigset_t,
) -> (io::Result<()>, SignalRestoration<io::Error>) {
    let mut io = LinuxSignalIo;
    match signals::block(&mut io, watched) {
        Err((e, restoration)) => (Err(e), restoration),
        Ok((mask, action)) => (Ok(()), signals::restore(&mut io, &mask, &action)),
    }
}

impl signals::SignalIo for LinuxSignalIo {
    type Mask = libc::sigset_t;
    type Child = libc::sigaction;
    type Error = io::Error;

    fn block(&mut self, watched: &Self::Mask) -> io::Result<Self::Mask> {
        // SAFETY: Both pointers name initialized, disjoint storage. Zero the saved
        // mask before libc writes its possibly smaller kernel representation.
        unsafe {
            let mut original = std::mem::zeroed();
            check(libc::sigprocmask(
                libc::SIG_BLOCK,
                watched,
                &raw mut original,
            ))?;
            Ok(original)
        }
    }

    fn default_child(&mut self) -> io::Result<Self::Child> {
        // SIG_IGN or SA_NOCLDWAIT inherited by the supervisor would
        // cause the kernel to reap the vendor before we can wait for it.
        // SAFETY: SIGCHLD is catchable and both sigaction buffers are disjoint.
        unsafe {
            let mut action: libc::sigaction = std::mem::zeroed();
            action.sa_sigaction = libc::SIG_DFL;
            libc::sigemptyset(&raw mut action.sa_mask);
            let mut original = std::mem::zeroed();
            check(libc::sigaction(
                SIGCHLD,
                &raw const action,
                &raw mut original,
            ))?;
            Ok(original)
        }
    }

    fn restore_child(&mut self, child: &Self::Child) -> io::Result<()> {
        // SAFETY: SignalMask saved the previous SIGCHLD disposition.
        check(unsafe { libc::sigaction(SIGCHLD, child, std::ptr::null_mut()) })
    }

    fn restore_mask(&mut self, mask: &Self::Mask) -> io::Result<()> {
        // SAFETY: SignalMask saved the previous thread signal mask.
        check(unsafe { libc::sigprocmask(libc::SIG_SETMASK, mask, std::ptr::null_mut()) })
    }
}

fn check(result: libc::c_int) -> io::Result<()> {
    check_errno(result).map_err(io::Error::from_raw_os_error)
}

fn check_errno(result: libc::c_int) -> Result<(), i32> {
    if result < 0 {
        // SAFETY: Linux exposes this thread's errno at this address after a failed libc call.
        Err(unsafe { *libc::__errno_location() })
    } else {
        Ok(())
    }
}

impl entry::Executable for Command {}

impl command_words::Image for Command {
    type Inputs = InputFiles;

    fn create(program: &[u8]) -> Self {
        Command::new(OsStr::from_bytes(program))
    }

    fn arg0(&mut self, word: &[u8]) {
        CommandExt::arg0(self, OsStr::from_bytes(word));
    }

    fn restore(&mut self, state: CallerState) {
        state.restore(self);
    }

    fn inherit(&mut self, inputs: &InputFiles) {
        inputs.attach(self);
    }

    fn argument(&mut self, word: &[u8]) {
        self.arg(OsStr::from_bytes(word));
    }
}

fn launch_failed(name: &OsStr, program: &OsStr, error: &io::Error) {
    let _ = writeln!(
        io::stderr().lock(),
        "{} wrapper: error: exec {}: {error}",
        name.to_string_lossy(),
        Path::new(program).display()
    );
}

struct LinuxExec<'a>(Cow<'a, OsStr>);

impl entry::Exec for LinuxExec<'_> {
    type Error = io::Error;
    type Command = Command;

    fn exec(&mut self, command: &mut Command) -> io::Error {
        command.exec()
    }

    fn release(&mut self, command: Command) -> Vec<u8> {
        let program = command.get_program().as_bytes().to_vec();
        drop(command); // Restore the descriptors owned by this command's hook.
        program
    }

    fn protect_diagnostic(&mut self) -> bool {
        // Exec can reset SIGPIPE. Protect the write to a disconnected stderr.
        invocation::ignore_sigpipe().is_ok()
    }

    fn report(&mut self, program: Vec<u8>, error: io::Error) {
        launch_failed(&self.0, OsStr::from_bytes(&program), &error);
    }
}

impl reap::DirectChild for std::process::Child {
    type Error = io::Error;

    fn pid(&self) -> i32 {
        Pid::from_child(self).as_raw_pid()
    }

    fn lost_child(error: &io::Error) -> bool {
        error.raw_os_error() == Some(libc::ECHILD)
    }

    fn no_such_process(error: &io::Error) -> bool {
        error.raw_os_error() == Some(libc::ESRCH)
    }

    fn poll(&mut self) -> io::Result<Option<child::WaitStatus>> {
        self.try_wait()
            .map(|status| status.map(child::WaitStatus::from_exit_status))
    }

    fn terminate(&mut self) -> io::Result<()> {
        self.kill()
    }

    fn reap(&mut self) -> io::Result<child::WaitStatus> {
        self.wait().map(child::WaitStatus::from_exit_status)
    }
}

fn terminal_process_group() -> group::Group {
    group::choose(&LinuxTerminal)
}

struct LinuxTerminal;

impl group::Terminal for LinuxTerminal {
    type Handle = File;

    fn open_tty(&self) -> Option<File> {
        OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NOCTTY)
            .open("/dev/tty")
            .ok()
    }

    fn process_group(&self) -> i32 {
        // SAFETY: getpgrp has no arguments. Preserve zero when the inherited
        // process group is outside this PID namespace.
        unsafe { libc::getpgrp() }
    }

    fn foreground_group(&self, tty: File) -> Option<i32> {
        tcgetpgrp(tty).ok().map(Pid::as_raw_pid)
    }

    fn terminal_stream(&self, stream: group::Stream) -> bool {
        match stream {
            group::Stream::Stderr => tcgetpgrp(io::stderr()).is_ok(),
            group::Stream::Stdin => tcgetpgrp(io::stdin()).is_ok(),
            group::Stream::Stdout => tcgetpgrp(io::stdout()).is_ok(),
        }
    }
}

struct LinuxSupervision {
    watched: libc::sigset_t,
    unrestored_stop: Option<UnrestoredStop<io::Error>>,
}

// Keep the libc return and its output storage together. On failure the
// receipt is interpreted immediately, before another call can change errno.
struct LinuxSignalReceipt {
    number: i32,
    info: MaybeUninit<libc::siginfo_t>,
}

impl supervision::SignalReceipt for LinuxSignalReceipt {
    type Error = io::Error;
    type Signal = Signal;

    fn number(&self) -> i32 {
        self.number
    }

    fn last_error(&self) -> io::Error {
        io::Error::last_os_error()
    }

    fn errno(error: &io::Error) -> Option<i32> {
        error.raw_os_error()
    }

    fn named_signal(number: i32) -> Option<Signal> {
        Signal::from_named_raw(number)
    }

    fn code(&self) -> i32 {
        // SAFETY: received calls code only after a successful sigwaitinfo,
        // which initializes this output.
        unsafe { self.info.assume_init_ref().si_code }
    }
}

// Exercise the actual rustix conversion used by the receipt adapter on the
// two supported Linux ABIs. Real-time signals are outside its named set.
#[cfg(kani)]
#[kani::proof]
fn received_signal_numbers_round_trip() {
    use supervision::SignalReceipt;
    let number: i32 = kani::any();
    let named = LinuxSignalReceipt::named_signal(number);
    assert_eq!(
        named.map(Signal::as_raw),
        (1..=31).contains(&number).then_some(number)
    );
}

impl child::WaitError for io::Error {
    fn invalid(reason: child::InvalidWait) -> Self {
        let message = match reason {
            child::InvalidWait::WrongChild => "wait returned a different child",
            child::InvalidWait::UnknownStatus => "unrecognized child wait status",
        };
        Self::new(io::ErrorKind::InvalidData, message)
    }
}

impl supervision::Supervision for LinuxSupervision {
    type Child = std::process::Child;
    type Signal = Signal;
    type Error = io::Error;

    fn wait_raw(&mut self, child: &Self::Child) -> io::Result<Option<(i32, i32)>> {
        let pid = Pid::from_child(child);
        let flags = WaitOptions::NOHANG | WaitOptions::UNTRACED | WaitOptions::CONTINUED;
        let observed = retry_on_intr(|| waitpid(Some(pid), flags))
            .map(|pair| pair.map(|(actual, status)| (actual.as_raw_pid(), status.as_raw())));
        observed.map_err(io::Error::from)
    }

    fn receive(&mut self) -> io::Result<wake::Notice<Delivery<Signal>>> {
        let mut info = MaybeUninit::<libc::siginfo_t>::zeroed();
        // SAFETY: watched is a valid signal set and info is writable. The
        // checked receipt decoder reads the output only on success.
        let number = unsafe { libc::sigwaitinfo(&raw const self.watched, info.as_mut_ptr()) };
        WATCHED.received(
            &LinuxSignalReceipt { number, info },
            libc::EINTR,
            libc::SI_KERNEL,
        )
    }

    fn suspend(&mut self, signal: i32) -> io::Result<()> {
        signals::suspend(&mut LinuxStop::new(signal)).map_err(|failure| {
            let errno = match failure {
                signals::StopFailure::Operation(e) => e,
                signals::StopFailure::Disposition { earlier, restore } => {
                    self.unrestored_stop = Some(UnrestoredStop {
                        signal,
                        error: io::Error::from_raw_os_error(restore),
                    });
                    earlier.unwrap_or(restore)
                }
            };
            io::Error::from_raw_os_error(errno)
        })
    }

    fn forward(&mut self, target: supervision::Target<&Self::Child>, delivery: Delivery<Signal>) {
        let _ = match target {
            supervision::Target::Process(c) => kill_process(Pid::from_child(c), delivery.signal),
            supervision::Target::Group(c) => {
                kill_process_group(Pid::from_child(c), delivery.signal)
            }
        };
    }
}

struct LinuxStop {
    signal: i32,
    only: libc::sigset_t,
}

impl LinuxStop {
    fn new(signal: i32) -> Self {
        // SAFETY: The supervisor supplies a catchable job-control signal.
        let only = unsafe {
            let mut set = std::mem::zeroed();
            libc::sigemptyset(&raw mut set);
            libc::sigaddset(&raw mut set, signal);
            set
        };
        Self { signal, only }
    }
}

impl signals::StopIo for LinuxStop {
    type Action = libc::sigaction;
    type Error = i32;

    fn install_default(&mut self) -> Result<Self::Action, i32> {
        // SAFETY: The initialized buffers are disjoint and the signal is catchable.
        unsafe {
            let mut action: libc::sigaction = std::mem::zeroed();
            action.sa_sigaction = libc::SIG_DFL;
            libc::sigemptyset(&raw mut action.sa_mask);
            let mut saved = std::mem::zeroed();
            check_errno(libc::sigaction(
                self.signal,
                &raw const action,
                &raw mut saved,
            ))?;
            Ok(saved)
        }
    }

    fn raise(&mut self) -> Result<(), i32> {
        // SAFETY: Queue the selected signal while it is blocked.
        check_errno(unsafe { libc::raise(self.signal) })
    }

    fn unblock(&mut self) -> Result<(), i32> {
        // SAFETY: The initialized mask contains only the selected signal.
        check_errno(unsafe {
            libc::sigprocmask(
                libc::SIG_UNBLOCK,
                &raw const self.only,
                std::ptr::null_mut(),
            )
        })
    }

    fn reblock(&mut self) -> Result<(), i32> {
        // SAFETY: The initialized mask contains only the selected signal.
        check_errno(unsafe {
            libc::sigprocmask(libc::SIG_BLOCK, &raw const self.only, std::ptr::null_mut())
        })
    }

    fn restore(&mut self, action: &Self::Action) -> Result<(), i32> {
        // SAFETY: install_default saved this disposition for the same signal.
        check_errno(unsafe { libc::sigaction(self.signal, action, std::ptr::null_mut()) })
    }
}

/// Return the exit code or reset, unblock, and re-raise the terminating
/// signal in the wrapper process. Run this after releasing resources.
#[must_use = "if no signal terminates the wrapper, exit with this status"]
pub fn exit_status(status: ExitStatus) -> i32 {
    completion::propagate(&mut LinuxExit, child::WaitStatus::from_exit_status(status))
}

pub(crate) struct LinuxExit;

impl completion::ExitIo for LinuxExit {
    fn reset(&mut self, signal: i32) {
        // SAFETY: ExitStatus supplies the terminating signal from the wait status.
        unsafe { libc::signal(signal, libc::SIG_DFL) };
    }

    fn unblock(&mut self, signal: i32) {
        // SAFETY: The singleton mask is initialized before it is used.
        unsafe {
            let mut only = std::mem::zeroed();
            libc::sigemptyset(&raw mut only);
            libc::sigaddset(&raw mut only, signal);
            libc::sigprocmask(libc::SIG_UNBLOCK, &raw const only, std::ptr::null_mut());
        }
    }

    fn raise(&mut self, signal: i32) {
        // SAFETY: ExitStatus supplied this signal.
        unsafe { libc::raise(signal) };
    }
}

#[cfg(test)]
mod tests;

#[cfg(kani)]
#[doc(hidden)]
#[path = "../proof/sigwaitinfo.rs"]
pub mod sigwaitinfo_proof;

#[cfg(kani)]
#[path = "../proof/completion_kani.rs"]
mod completion_kani;

#[cfg(kani)]
#[path = "../proof/producer_runner.rs"]
mod producer_runner;
