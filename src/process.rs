//! Launch an adjacent or configured executable while preserving caller state.

mod invocation;
pub use invocation::{CallerState, Invocation, caller_state, save_invocation, wrapper_main};

use crate::artifact::Artifact;
use crate::files::{GeneratedFile, InputFiles};
#[cfg(feature = "publish")]
use crate::output::PendingOutput;
use crate::scratch::ScratchDirectory;
use libc::SIGCHLD;
use rustix::io::{FdFlags, retry_on_intr};
use rustix::process::{Pid, Signal, WaitOptions, kill_process, kill_process_group, waitpid};
use rustix::termios::tcgetpgrp;
use std::borrow::Cow;
use std::ffi::{OsStr, OsString};
use std::fs::{File, OpenOptions};
use std::io::{self, Write};
use std::mem::MaybeUninit;
use std::os::fd::AsRawFd;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::OpenOptionsExt;
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus};

const LAUNCH_FAILED: i32 = 127;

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

/// What happened when a supervised command was launched.
pub enum RunOutcome {
    /// The command started and was reaped, with its actual exit status.
    Exited(ExitStatus),
    /// Spawning the command or running a pre-exec hook failed.
    LaunchFailed(io::Error),
}

/// The installed wrapper, vendor executable, caller arguments, and staged inputs.
pub struct Tool {
    name: Cow<'static, OsStr>,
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
        if let Some(prepared) = prepared {
            self.args = prepared.args;
            self.inputs.append(prepared.inputs);
        }
        self
    }

    /// Prepare a command with inherited standard I/O and the staged files
    /// required by the arguments. Descriptors closed at wrapper startup stay
    /// closed in the child, even if the command is later configured to redirect them.
    pub fn command(&self, args: &[Argument]) -> Command {
        self.command_from(args.iter().map(Vec::as_slice))
    }

    /// Configure a command from borrowed argument bytes. This accepts
    /// composed iterators without copying the arguments into a temporary list.
    pub fn command_from<'a>(&self, args: impl IntoIterator<Item = &'a [u8]>) -> Command {
        let mut command = self.vendor_command();
        command.args(args.into_iter().map(OsStr::from_bytes));
        command
    }

    fn vendor_command(&self) -> Command {
        let mut command = Command::new(&self.vendor);
        command.arg0(&self.argv0);
        caller_state().restore(&mut command);
        if self.inputs.len() != 0 {
            let inputs = self.inputs.clone();
            // SAFETY: fcntl is async-signal-safe. The captured files stay open
            // for the lifetime of the command.
            unsafe {
                command.pre_exec(move || inputs.set_flags(FdFlags::empty()));
            }
        }
        command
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

    fn launch_failed(&self, program: &OsStr, error: &io::Error) -> i32 {
        let _ = writeln!(
            io::stderr().lock(),
            "{} wrapper: error: exec {}: {error}",
            self.name.to_string_lossy(),
            Path::new(program).display()
        );
        LAUNCH_FAILED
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
    /// On failure, returns 127. Pre-exec hooks may have already changed the
    /// wrapper's standard descriptors and signal dispositions. Return the
    /// status from the adapter so the wrapper exits with it.
    #[must_use = "return the failed-exec status from the adapter"]
    pub fn exec(&self, mut command: Command) -> i32 {
        let error = command.exec();
        // A failed exec may have cleared CLOEXEC in this process.
        let _ = self.inputs.set_flags(FdFlags::CLOEXEC);
        // Exec may also have reset SIGPIPE. An unread stderr pipe must not
        // kill the wrapper while it reports the failure and returns its status.
        if invocation::ignore_sigpipe().is_err() {
            return LAUNCH_FAILED;
        }
        self.launch_failed(command.get_program(), &error)
    }

    /// Run with the current arguments and propagate the tool's exit code or terminating signal.
    ///
    /// # Errors
    /// Returns supervision errors from [`Self::run`]. Launch failure is reported as status 127.
    pub fn supervise(&self) -> io::Result<i32> {
        self.run(self.command(&self.args), None).map(exit_status)
    }

    /// Run and reap a child, reporting launch failure to stderr as status 127.
    ///
    /// See [`Self::run_command`] for signal forwarding and reaping requirements.
    ///
    /// # Errors
    /// Returns errors from supervision.
    pub fn run(&self, mut command: Command, lease: Option<&File>) -> io::Result<ExitStatus> {
        match Self::supervise_command(&mut command, lease)? {
            RunOutcome::Exited(status) => Ok(status),
            RunOutcome::LaunchFailed(error) => Ok(ExitStatus::from_raw(
                self.launch_failed(command.get_program(), &error) << 8,
            )),
        }
    }

    /// Run and reap a child while forwarding cancellation signals.
    ///
    /// Call this from a single-threaded wrapper that owns child reaping. It
    /// temporarily changes the process's SIGCHLD disposition and waits for
    /// blocked signals on the calling thread. The wrapped program may start
    /// its own threads and subprocesses. This method waits for the direct child.
    /// An optional scratch lease is inherited by the child and its descendants.
    /// An implicit stdin pipe is closed before waiting. For stdout and stderr,
    /// redirect to a file or pass a pipe writer whose reader is drained
    /// concurrently. Implicit output pipes are detected after spawn, at which
    /// point the direct child is killed and reaped.
    ///
    /// # Errors
    /// Returns `InvalidInput` for an implicit output pipe, or errors from
    /// signal setup, waiting, or job control. If the command fails to launch,
    /// returns [`RunOutcome::LaunchFailed`].
    pub fn run_command(mut command: Command, lease: Option<&File>) -> io::Result<RunOutcome> {
        Self::supervise_command(&mut command, lease)
    }

    fn supervise_command(command: &mut Command, lease: Option<&File>) -> io::Result<RunOutcome> {
        let mask = SignalMask::block()?;
        let shared_group = shares_terminal_job();
        if !shared_group {
            command.process_group(0);
        }
        let original = mask.original;
        let original_child = mask.original_child;
        let parent = rustix::process::getpid();
        let lease = lease.map(AsRawFd::as_raw_fd);
        // SAFETY: the closure uses only async-signal-safe system calls and
        // constructs errors from errno. Captured descriptors stay open until spawn returns.
        unsafe {
            command.pre_exec(move || {
                rustix::process::set_parent_process_death_signal(Some(Signal::KILL))?;
                if rustix::process::getppid() != Some(parent) {
                    libc::_exit(127);
                }
                if let Some(lease) = lease {
                    // Keep the open file description alive without using stdio.
                    check(libc::fcntl(lease, libc::F_DUPFD, libc::STDERR_FILENO + 1))?;
                }
                restore_signals(&original, &original_child)
            });
        }
        let mut child = match command.spawn() {
            Ok(child) => child,
            Err(error) => return Ok(RunOutcome::LaunchFailed(error)),
        };
        drop(child.stdin.take());
        if child.stdout.is_some() || child.stderr.is_some() {
            child.kill()?;
            child.wait()?;
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "supervision requires caller-owned stdout and stderr redirections",
            ));
        }
        let pid = Pid::from_child(&child);
        let forward = if shared_group {
            kill_process
        } else {
            kill_process_group
        };
        let mut job = JobControl::default();
        loop {
            if let Some(status) = job.poll(pid)? {
                return Ok(RunOutcome::Exited(status));
            }
            // The group's stop signal and the child's wait status can arrive in
            // either order. An unrelated child stop consumes an earlier request.
            if let Some(cause) = job.stopped_by
                && let Some(request) = job.requested.take()
                && cause == request.as_raw()
            {
                suspend(request)?;
            }
            let mut info = MaybeUninit::<libc::siginfo_t>::zeroed();
            // SAFETY: the signal set is blocked and sigwaitinfo initializes info on success.
            let signal = unsafe { libc::sigwaitinfo(&raw const mask.watched, info.as_mut_ptr()) };
            if signal < 0 {
                let error = io::Error::last_os_error();
                if error.kind() == io::ErrorKind::Interrupted {
                    continue;
                }
                return Err(error);
            }
            // SAFETY: sigwaitinfo succeeded, so it initialized the signal information.
            let origin = unsafe { info.assume_init().si_code };
            let Some(signal) = Signal::from_named_raw(signal) else {
                continue;
            };
            match signal {
                Signal::CHILD => continue,
                Signal::TSTP | Signal::TTIN | Signal::TTOU => job.requested = Some(signal),
                Signal::CONT => {
                    job.requested = None;
                    if shared_group {
                        if let Some(status) = job.poll(pid)? {
                            return Ok(RunOutcome::Exited(status));
                        }
                        if job.stopped_by.is_none() {
                            continue;
                        }
                    }
                }
                _ => {}
            }
            if !shared_group || origin != libc::SI_KERNEL {
                let _ = forward(pid, signal);
            }
        }
    }

    /// Run a command and call `complete` if it exits successfully. Release the
    /// optional scratch directory before completion or propagation of the exit
    /// status. On failure, drop the callback before propagating the status so
    /// its captured resources can be released.
    ///
    /// # Errors
    /// Returns errors from [`Self::run`] or from the completion callback.
    pub fn run_then(
        &self,
        command: Command,
        scratch: Option<ScratchDirectory>,
        complete: impl FnOnce() -> io::Result<()>,
    ) -> io::Result<i32> {
        let status = self.run(command, scratch.as_ref().and_then(ScratchDirectory::lease))?;
        drop(scratch);
        if status.success() {
            complete()?;
        } else {
            drop(complete);
        }
        Ok(exit_status(status))
    }

    /// Run a producer against a private output path, then publish its edited file.
    ///
    /// # Errors
    /// Returns staging, command preparation, supervision, or publication
    /// errors. A nonzero producer status is propagated without publishing.
    #[cfg(feature = "publish")]
    pub fn publish_output(
        &self,
        destination: &Path,
        command: impl FnOnce(&Path) -> io::Result<Command>,
        edit: impl FnOnce(&mut Artifact<'_>) -> io::Result<()>,
    ) -> io::Result<i32> {
        let pending = PendingOutput::new(destination)?;
        self.run_then(command(pending.path())?, None, || pending.publish(edit))
    }

    /// Edit a freshly generated output after a successful run. Relative
    /// paths are interpreted in the command's working directory.
    ///
    /// # Errors
    ///
    /// The output must satisfy [`GeneratedFile`]'s path and file requirements.
    /// Returns errors from output inspection, supervision, or editing. A
    /// nonzero vendor exit is propagated as a status without running the editor.
    pub fn edit_output(
        &self,
        command: Command,
        output: PathBuf,
        edit: impl FnOnce(&mut Artifact<'_>) -> io::Result<()>,
    ) -> io::Result<i32> {
        let path = match command.get_current_dir() {
            Some(directory) if output.is_relative() && !output.as_os_str().is_empty() => {
                directory.join(output)
            }
            _ => output,
        };
        let output = GeneratedFile::new(path)?;
        self.run_then(command, None, || {
            output.edit(&self.name.to_string_lossy(), edit)
        })
    }
}

struct SignalMask {
    watched: libc::sigset_t,
    original: libc::sigset_t,
    original_child: libc::sigaction,
}

impl SignalMask {
    fn block() -> io::Result<Self> {
        // SAFETY: All-zero sigset_t storage is valid for both libc targets.
        // Zero original before the kernel writes its (possibly smaller) mask.
        unsafe {
            let mut watched = std::mem::zeroed();
            let mut original = std::mem::zeroed();
            libc::sigemptyset(&raw mut watched);
            for signal in [
                Signal::HUP,
                Signal::INT,
                Signal::QUIT,
                Signal::TERM,
                Signal::USR1,
                Signal::USR2,
                Signal::TSTP,
                Signal::TTIN,
                Signal::TTOU,
                Signal::CONT,
                Signal::CHILD,
            ] {
                libc::sigaddset(&raw mut watched, signal.as_raw());
            }
            check(libc::sigprocmask(
                libc::SIG_BLOCK,
                &raw const watched,
                &raw mut original,
            ))?;
            // SIG_IGN or SA_NOCLDWAIT inherited by the supervisor would
            // cause the kernel to reap the vendor before we can wait for it.
            let mut action: libc::sigaction = std::mem::zeroed();
            action.sa_sigaction = libc::SIG_DFL;
            libc::sigemptyset(&raw mut action.sa_mask);
            let mut original_child = std::mem::zeroed();
            if let Err(error) = check(libc::sigaction(
                SIGCHLD,
                &raw const action,
                &raw mut original_child,
            )) {
                libc::sigprocmask(libc::SIG_SETMASK, &raw const original, std::ptr::null_mut());
                return Err(error);
            }
            Ok(Self {
                watched,
                original,
                original_child,
            })
        }
    }
}

impl Drop for SignalMask {
    fn drop(&mut self) {
        let _ = restore_signals(&self.original, &self.original_child);
    }
}

fn restore_signals(mask: &libc::sigset_t, child: &libc::sigaction) -> io::Result<()> {
    // SAFETY: SignalMask saved both values before changing them.
    unsafe {
        let action = check(libc::sigaction(SIGCHLD, child, std::ptr::null_mut()));
        let mask = check(libc::sigprocmask(
            libc::SIG_SETMASK,
            mask,
            std::ptr::null_mut(),
        ));
        action.and(mask)
    }
}

fn check(result: libc::c_int) -> io::Result<()> {
    if result < 0 {
        Err(io::Error::last_os_error())
    } else {
        Ok(())
    }
}

fn shares_terminal_job() -> bool {
    OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOCTTY)
        .open("/dev/tty")
        .is_ok_and(|tty| {
            tcgetpgrp(tty) == Ok(rustix::process::getpgrp())
                // A shell job can be foregrounded after it starts. Keep
                // interactive streams in the shell's job process group.
                || tcgetpgrp(io::stderr()).is_ok()
                || tcgetpgrp(io::stdin()).is_ok()
                || tcgetpgrp(io::stdout()).is_ok()
        })
}

#[derive(Default)]
struct JobControl {
    stopped_by: Option<i32>,
    requested: Option<Signal>,
}

impl JobControl {
    fn poll(&mut self, pid: Pid) -> io::Result<Option<ExitStatus>> {
        let flags = WaitOptions::NOHANG | WaitOptions::UNTRACED | WaitOptions::CONTINUED;
        if let Some((_, status)) = retry_on_intr(|| waitpid(Some(pid), flags))? {
            if let Some(signal) = status.stopping_signal() {
                self.stopped_by = Some(signal);
            } else if status.continued() {
                self.stopped_by = None;
                self.requested = None;
            } else {
                return Ok(Some(ExitStatus::from_raw(status.as_raw())));
            }
        }
        Ok(None)
    }
}

fn suspend(signal: Signal) -> io::Result<()> {
    // SAFETY: The signal is one of the catchable job-control stops. Queue
    // it while blocked, then unblock only that signal to stop with its
    // original number. On resume, restore the disposition and mask.
    unsafe {
        let signal = signal.as_raw();
        let mut action: libc::sigaction = std::mem::zeroed();
        action.sa_sigaction = libc::SIG_DFL;
        libc::sigemptyset(&raw mut action.sa_mask);
        let mut original = std::mem::zeroed();
        check(libc::sigaction(
            signal,
            &raw const action,
            &raw mut original,
        ))?;
        let mut only = std::mem::zeroed();
        libc::sigemptyset(&raw mut only);
        libc::sigaddset(&raw mut only, signal);
        let stopped = check(libc::raise(signal)).and_then(|()| {
            check(libc::sigprocmask(
                libc::SIG_UNBLOCK,
                &raw const only,
                std::ptr::null_mut(),
            ))
        });
        let blocked = check(libc::sigprocmask(
            libc::SIG_BLOCK,
            &raw const only,
            std::ptr::null_mut(),
        ));
        let restored = check(libc::sigaction(
            signal,
            &raw const original,
            std::ptr::null_mut(),
        ));
        stopped.and(blocked).and(restored)
    }
}

/// Return the exit code or reset, unblock, and re-raise the terminating
/// signal in the wrapper process. Run this after releasing resources.
#[must_use = "if no signal terminates the wrapper, exit with this status"]
pub fn exit_status(status: ExitStatus) -> i32 {
    if let Some(signal) = status.signal() {
        // SAFETY: status supplies a valid signal number.
        unsafe {
            libc::signal(signal, libc::SIG_DFL);
            let mut only = std::mem::zeroed();
            libc::sigemptyset(&raw mut only);
            libc::sigaddset(&raw mut only, signal);
            libc::sigprocmask(libc::SIG_UNBLOCK, &raw const only, std::ptr::null_mut());
            libc::raise(signal);
        }
        return 128 + signal;
    }
    status.code().unwrap_or(1)
}

#[cfg(test)]
mod tests;
