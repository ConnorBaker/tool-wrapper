//! Linux adapters for launch, job control, and signal termination.

use super::{
    RunReport, UnrestoredStop, child, completion, group, launch, reap, signals, stdio, supervision,
    wake,
};
use libc::SIGCHLD;
use rustix::io::retry_on_intr;
use rustix::process::{Pid, Signal, WaitOptions, kill_process, kill_process_group, waitpid};
use rustix::termios::tcgetpgrp;
use std::fs::{File, OpenOptions};
use std::io;
use std::mem::MaybeUninit;
use std::os::unix::{fs::OpenOptionsExt, process::CommandExt};
use std::process::Command;
use supervision::{Delivery, WatchedSignals};

#[cfg(kani)]
#[path = "../../proof/producer_runner.rs"]
mod producer_runner;

pub(super) fn supervise(command: &mut Command, lease: Option<&File>) -> RunReport {
    launch::run(
        &mut LinuxLaunch { saved: None },
        command,
        lease,
        &mut LinuxSignalIo,
        rustix::process::getpid().as_raw_pid(),
        &watched_signals(),
    )
}

const WATCHED: WatchedSignals = WatchedSignals {
    child: libc::SIGCHLD,
    cont: libc::SIGCONT,
    stop: [libc::SIGTSTP, libc::SIGTTIN, libc::SIGTTOU],
    interrupt_quit: [libc::SIGINT, libc::SIGQUIT],
    ordinary: [libc::SIGHUP, libc::SIGTERM, libc::SIGUSR1, libc::SIGUSR2],
};

pub(super) fn watched_signals() -> libc::sigset_t {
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

struct LinuxLaunch {
    saved: Option<launch::ChildSetup<libc::sigset_t, libc::sigaction>>,
}

impl launch::Parent for LinuxLaunch {
    type Mask = libc::sigset_t;
    type Action = libc::sigaction;
    type Child = LinuxChild;
    type Command = Command;
    type Error = io::Error;
    type Signals = LinuxSignalIo;

    fn protect(&mut self, setup: launch::ChildSetup<Self::Mask, Self::Action>) {
        self.saved = Some(setup);
    }

    fn select_group(&mut self) -> group::Group {
        group::choose(self)
    }

    fn configure(&mut self, command: &mut Command, group: group::Group) {
        command.process_group(group.argument());
    }

    fn attach_lease(&mut self, command: &mut Command, file: &File) -> io::Result<()> {
        crate::files::inheritance::attach_lease(&mut crate::files::LinuxDescriptors, command, file)
    }

    fn install(
        &mut self,
        command: &mut Command,
        setup: launch::ChildSetup<Self::Mask, Self::Action>,
    ) {
        // SAFETY: the hook owns its copies of the saved signal state and uses
        // only the parent-death prctl, getppid, signal-state syscalls and _exit.
        unsafe {
            command.pre_exec(move || {
                match launch::before_exec(&mut LinuxParentDeath, &mut LinuxSignalIo, &setup)? {
                    launch::ChildStep::Exec => Ok(()),
                    launch::ChildStep::Exit(code) => libc::_exit(code),
                }
            });
        }
    }

    fn spawn(
        &mut self,
        command: &mut Command,
        watched: &Self::Mask,
        _: &mut Self::Signals,
    ) -> io::Result<Self::Child> {
        let mut handle = stdio::spawn(command)?;
        drop(handle.stdin.take());
        Ok(LinuxChild {
            handle,
            watched: *watched,
            unrestored_stop: None,
        })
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
        _: &mut Self::Signals,
    ) -> Option<UnrestoredStop<io::Error>> {
        drop(child.handle);
        child.unrestored_stop
    }

    fn release(&mut self, _: &Self::Signals) {
        self.saved = None;
    }
}

impl Drop for LinuxLaunch {
    fn drop(&mut self) {
        // The verified driver handles every ordinary return. Preserve restoration
        // during unwinding after the saved state has been installed.
        if let Some(setup) = self.saved.take() {
            let _ = setup.restore(&mut LinuxSignalIo);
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
) -> (io::Result<()>, super::SignalRestoration<io::Error>) {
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

impl group::Terminal for LinuxLaunch {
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

struct LinuxChild {
    handle: std::process::Child,
    watched: libc::sigset_t,
    unrestored_stop: Option<UnrestoredStop<io::Error>>,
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

fn owned_wait(pid: Pid, flags: WaitOptions) -> rustix::io::Result<Option<(i32, i32)>> {
    waitpid(Some(pid), flags)
        .map(|pair| pair.map(|(actual, status)| (actual.as_raw_pid(), status.as_raw())))
}

impl supervision::DirectChild for LinuxChild {
    type Signal = Signal;
    type Error = io::Error;

    fn pid(&self) -> i32 {
        Pid::from_child(&self.handle).as_raw_pid()
    }

    fn has_output_pipes(&self) -> bool {
        self.handle.stdout.is_some() || self.handle.stderr.is_some()
    }

    fn wait_raw(&mut self) -> io::Result<Option<(i32, i32)>> {
        let pid = Pid::from_child(&self.handle);
        let flags = WaitOptions::NOHANG | WaitOptions::UNTRACED | WaitOptions::CONTINUED;
        let observed = retry_on_intr(|| owned_wait(pid, flags));
        observed.map_err(io::Error::from)
    }

    fn receive(&mut self) -> io::Result<wake::Notice<Delivery<Signal>>> {
        receive_signal(&self.watched)
    }

    fn suspend(&mut self, signal: i32) -> io::Result<()> {
        suspend_linux(signal, &mut self.unrestored_stop)
    }

    fn forward(&mut self, target: supervision::Target, delivery: Delivery<Signal>) {
        let pid = Pid::from_child(&self.handle);
        let _ = match target {
            supervision::Target::Process => kill_process(pid, delivery.signal),
            // kill(-1, ...) broadcasts to eligible processes.
            supervision::Target::Group if pid == Pid::INIT => return,
            supervision::Target::Group => kill_process_group(pid, delivery.signal),
        };
    }

    fn lost_child(error: &io::Error) -> bool {
        error.raw_os_error() == Some(libc::ECHILD)
    }

    fn no_such_process(error: &io::Error) -> bool {
        error.raw_os_error() == Some(libc::ESRCH)
    }

    fn poll(&mut self, _: &io::Error) -> io::Result<Option<child::WaitStatus>> {
        let pid = Pid::from_child(&self.handle);
        let observed = owned_wait(pid, WaitOptions::NOHANG).map_err(io::Error::from);
        reap::terminal(pid.as_raw_pid(), observed)
    }

    fn terminate(&mut self) -> io::Result<()> {
        kill_process(Pid::from_child(&self.handle), Signal::KILL).map_err(io::Error::from)
    }

    fn reap(&mut self) -> io::Result<child::WaitStatus> {
        let pid = Pid::from_child(&self.handle);
        loop {
            let observed = retry_on_intr(|| owned_wait(pid, WaitOptions::empty()));
            if let Some(status) =
                reap::terminal(pid.as_raw_pid(), observed.map_err(io::Error::from))?
            {
                return Ok(status);
            }
        }
    }
}

pub(super) fn receive_signal(
    watched: &libc::sigset_t,
) -> io::Result<wake::Notice<Delivery<Signal>>> {
    let mut info = MaybeUninit::<libc::siginfo_t>::zeroed();
    // SAFETY: watched is a valid signal set and info is writable.
    let number = unsafe { libc::sigwaitinfo(watched, info.as_mut_ptr()) };
    match check_errno(number) {
        Err(libc::EINTR) => return Ok(wake::Notice::Retry),
        Err(error) => return Err(io::Error::from_raw_os_error(error)),
        Ok(()) => (),
    }
    let Some(signal) = Signal::from_named_raw(number) else {
        return Ok(wake::Notice::Retry);
    };
    // SAFETY: A successful sigwaitinfo initialized the receipt.
    let from_kernel = unsafe { info.assume_init_ref().si_code } == libc::SI_KERNEL;
    Ok(WATCHED.classify(number, signal, from_kernel))
}

pub(super) fn suspend_linux(
    signal: i32,
    unrestored_stop: &mut Option<UnrestoredStop<io::Error>>,
) -> io::Result<()> {
    signals::suspend(&mut LinuxStop::new(signal)).map_err(|failure| {
        let errno = match failure {
            signals::StopFailure::Operation(e) => e,
            signals::StopFailure::Disposition { earlier, restore } => {
                *unrestored_stop = Some(UnrestoredStop {
                    signal,
                    error: io::Error::from_raw_os_error(restore),
                });
                earlier.unwrap_or(restore)
            }
        };
        io::Error::from_raw_os_error(errno)
    })
}

#[cfg(not(kani))]
use libc::syscall as stop_syscall_abi;

#[cfg(kani)]
unsafe extern "C" {
    fn stop_syscall_abi(
        number: libc::c_long,
        a: libc::c_long,
        b: libc::c_long,
        c: libc::c_long,
        d: libc::c_long,
        e: libc::c_long,
        f: libc::c_long,
    ) -> libc::c_long;
}

fn stop_syscall(number: libc::c_long, args: [libc::c_long; 3]) -> Result<libc::c_long, i32> {
    let zero = 0 as libc::c_long;
    // SAFETY: The stop adapter uses the Linux getpid, gettid and tgkill
    // signatures. Unused argument registers are filled with zero.
    let raw = unsafe { stop_syscall_abi(number, args[0], args[1], args[2], zero, zero, zero) };
    check_errno(raw as libc::c_int)?;
    Ok(raw)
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
        let pid = stop_syscall(libc::SYS_getpid, [0; 3])?;
        let tid = stop_syscall(libc::SYS_gettid, [0; 3])?;
        stop_syscall(libc::SYS_tgkill, [pid, tid, self.signal as libc::c_long])?;
        Ok(())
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

pub(super) struct LinuxExit;

impl completion::ExitIo for LinuxExit {
    fn reset(&mut self, signal: i32) {
        // SAFETY: The wait decoder supplies the terminating signal number.
        unsafe { libc::signal(signal, libc::SIG_DFL) };
    }

    fn unblock(&mut self, signal: i32) -> bool {
        // SAFETY: The singleton mask is initialized before it is used.
        unsafe {
            let mut only = std::mem::zeroed();
            libc::sigemptyset(&raw mut only);
            if libc::sigaddset(&raw mut only, signal) != 0 {
                return false;
            }
            libc::sigprocmask(libc::SIG_UNBLOCK, &raw const only, std::ptr::null_mut());
        }
        true
    }

    fn raise(&mut self, signal: i32) {
        // SAFETY: The singleton mask admitted this signal number.
        unsafe { libc::raise(signal) };
    }
}

#[cfg(test)]
mod tests;
