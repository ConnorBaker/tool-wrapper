use super::*;
use crate::process::{ChildCleanup, reap};
use rustix::{
    io::retry_on_intr,
    process::{Pid, waitpid},
};
use std::cell::Cell;
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::panic::{catch_unwind, panic_any};

thread_local! {
    static UNWIND_AFTER_PROTECT: Cell<bool> = const { Cell::new(false) };
}

#[derive(Debug, PartialEq, Eq)]
struct SignalState {
    blocked: Vec<i32>,
    child_handler: libc::sighandler_t,
    child_flags: libc::c_int,
    child_mask: Vec<i32>,
}

fn signal_state() -> io::Result<SignalState> {
    fn members(set: &libc::sigset_t) -> Vec<i32> {
        (1..=libc::SIGRTMAX())
            // SAFETY: the set is initialized and the signal number is in range.
            .filter(|&signal| unsafe { libc::sigismember(set, signal) } == 1)
            .collect()
    }

    // SAFETY: null new-state pointers request observations only. The output
    // pointers refer to disjoint writable storage.
    unsafe {
        let mut mask = std::mem::zeroed();
        let mut child: libc::sigaction = std::mem::zeroed();
        check(libc::sigprocmask(
            libc::SIG_SETMASK,
            std::ptr::null(),
            &raw mut mask,
        ))?;
        check(libc::sigaction(SIGCHLD, std::ptr::null(), &raw mut child))?;
        Ok(SignalState {
            blocked: members(&mask),
            child_handler: child.sa_sigaction,
            child_flags: child.sa_flags,
            child_mask: members(&child.sa_mask),
        })
    }
}

pub(in crate::process) fn unwind_after_protect() {
    if UNWIND_AFTER_PROTECT.replace(false) {
        panic_any(signal_state().unwrap());
    }
}

#[test]
fn armed_supervision_restores_signals_on_unwind() -> io::Result<()> {
    const ISOLATED: &str = "TOOL_WRAPPER_TEST_ARMED_SUPERVISION_UNWIND";
    const OBSERVED: &str = "observed restored signal state after unwind";
    if std::env::var_os(ISOLATED).is_none() {
        // SIGCHLD disposition is process-wide. Keep other tests outside it.
        let output = Command::new(std::env::current_exe()?)
            .args([
                "--exact",
                "process::linux::tests::armed_supervision_restores_signals_on_unwind",
                "--nocapture",
            ])
            .env(ISOLATED, "1")
            .output()?;
        assert!(output.status.success(), "{output:?}");
        assert!(String::from_utf8_lossy(&output.stdout).contains(OBSERVED));
        return Ok(());
    }

    // SAFETY: this isolated process has no child of its own. The sets and
    // action are initialized, and both signals are valid Linux signal numbers.
    unsafe {
        let mut mask = std::mem::zeroed();
        check(libc::sigemptyset(&raw mut mask))?;
        check(libc::sigaddset(&raw mut mask, libc::SIGALRM))?;
        check(libc::sigprocmask(
            libc::SIG_SETMASK,
            &raw const mask,
            std::ptr::null_mut(),
        ))?;
        let mut action: libc::sigaction = std::mem::zeroed();
        action.sa_sigaction = libc::SIG_IGN;
        action.sa_flags = libc::SA_NOCLDWAIT;
        check(libc::sigemptyset(&raw mut action.sa_mask))?;
        check(libc::sigaddset(&raw mut action.sa_mask, libc::SIGUSR2))?;
        check(libc::sigaction(
            SIGCHLD,
            &raw const action,
            std::ptr::null_mut(),
        ))?;
    }
    let original = signal_state()?;
    assert_eq!(original.blocked, [libc::SIGALRM]);
    assert_eq!(original.child_handler, libc::SIG_IGN);
    assert_eq!(original.child_mask, [libc::SIGUSR2]);
    assert_ne!(original.child_flags & libc::SA_NOCLDWAIT, 0);

    UNWIND_AFTER_PROTECT.set(true);
    let panic = catch_unwind(|| supervise(&mut Command::new("/unused"), None)).unwrap_err();
    let armed = panic
        .downcast::<SignalState>()
        .expect("panic at the armed guard");
    let mut expected_blocked = Vec::from(wake::WATCHED.members());
    expected_blocked.push(libc::SIGALRM);
    expected_blocked.sort_unstable();
    assert_eq!(armed.blocked, expected_blocked);
    assert_eq!(armed.child_handler, libc::SIG_DFL);
    assert_eq!(armed.child_flags & libc::SA_NOCLDWAIT, 0);
    assert_eq!(signal_state()?, original);
    println!("{OBSERVED}");
    Ok(())
}

#[test]
fn fatal_supervision_error_reaps_only_the_owned_child() -> io::Result<()> {
    // Both processes stay alive waiting for their independently held stdin.
    let session = |handle| LinuxChild {
        handle,
        watched: watched_signals(),
        unrestored_stop: None,
    };
    let start = || {
        Command::new("cat")
            .stdin(std::process::Stdio::piped())
            .spawn()
            .map(session)
    };
    let mut sibling = start()?;
    let mut child = start()?;
    let pid = Pid::from_child(&child.handle);
    let fatal = io::Error::from_raw_os_error(libc::EIO);
    let cleanup = reap::finish(&mut child, &fatal);
    assert!(
        matches!(cleanup, ChildCleanup::Reaped(s) if s.into_exit_status().signal() == Some(libc::SIGKILL))
    );
    // Check the kernel before try_wait, which could reap an exited child itself.
    assert_eq!(
        waitpid(Some(pid), WaitOptions::NOHANG).unwrap_err(),
        rustix::io::Errno::CHILD
    );
    // WNOWAIT ensures the kernel has made the status available without
    // consuming it. The cleanup probe itself must preserve this exit word.
    use rustix::process::{WaitId, WaitIdOptions, waitid};
    let mut ended = session(Command::new("sh").args(["-c", "exit 37"]).spawn()?);
    waitid(
        WaitId::Pid(Pid::from_child(&ended.handle)),
        WaitIdOptions::EXITED | WaitIdOptions::NOWAIT,
    )?;
    let cleanup = reap::finish(&mut ended, &fatal);
    assert!(matches!(cleanup, ChildCleanup::Reaped(s) if s.into_exit_status().code() == Some(37)));

    let lost = io::Error::from_raw_os_error(libc::ECHILD);
    let cleanup = reap::finish(&mut sibling, &lost);
    assert!(matches!(cleanup, ChildCleanup::OwnershipLost));
    assert!(sibling.handle.try_wait()?.is_none());
    drop(sibling.handle.stdin.take());
    assert!(sibling.handle.wait()?.success());
    Ok(())
}

#[test]
fn cleanup_treats_a_traced_stop_as_outstanding() -> io::Result<()> {
    use rustix::process::{WaitId, WaitIdOptions, waitid};

    let mut command = Command::new("cat");
    command.stdin(std::process::Stdio::piped());
    // SAFETY: the hook only asks Linux to trace this child after exec.
    unsafe {
        command.pre_exec(|| {
            if libc::ptrace(libc::PTRACE_TRACEME, 0, 0, 0) == -1 {
                return Err(io::Error::last_os_error());
            }
            Ok(())
        });
    }
    let mut child = LinuxChild {
        handle: command.spawn()?,
        watched: watched_signals(),
        unrestored_stop: None,
    };
    let pid = Pid::from_child(&child.handle);
    let stopped = waitid(
        WaitId::Pid(pid),
        WaitIdOptions::STOPPED | WaitIdOptions::NOWAIT,
    )?;
    assert!(stopped.is_some_and(|status| status.trapped()));
    let report = reap::finish(&mut child, &io::Error::from_raw_os_error(libc::EIO));
    let after = waitpid(Some(pid), WaitOptions::NOHANG);
    if matches!(after, Ok(None)) || matches!(after, Ok(Some((_, word))) if word.stopped()) {
        let _ = kill_process(pid, Signal::KILL);
        let _ = retry_on_intr(|| waitpid(Some(pid), WaitOptions::empty()));
    }
    assert!(
        matches!(report, ChildCleanup::Reaped(status) if status.into_exit_status().signal() == Some(libc::SIGKILL))
    );
    assert_eq!(after.unwrap_err(), rustix::io::Errno::CHILD);
    Ok(())
}

#[test]
fn sigwait_receipt_preserves_a_thread_directed_signal() -> io::Result<()> {
    use signals::SignalIo;

    // The thread owns the signal and its mask until it exits.
    let received = std::thread::spawn(|| -> io::Result<_> {
        // SAFETY: The set is writable and SIGUSR1 is a valid signal number.
        let watched = unsafe {
            let mut set = std::mem::zeroed();
            check(libc::sigemptyset(&raw mut set))?;
            check(libc::sigaddset(&raw mut set, libc::SIGUSR1))?;
            set
        };
        LinuxSignalIo.block(&watched)?;
        // SAFETY: SIGUSR1 is blocked on this thread. raise targets this thread.
        assert_eq!(unsafe { libc::raise(libc::SIGUSR1) }, 0);
        receive_signal(&watched)
    })
    .join()
    .unwrap()?;
    assert!(matches!(
        received,
        wake::Notice::Signal(Delivery {
            signal: Signal::USR1,
            kind: supervision::SignalKind::Other,
            from_kernel: false,
        })
    ));
    Ok(())
}
