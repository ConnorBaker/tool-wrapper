use super::*;
use crate::process::ChildCleanup;
use std::os::unix::process::ExitStatusExt;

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
