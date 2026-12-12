use super::*;
use std::{
    env, fs,
    os::unix::{ffi::OsStringExt, process::ExitStatusExt},
};

const PROBE: [&str; 2] = ["--exact", "process::tests::probe_staged_input"];
const STAGED_PATH: &str = "TOOL_WRAPPER_TEST_STAGED_PATH";
const EXPECT_STAGED: &str = "TOOL_WRAPPER_TEST_EXPECT_STAGED";
const INSTALLED: &str = "/adjacent/probe";

#[test]
fn probe_staged_input() -> io::Result<()> {
    let Some(path) = env::var_os(STAGED_PATH) else {
        return Ok(());
    };
    let present = fs::read_link(&path)
        .is_ok_and(|link| link.as_os_str().as_bytes() == b"/memfd:descriptor-isolation (deleted)");
    assert_eq!(present, env::var_os(EXPECT_STAGED).is_some());
    if present {
        assert_eq!(fs::read(path)?, b"staged input");
        let argv0 = env::args_os().next().unwrap();
        assert_eq!(argv0, OsStr::new(INSTALLED));
    }
    Ok(())
}

#[test]
fn the_relocated_vendor_inherits_the_installed_name_and_staged_input() -> io::Result<()> {
    let mut inputs = InputFiles::default();
    let path = OsString::from_vec(
        inputs
            .stage(c"descriptor-isolation", b"staged input")
            .map_err(|e| e.source)?,
    );
    let executable = env::current_exe()?;
    let mut tool = Tool {
        name: OsString::from("probe"),
        args: Vec::new(),
        launcher_options: Vec::new(),
        argv0: OsString::from("some name"),
        installed: PathBuf::from(INSTALLED),
        vendor: PathBuf::from("/adjacent/.probe-wrapped"),
        inputs: InputFiles::default(),
    };
    tool = tool.with_prepared_args(Some(PreparedArgs::new(
        PROBE.map(|arg| arg.as_bytes().to_vec()).into(),
        inputs,
    )));
    tool.set_vendor(executable.clone());
    assert_eq!(tool.installed_path(), Path::new(INSTALLED));
    assert_eq!(tool.argv0(), OsStr::new("some name"));
    tool.use_installed_name();
    let mut prepared = tool.command(&tool.args);
    let another = tool.command(&tool.args);
    let id = crate::files::file_identity(&fs::metadata(&path)?);
    drop(tool);
    drop(another);
    let unrelated = Command::new(executable)
        .args(PROBE)
        .env(STAGED_PATH, &path)
        .env_remove(EXPECT_STAGED)
        .output()?;
    assert!(unrelated.status.success(), "{unrelated:?}");
    prepared.env(STAGED_PATH, &path).env(EXPECT_STAGED, "");
    for _ in 0..2 {
        let result = prepared.output()?;
        assert!(result.status.success(), "{result:?}");
        assert_eq!(crate::files::file_identity(&fs::metadata(&path)?), id);
    }
    drop(prepared);
    assert!(!fs::metadata(&path).is_ok_and(|info| crate::files::file_identity(&info) == id));
    Ok(())
}

#[test]
fn lease_stays_locked_until_the_command_releases_its_duplicate() -> io::Result<()> {
    const ISOLATED: &str = "TOOL_WRAPPER_TEST_LEASE_LIFETIME";
    if env::var_os(ISOLATED).is_none() {
        // A sibling test can fork while the duplicate is live. Until exec,
        // that child also owns a reference to the locked description.
        let output = Command::new(env::current_exe()?)
            .args([
                "--exact",
                "process::tests::lease_stays_locked_until_the_command_releases_its_duplicate",
            ])
            .env(ISOLATED, "1")
            .output()?;
        assert!(output.status.success(), "{output:?}");
        return Ok(());
    }
    let directory = tempfile::tempdir()?;
    let source = File::open(directory.path())?;
    let probe = File::open(directory.path())?;
    source.lock()?;
    let mut command = Command::new("/unused");
    crate::files::inheritance::attach_lease(
        &mut crate::files::LinuxDescriptors,
        &mut command,
        &source,
    )?;
    drop(source);
    assert!(matches!(
        probe.try_lock(),
        Err(fs::TryLockError::WouldBlock)
    ));
    drop(command);
    probe.try_lock()?;
    Ok(())
}

#[test]
fn supervised_launch_results() -> io::Result<()> {
    const OUTCOMES: &str = "TOOL_WRAPPER_TEST_LAUNCH_OUTCOMES";
    if env::var_os(OUTCOMES).is_none() {
        let output = Command::new(env::current_exe()?)
            .args([
                "--exact",
                "process::tests::supervised_launch_results",
                "--test-threads=1",
            ])
            .env(OUTCOMES, "1")
            .output()?;
        assert!(output.status.success(), "{output:?}");
        return Ok(());
    }
    let mut fails = Command::new(env::current_exe()?);
    // SAFETY: constructing an OS error from a fixed errno is async-signal-safe.
    unsafe { fails.pre_exec(|| Err(io::Error::from_raw_os_error(libc::EACCES))) };
    let RunOutcome::LaunchFailed(error) = Tool::run_command(fails, None).outcome else {
        panic!("expected a pre-exec failure")
    };
    assert_eq!(error.raw_os_error(), Some(libc::EACCES));
    let mut child = Command::new(env::current_exe()?);
    child
        .args(["--exact", "process::tests::returns_127"])
        .env("TOOL_WRAPPER_TEST_EXIT_127", "1");
    let RunOutcome::Exited(status) = Tool::run_command(child, None).outcome else {
        panic!("expected a process exit")
    };
    assert_eq!(status.into_exit_status().code(), Some(127));
    let code = wrapper_main(
        Invocation::Standalone(Some("producer")),
        check_output_producers,
    );
    assert_eq!(code, std::process::ExitCode::SUCCESS);
    Ok(())
}

// The calling test has its own process for signal supervision.
fn check_output_producers(tool: Tool) -> io::Result<i32> {
    let directory = tempfile::tempdir()?;
    let output = directory.path().join("result");
    fs::write(&output, b"original")?;

    let sh = |script: &str, path: &Path| {
        let mut command = Command::new("sh");
        command.args(["-c", script, "producer"]).arg(path);
        command.current_dir(directory.path());
        command
    };
    use crate::files::DirectEditOutcome;
    let result = PathBuf::from("result");
    let outcome = tool
        .edit_output(
            sh("printf partial > \"$1\"; exit 127", &result),
            result.clone(),
            |_| panic!("edited after a failed producer"),
        )
        .map_err(io::Error::other)?;
    assert!(
        matches!(outcome, DirectEditOutcome::ProducerReturned(RunReport { outcome: RunOutcome::Exited(s), .. }) if s.into_exit_status().code() == Some(127))
    );
    assert_eq!(fs::read(&output)?, b"partial");

    let outcome = tool
        .edit_output(sh("printf generated > \"$1\"", &result), result, |file| {
            file.write(0, b"G")
        })
        .map_err(io::Error::other)?;
    assert!(matches!(outcome, DirectEditOutcome::Edited));
    assert_eq!(fs::read(&output)?, b"Generated");

    let missing = tool.edit_output(
        Command::new(directory.path().join("missing-producer")),
        output.clone(),
        |_| panic!("edited after exec failed"),
    );
    assert!(
        matches!(missing, Ok(DirectEditOutcome::ProducerReturned(RunReport { outcome: RunOutcome::LaunchFailed(e), .. })) if e.raw_os_error() == Some(libc::ENOENT))
    );

    let signaled = tool
        .edit_output(sh("kill -TERM $$", &output), output.clone(), |_| {
            panic!("edited after producer signal death")
        })
        .map_err(io::Error::other)?;
    assert!(
        matches!(signaled, DirectEditOutcome::ProducerReturned(RunReport { outcome: RunOutcome::Exited(s), .. }) if s.into_exit_status().signal() == Some(libc::SIGTERM))
    );

    #[cfg(feature = "publish")]
    {
        use crate::output::{
            PublicationOperation, PublishError, PublishOutcome, StagingCleanup, UnpublishedCause,
        };
        let invalid = tool.publish_output(
            &directory.path().join("output/"),
            |_| panic!("built a producer for an invalid destination"),
            |_| panic!("published an invalid destination"),
        );
        assert!(matches!(invalid.cleanup, StagingCleanup::NoOwner));
        let missing = tool.publish_output(
            &output,
            |_| Ok(Command::new(directory.path().join("missing-producer"))),
            |_| panic!("published after exec failed"),
        );
        assert!(
            matches!(missing.outcome, Ok(PublishOutcome::ProducerReturned(RunReport { outcome: RunOutcome::LaunchFailed(e), .. })) if e.raw_os_error() == Some(libc::ENOENT))
        );
        assert!(matches!(missing.cleanup, StagingCleanup::Attempted(Ok(()))));

        let error = tool
            .publish_output(
                &output,
                |staged| {
                    fs::write(staged, b"abandoned")?;
                    Err(io::Error::from_raw_os_error(libc::ECANCELED))
                },
                |_| panic!("published after command preparation failed"),
            )
            .outcome
            .unwrap_err();
        assert!(
            matches!(error, PublishError::NotPublished(UnpublishedCause::Io(PublicationOperation::BuildProducerCommand, e)) if e.raw_os_error() == Some(libc::ECANCELED))
        );

        if !rustix::process::geteuid().is_root() {
            use std::os::unix::fs::PermissionsExt;
            let mut abandoned = None;
            let report = tool.publish_output(
                &output,
                |staged| {
                    fs::write(staged, b"unremoved")?;
                    let parent = staged.parent().unwrap();
                    fs::set_permissions(parent, fs::Permissions::from_mode(0o500))?;
                    abandoned = Some(staged.to_owned());
                    Err(io::Error::from_raw_os_error(libc::ECANCELED))
                },
                |_| panic!("published after command preparation failed"),
            );
            let abandoned = abandoned.expect("builder made the staging directory read-only");
            let parent = abandoned.parent().unwrap();
            fs::set_permissions(parent, fs::Permissions::from_mode(0o700))?;
            assert_eq!(fs::read(&abandoned)?, b"unremoved");
            assert!(matches!(
                report.cleanup,
                StagingCleanup::Attempted(Err(e)) if e.kind() == io::ErrorKind::PermissionDenied
            ));
            assert!(matches!(
                report.outcome,
                Err(PublishError::NotPublished(UnpublishedCause::Io(PublicationOperation::BuildProducerCommand, e)))
                    if e.raw_os_error() == Some(libc::ECANCELED)
            ));
            fs::remove_dir_all(parent)?;
        }

        use std::cell::{Cell, RefCell};

        struct ObserveEditorDrop<'a> {
            staging: &'a RefCell<Option<PathBuf>>,
            retired: &'a Cell<bool>,
        }

        impl Drop for ObserveEditorDrop<'_> {
            fn drop(&mut self) {
                let staging = self.staging.borrow();
                self.retired.set(staging.as_ref().is_some_and(|path| {
                    fs::symlink_metadata(path).is_err_and(|e| e.kind() == io::ErrorKind::NotFound)
                }));
            }
        }

        for (script, code, signal) in [
            ("exit 143", Some(143), None),
            ("kill -TERM $$", None, Some(libc::SIGTERM)),
        ] {
            let staging = RefCell::new(None);
            let retired = Cell::new(false);
            let editor = ObserveEditorDrop {
                staging: &staging,
                retired: &retired,
            };
            let outcome = tool
                .publish_output(
                    &output,
                    |staged| {
                        *staging.borrow_mut() = staged.parent().map(Path::to_owned);
                        Ok(sh(script, staged))
                    },
                    move |_| {
                        drop(editor);
                        panic!("edited a failed producer");
                    },
                )
                .outcome
                .map_err(io::Error::other)?;
            assert!(
                matches!(outcome, PublishOutcome::ProducerReturned(RunReport { outcome: RunOutcome::Exited(s), .. }) if s.into_exit_status().code() == code && s.into_exit_status().signal() == signal)
            );
            assert!(retired.get());
        }

        let code = tool
            .publish_output(
                &output,
                |staged| Ok(sh("printf unpublished > \"$1\"; exit 127", staged)),
                |_| panic!("published after a failed producer"),
            )
            .outcome
            .map_err(io::Error::other)?;
        assert!(
            matches!(code, PublishOutcome::ProducerReturned(RunReport { outcome: RunOutcome::Exited(s), .. }) if s.into_exit_status().code() == Some(127))
        );
        assert_eq!(fs::read(&output)?, b"Generated");
        assert_eq!(fs::read_dir(directory.path())?.count(), 1);

        let code = tool
            .publish_output(
                &output,
                |staged| Ok(sh("printf published > \"$1\"", staged)),
                |file| file.write(0, b"P"),
            )
            .outcome
            .map_err(io::Error::other)?;
        assert!(matches!(code, PublishOutcome::PublishedDurably));
        assert_eq!(fs::read(&output)?, b"Published");
        assert_eq!(fs::read_dir(directory.path())?.count(), 1);
    }
    Ok(0)
}

#[test]
fn returns_127() {
    if env::var_os("TOOL_WRAPPER_TEST_EXIT_127").is_some() {
        std::process::exit(127);
    }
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
