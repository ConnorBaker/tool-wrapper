//! Supervision needs exclusive delivery of SIGCHLD. Even with one test
//! worker, libtest has another thread that can receive the child's signal.
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::{env, fs, io};
use tool_wrapper::process::{RunOutcome, RunReport, run_command};

fn main() -> io::Result<()> {
    if env::args_os().nth(1).as_deref() != Some("--producer-probe".as_ref()) {
        let output = Command::new(env::current_exe()?)
            .arg("--producer-probe")
            .output()?;
        assert!(output.status.success(), "{output:?}");
        let error = io::Error::from_raw_os_error(libc::EACCES);
        assert_eq!(
            output.stderr,
            format!("wrapper: error launching producer: {error}\n").as_bytes()
        );
        return Ok(());
    }
    assert_eq!(fs::read_dir("/proc/self/task")?.count(), 1);
    let mut fails = Command::new(env::current_exe()?);
    // SAFETY: constructing an OS error from a fixed errno is async-signal-safe.
    unsafe { fails.pre_exec(|| Err(io::Error::from_raw_os_error(libc::EACCES))) };
    let failed = run_command(fails, None);
    let RunOutcome::LaunchFailed(error) = &failed.outcome else {
        panic!("expected a pre-exec failure")
    };
    assert_eq!(error.raw_os_error(), Some(libc::EACCES));
    assert_eq!(failed.into_cli_status()?, 127);
    let mut child = Command::new("sh");
    child.args(["-c", "exit 127"]);
    let exited = run_command(child, None);
    let RunOutcome::Exited(status) = &exited.outcome else {
        panic!("expected a process exit")
    };
    assert_eq!(status.into_exit_status().code(), Some(127));
    assert_eq!(exited.into_cli_status()?, 127);

    let directory = tempfile::tempdir()?;
    let output = directory.path().join("result");
    fs::write(&output, b"original")?;

    let sh = |script: &str, path: &Path| {
        let mut command = Command::new("sh");
        command.args(["-c", script, "producer"]).arg(path);
        command.current_dir(directory.path());
        command
    };
    use tool_wrapper::files::DirectEditOutcome;
    let result = PathBuf::from("result");
    let outcome = tool_wrapper::files::edit_output(
        sh("printf partial > \"$1\"; exit 127", &result),
        result.clone(),
        |_| panic!("edited after a failed producer"),
    )
    .map_err(io::Error::other)?;
    assert!(
        matches!(outcome, DirectEditOutcome::ProducerReturned(RunReport { outcome: RunOutcome::Exited(s), .. }) if s.into_exit_status().code() == Some(127))
    );
    assert_eq!(fs::read(&output)?, b"partial");

    let outcome = tool_wrapper::files::edit_output(
        sh("printf generated > \"$1\"", &result),
        result,
        |file| file.write(0, b"G"),
    )
    .map_err(io::Error::other)?;
    assert!(matches!(outcome, DirectEditOutcome::Edited));
    assert_eq!(fs::read(&output)?, b"Generated");

    let missing = tool_wrapper::files::edit_output(
        Command::new(directory.path().join("missing-producer")),
        output.clone(),
        |_| panic!("edited after exec failed"),
    );
    assert!(
        matches!(missing, Ok(DirectEditOutcome::ProducerReturned(RunReport { outcome: RunOutcome::LaunchFailed(e), .. })) if e.raw_os_error() == Some(libc::ENOENT))
    );

    let signaled =
        tool_wrapper::files::edit_output(sh("kill -TERM $$", &output), output.clone(), |_| {
            panic!("edited after producer signal death")
        })
        .map_err(io::Error::other)?;
    assert!(
        matches!(signaled, DirectEditOutcome::ProducerReturned(RunReport { outcome: RunOutcome::Exited(s), .. }) if s.into_exit_status().signal() == Some(libc::SIGTERM))
    );

    #[cfg(feature = "publish")]
    {
        use tool_wrapper::output::{
            PublicationOperation, PublishError, PublishOutcome, StagingCleanup, UnpublishedCause,
        };
        let invalid = tool_wrapper::output::publish(
            &directory.path().join("output/"),
            |_| panic!("built a producer for an invalid destination"),
            |_| panic!("published an invalid destination"),
        );
        assert!(matches!(invalid.cleanup, StagingCleanup::NoOwner));
        let missing = tool_wrapper::output::publish(
            &output,
            |_| Ok(Command::new(directory.path().join("missing-producer"))),
            |_| panic!("published after exec failed"),
        );
        assert!(
            matches!(missing.outcome, Ok(PublishOutcome::ProducerReturned(RunReport { outcome: RunOutcome::LaunchFailed(e), .. })) if e.raw_os_error() == Some(libc::ENOENT))
        );
        assert!(matches!(missing.cleanup, StagingCleanup::Attempted(Ok(()))));

        let error = tool_wrapper::output::publish(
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
            let report = tool_wrapper::output::publish(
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
            let outcome = tool_wrapper::output::publish(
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

        let code = tool_wrapper::output::publish(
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

        let code = tool_wrapper::output::publish(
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
    Ok(())
}
