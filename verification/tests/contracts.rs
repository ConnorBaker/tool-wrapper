//! Exercise process and file contracts in isolated wrapper processes.

mod descriptor_hooks;

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::ffi::OsStr;
use std::fs::File;
use std::io;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::process::CommandExt;
use std::process::{Command, ExitCode, Stdio};
use tool_wrapper::{
    artifact::Artifact,
    files::InputFiles,
    process::{
        CallerState, ChildCleanup, PreparedArgs, RunOutcome, SignalRestoration, Tool, caller_state,
        run_command,
    },
    wrap_tool,
};

thread_local! {
    static ALLOCATION_TO_FAIL: Cell<usize> = const { Cell::new(0) };
}

struct FixtureAllocator;

// SAFETY: Successful allocations, deallocations and reallocation use System
// with the original operands. An armed failure returns null once.
unsafe impl GlobalAlloc for FixtureAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let fail = ALLOCATION_TO_FAIL.try_with(|remaining| {
            let count = remaining.get();
            remaining.set(count.saturating_sub(1));
            count == 1
        });
        if matches!(fail, Ok(true)) {
            return std::ptr::null_mut();
        }
        // SAFETY: Forward the allocation request unchanged.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: Live allocations here originate in System.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        // SAFETY: Preserve the live System allocation and original operands.
        unsafe { System.realloc(ptr, layout, size) }
    }
}

#[global_allocator]
static ALLOCATOR: FixtureAllocator = FixtureAllocator;

fn main() -> ExitCode {
    wrap_tool!(None, |tool| {
        let mut args = std::env::args_os().skip(1);
        let Some(mode) = args.next() else {
            supervised_signal_state()?;
            return closed_stderr(tool);
        };
        let path = args.next().unwrap();
        match mode.as_bytes() {
            b"exit-status"
            | b"exit-status-blocked"
            | b"exit-status-pending"
            | b"exit-status-held" => {
                let raw: i32 = path.to_str().unwrap().parse().unwrap();
                if mode == "exit-status-blocked" || mode == "exit-status-pending" {
                    // SAFETY: Only this isolated fixture thread's mask and selected signal change.
                    unsafe {
                        let mut set = std::mem::zeroed();
                        assert_eq!(libc::sigemptyset(&raw mut set), 0);
                        assert_eq!(libc::sigaddset(&raw mut set, raw), 0);
                        assert_eq!(
                            libc::pthread_sigmask(
                                libc::SIG_BLOCK,
                                &raw const set,
                                std::ptr::null_mut()
                            ),
                            0
                        );
                        if mode == "exit-status-pending" {
                            assert_eq!(libc::raise(raw), 0);
                        }
                    }
                }
                let code =
                    tool_wrapper::process::exit_status(tool_wrapper::process::WaitStatus(raw));
                if mode == "exit-status-held" {
                    // SAFETY: Both queries write into a live sigset_t. A null input leaves the mask alone.
                    unsafe {
                        let mut set = std::mem::zeroed();
                        assert_eq!(libc::sigpending(&raw mut set), 0);
                        assert_eq!(libc::sigismember(&raw const set, raw), 1);
                        assert_eq!(
                            libc::pthread_sigmask(
                                libc::SIG_SETMASK,
                                std::ptr::null(),
                                &raw mut set
                            ),
                            0
                        );
                        assert_eq!(libc::sigismember(&raw const set, raw), 1);
                        assert_eq!(libc::sigismember(&raw const set, libc::SIGUSR2), 1);
                    }
                }
                Ok(code)
            }
            b"read-supervised-environment" => read_supervised_environment(&path),
            b"supervised-environment" => supervised_environment(&path, &args.next().unwrap()),
            b"in-place-environment" => Ok(in_place_environment(&tool, &path)),
            b"path-coordinates" => {
                check_path_coordinates()?;
                Ok(0)
            }
            b"supervised-lookup" => {
                let mut command = Command::new(path);
                command.current_dir(args.next().unwrap()).args(args);
                match run_command(command, None).outcome {
                    RunOutcome::LaunchFailed(error) => {
                        println!("launch {}", error.raw_os_error().unwrap());
                    }
                    RunOutcome::Exited(status) => println!("wait {}", status.0),
                    result => panic!("unexpected lookup result {result:?}"),
                }
                Ok(0)
            }
            b"scratch-release" => scratch_release(path.into()),
            b"scratch-prepare-failure" => {
                use tool_wrapper::scratch::{ScratchDirectory, ScratchFailure};
                let Err(error) = ScratchDirectory::acquire_with_marker(path.into(), "marker")
                else {
                    panic!("expected scratch preparation to fail");
                };
                let ScratchFailure::Io(cause) = error.reason else {
                    panic!("scratch preparation returned a different error: {error}");
                };
                println!("prepare failed {}", cause.raw_os_error().unwrap());
                Ok(0)
            }
            b"scratch-wrapper-error" | b"scratch-child-error" => scratch_callback_order(
                &tool,
                path.into(),
                &args.next().unwrap(),
                mode == "scratch-wrapper-error",
            ),
            b"elf-edit" | b"archive-edit" | b"retire-policy" => {
                use std::io::{Seek, SeekFrom};

                let mut file = File::options().read(true).write(true).open(path)?;
                file.seek(SeekFrom::Start(31))?;
                let mut artifact = Artifact::file(&file)?;
                let allocation = args
                    .next()
                    .map(|arg| arg.to_str().unwrap().parse().unwrap());
                if let Some(ordinal) = allocation {
                    ALLOCATION_TO_FAIL.set(ordinal);
                }
                let archive = mode == "archive-edit";
                let changed = if mode == "retire-policy" {
                    struct Arm;
                    impl Drop for Arm {
                        fn drop(&mut self) {
                            ALLOCATION_TO_FAIL.set(1);
                        }
                    }
                    let arm = Arm;
                    tool_wrapper::artifact::edit_elf_sections_with_versions(
                        &mut artifact,
                        b".absent",
                        move |_| {
                            drop(arm);
                            panic!("called unused policy")
                        },
                        |_| panic!("edited absent section"),
                    )
                } else if archive {
                    tool_wrapper::artifact::normalize_archive_metadata(&mut artifact).map(|()| true)
                } else {
                    tool_wrapper::artifact::edit_elf_sections(&mut artifact, b".edit", |payload| {
                        assert_eq!(payload, b"old");
                        println!("edit");
                        payload.copy_from_slice(b"new");
                        true
                    })
                };
                let remaining = ALLOCATION_TO_FAIL.replace(0);
                assert_eq!(file.stream_position()?, 31);
                if allocation.is_some() || mode == "retire-policy" {
                    assert_eq!(remaining, 0);
                    let error = changed.unwrap_err();
                    if archive {
                        error
                            .downcast::<std::collections::TryReserveError>()
                            .unwrap();
                    } else {
                        assert_eq!(error.kind(), io::ErrorKind::OutOfMemory);
                    }
                    println!("allocation failed");
                    return Ok(0);
                }
                assert!(changed?);
                Ok(0)
            }
            b"captured-state" => {
                let state = caller_state();
                let [stdin, stdout, stderr] = state.closed_stdio.map(i32::from);
                Ok(16 + stdin + 2 * stdout + 4 * stderr + 8 * i32::from(state.sigpipe_ignored))
            }
            b"transferred-image" => {
                use std::io::Write;

                let id = std::process::id().to_string();
                let cwd = std::env::current_dir()?;
                let value = std::env::var_os("TOOL_WRAPPER_STARTUP_TEST").unwrap();
                let mut blocked = std::mem::MaybeUninit::<libc::sigset_t>::uninit();
                // SAFETY: A successful read initializes the complete mask.
                let mask = unsafe {
                    assert_eq!(
                        libc::sigprocmask(0, std::ptr::null(), blocked.as_mut_ptr()),
                        0
                    );
                    let blocked = blocked.assume_init();
                    let first = libc::sigismember(&raw const blocked, libc::SIGUSR1);
                    let second = libc::sigismember(&raw const blocked, libc::SIGUSR2);
                    format!("{first}{second}")
                };
                let mut output = io::stdout().lock();
                for field in [OsStr::new(&id), cwd.as_os_str(), &value, OsStr::new(&mask)]
                    .into_iter()
                    .map(OsStr::to_owned)
                    .chain(std::env::args_os())
                {
                    output.write_all(field.as_bytes())?;
                    output.write_all(b"\0")?;
                }
                Ok(0)
            }
            b"restore-caller" | b"restore-with-closed" => {
                let mut command = if mode == "restore-caller" {
                    let mut tool = tool;
                    tool.set_vendor(path.into());
                    tool.command_from([b"captured-state".as_slice(), b"_"])
                } else {
                    let mut command = Command::new(path);
                    command.args(["captured-state", "_"]);
                    CallerState {
                        closed_stdio: [false, true, true],
                        sigpipe_ignored: true,
                    }
                    .restore(&mut command);
                    command
                };
                if args.next().is_some_and(|arg| arg == "already-closed") {
                    // SAFETY: This isolated process owns the standard streams.
                    assert_eq!(unsafe { libc::close(libc::STDERR_FILENO) }, 0);
                }
                let error = command.exec();
                Ok(64 + error.raw_os_error().unwrap())
            }
            b"cleanup-report" | b"cleanup-lost" => {
                use std::os::fd::OwnedFd;
                use std::os::unix::net::UnixStream;
                // Hold a separate writer until the report returns. The child
                // cannot exit naturally while its cleanup is being examined.
                let (reader, gate) = UnixStream::pair()?;
                let mut command = Command::new(path);
                command.args(["-IS", "-c", "import sys; sys.stdin.buffer.read()"]);
                command.stdin(Stdio::from(OwnedFd::from(reader)));
                if mode == "cleanup-report" {
                    command.stdout(Stdio::piped());
                }
                let report = run_command(command, None);
                let RunOutcome::SupervisionFailed { error, cleanup, .. } = report.outcome else {
                    panic!("expected supervision failure");
                };
                println!("accounted {}", matches!(&cleanup, ChildCleanup::Reaped(_)));
                if mode == "cleanup-report" {
                    assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
                } else {
                    assert_eq!(error.raw_os_error(), Some(libc::ECHILD));
                }
                match cleanup {
                    ChildCleanup::Reaped(status) => println!("reaped {}", status.0),
                    ChildCleanup::OwnershipLost => println!("lost"),
                    ChildCleanup::ProbeFailed(e) => println!("probe {}", e.raw_os_error().unwrap()),
                    ChildCleanup::KillFailed(e) => println!("kill {}", e.raw_os_error().unwrap()),
                    ChildCleanup::WaitFailed(e) => println!("wait {}", e.raw_os_error().unwrap()),
                }
                // Only the isolated fixture owns these children. Release and
                // collect one whose cleanup syscall was deliberately denied.
                drop(gate);
                match rustix::process::wait(rustix::process::WaitOptions::empty()) {
                    Ok(Some(_)) | Err(rustix::io::Errno::CHILD) => Ok(0),
                    other => panic!("unexpected fixture cleanup: {other:?}"),
                }
            }
            b"rewrite-slot" => {
                use rustix::process::{Resource, getrlimit, setrlimit};
                use std::io::Read;
                use tool_wrapper::files::{RewriteError, StoreOperation};

                // Leave exactly one slot for the input, then take it in the editor.
                let mut limit = getrlimit(Resource::Nofile);
                limit.current = Some(4);
                setrlimit(Resource::Nofile, limit)?;
                let mut files = InputFiles::default();
                let mut held = None;
                let result = files.stage_rewrite(c"rewrite", &path, |bytes| {
                    assert_eq!(bytes, b"input");
                    held = Some(File::open(&path)?);
                    Ok(Some(b"new".to_vec()))
                });
                let Err(RewriteError::Store(error)) = result else {
                    panic!("{result:?}")
                };
                assert_eq!(error.operation, StoreOperation::Create);
                assert_eq!(error.source.raw_os_error(), Some(libc::EMFILE));
                drop(files);
                let mut bytes = Vec::new();
                held.unwrap().read_to_end(&mut bytes)?;
                assert_eq!(bytes, b"input");
                Ok(0)
            }
            b"descriptor-hooks" => descriptor_hooks::probe(tool, std::path::Path::new(&path)),
            b"sigchld-siblings" => {
                sibling_notifications(&path, &args.next().unwrap())?;
                Ok(0)
            }
            b"credential-setup" => {
                let choices = args.next().unwrap();
                let mut command = Command::new(path);
                command.args(["-IS", "-c", "print('vendor reached')"]);
                // SAFETY: Read this isolated process's current credentials.
                let (uid, gid) = unsafe { (libc::geteuid(), libc::getegid()) };
                if choices == "gid" || choices == "both" {
                    command.gid(gid);
                }
                if choices == "uid" || choices == "both" {
                    command.uid(uid);
                }
                if choices == "streams" {
                    command.stdin(Stdio::piped()).current_dir(".");
                }
                match run_command(command, None).outcome {
                    RunOutcome::Exited(status) if choices == "lost" => {
                        assert!(libc::WIFSIGNALED(status.0));
                        assert_eq!(libc::WTERMSIG(status.0), libc::SIGABRT);
                    }
                    RunOutcome::Exited(status) => assert_eq!(status.0, 0),
                    RunOutcome::LaunchFailed(error) => {
                        println!("launch {}", error.raw_os_error().unwrap());
                    }
                    outcome => panic!("unexpected credential launch outcome: {outcome:?}"),
                }
                Ok(0)
            }
            b"spawn-closed-stdio" => {
                let hook = args.next();
                spawn_closed_stdio(tool, path.into(), hook.as_deref().map(OsStrExt::as_bytes))
            }
            b"read-staged" | b"read-staged-stdio" => {
                assert_eq!(std::fs::read(path)?, b"staged contents");
                if mode == "read-staged-stdio" {
                    assert_eq!(caller_state().closed_stdio, [true, false, true]);
                    Ok(127)
                } else {
                    Ok(0)
                }
            }
            b"gate-before-exec" | b"supervise-child" | b"close-stderr" => {
                let mut command = Command::new(path);
                command.args(args);
                if mode == "close-stderr" {
                    // SAFETY: this isolated, single-threaded fixture owns its
                    // standard streams. Free slot 2 after Rust startup.
                    assert_eq!(unsafe { libc::close(libc::STDERR_FILENO) }, 0);
                }
                if mode == "gate-before-exec" {
                    // SAFETY: the fixture supplies pipes on fd 0 and 1. The
                    // hook uses async-signal-safe calls on single-byte buffers.
                    unsafe {
                        command.pre_exec(|| {
                            let mut go = 0u8;
                            if libc::write(1, b"R".as_ptr().cast(), 1) == 1
                                && libc::read(0, (&raw mut go).cast(), 1) == 1
                                && go == b'G'
                            {
                                Ok(())
                            } else {
                                Err(io::Error::from_raw_os_error(libc::EIO))
                            }
                        });
                    }
                }
                tool.run_then(command, None, || Ok(()))
            }
            b"lease-launch" => {
                let lease = tool_wrapper::files::anonymous_file(c"launch-lease")?;
                let report = run_command(Command::new(path), Some(&lease));
                assert!(matches!(
                    report.restoration,
                    SignalRestoration::Attempted {
                        disposition: Ok(()),
                        mask: Ok(())
                    }
                ));
                let RunOutcome::LaunchFailed(error) = report.outcome else {
                    panic!("expected a launch failure");
                };
                println!("launch {}", error.raw_os_error().unwrap());
                Ok(0)
            }
            b"check-lease" => {
                assert!(caller_state().closed_stdio[2]);
                let descriptors = lease_descriptors(&path)?;
                let [fd] = descriptors.as_slice() else {
                    return Err(io::Error::other("expected one inherited scratch lease"));
                };
                assert!(*fd > libc::STDERR_FILENO);
                // Reacquiring the parent's exclusive flock succeeds only on a
                // descriptor sharing its open file description.
                // SAFETY: this single-threaded fixture holds the inherited descriptor open.
                let reacquired = unsafe { libc::flock(*fd, libc::LOCK_EX | libc::LOCK_NB) };
                assert_eq!(reacquired, 0);
                Ok(0)
            }
            b"signal-state" => {
                assert_eq!(
                    rustix::process::parent_process_death_signal()?,
                    Some(rustix::process::Signal::KILL)
                );
                check_signal_state();
                Ok(0)
            }
            b"missing-exec" => Ok(tool.exec(Command::new(path))),
            b"missing-run" => tool.run_then(Command::new(path), None, || Ok(())),
            b"partial-write" => {
                use std::io::{Seek, SeekFrom};
                let mut file = File::options().read(true).write(true).open(path)?;
                file.seek(SeekFrom::Start(9))?;
                let mut artifact = Artifact::file(&file)?;
                let error = artifact.write(3, b"WXYZ").unwrap_err();
                assert_eq!(error.raw_os_error(), Some(libc::EFBIG));
                assert_eq!(artifact.size(), 10);
                assert_eq!(file.stream_position()?, 9);
                Ok(0)
            }
            b"allocate" => {
                let file = File::open(path)?;
                let mut artifact = Artifact::file(&file)?;
                let size = artifact.size();
                assert_eq!(
                    artifact.read(0, size).unwrap_err().kind(),
                    io::ErrorKind::OutOfMemory
                );
                let error = artifact
                    .rewrite(|_| panic!("called editor without reading the file"))
                    .unwrap_err();
                assert_eq!(error.kind(), io::ErrorKind::OutOfMemory);
                Ok(0)
            }
            mode => {
                let mut command = Command::new(path);
                command.args(args);
                match mode {
                    b"completion" => tool
                        .run_then(command, None, || {
                            println!("completed");
                            Ok(())
                        })
                        .inspect_err(|e| println!("errno={}", e.raw_os_error().unwrap())),
                    b"report"
                    | b"child-restore-action"
                    | b"child-restore-mask"
                    | b"child-restore-both" => {
                        let (action, mask) = match mode {
                            b"child-restore-action" => (libc::EACCES, 0),
                            b"child-restore-mask" => (0, libc::EIO),
                            b"child-restore-both" => (libc::EACCES, libc::EIO),
                            _ => (0, 0),
                        };
                        if action != 0 || mask != 0 {
                            fault_child_restoration(&mut command, action, mask);
                        }
                        let report = run_command(command, None);
                        if let RunOutcome::SupervisionFailed {
                            unrestored_stop: Some(stop),
                            ..
                        } = &report.outcome
                        {
                            let e = stop.error.raw_os_error().unwrap();
                            assert_eq!(
                                report.restoration_error().and_then(io::Error::raw_os_error),
                                Some(e)
                            );
                            println!("stop {} {e}", stop.signal);
                        }
                        let errno =
                            |r: io::Result<()>| r.err().map_or(0, |e| e.raw_os_error().unwrap());
                        match report.restoration {
                            SignalRestoration::Unchanged => println!("unchanged"),
                            SignalRestoration::Rollback { mask } => {
                                println!("rollback {}", errno(mask))
                            }
                            SignalRestoration::Attempted { disposition, mask } => {
                                println!("restored {} {}", errno(disposition), errno(mask))
                            }
                        }
                        match report.outcome {
                            RunOutcome::Exited(s) => println!("wait {}", s.0),
                            RunOutcome::LaunchFailed(e) => {
                                println!("launch {}", e.raw_os_error().unwrap())
                            }
                            RunOutcome::SetupFailed(e)
                            | RunOutcome::SupervisionFailed { error: e, .. } => {
                                println!("error {}", e.raw_os_error().unwrap())
                            }
                        }
                        Ok(0)
                    }
                    b"preconfigured-group" => {
                        command.process_group(0);
                        tool.run_then(command, None, || Ok(()))
                    }
                    b"stdin" => {
                        command.stdin(Stdio::piped());
                        run_command(command, None).into_cli_status()
                    }
                    b"stdout" | b"stderr" | b"both" | b"pipe-setup-failure" => {
                        let pipe_descriptors = || {
                            std::fs::read_dir("/proc/self/fd")
                                .unwrap()
                                .filter_map(|entry| {
                                    let entry = entry.unwrap();
                                    let target = std::fs::read_link(entry.path()).unwrap();
                                    target
                                        .as_os_str()
                                        .as_encoded_bytes()
                                        .starts_with(b"pipe:")
                                        .then(|| (entry.file_name(), target))
                                })
                                .collect::<std::collections::BTreeSet<_>>()
                        };
                        let before = pipe_descriptors();
                        if mode != b"stderr" {
                            command.stdout(Stdio::piped());
                        }
                        if mode != b"stdout" {
                            command.stderr(Stdio::piped());
                        }
                        match run_command(command, None).outcome {
                            RunOutcome::LaunchFailed(error) if mode == b"pipe-setup-failure" => {
                                assert_eq!(error.raw_os_error(), Some(libc::EMFILE));
                            }
                            RunOutcome::SupervisionFailed { error, cleanup, .. }
                                if mode != b"pipe-setup-failure" =>
                            {
                                assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
                                assert_eq!(error.raw_os_error(), None);
                                assert_eq!(
                                    error.to_string(),
                                    "supervision requires caller-owned stdout and stderr redirections"
                                );
                                assert!(matches!(cleanup, ChildCleanup::Reaped(_)));
                            }
                            outcome => panic!("unexpected pipe outcome: {outcome:?}"),
                        }
                        assert_eq!(pipe_descriptors(), before);
                        use rustix::process::{WaitOptions, wait};
                        assert_eq!(
                            wait(WaitOptions::NOHANG).unwrap_err(),
                            rustix::io::Errno::CHILD
                        );
                        Ok(0)
                    }
                    _ => panic!("unknown test mode"),
                }
            }
        }
    })
}

fn set_sigchld(handler: libc::sighandler_t, flags: libc::c_int) {
    // SAFETY: The single-threaded fixture owns its signal disposition.
    unsafe {
        let mut action: libc::sigaction = std::mem::zeroed();
        action.sa_sigaction = handler;
        action.sa_flags = flags;
        assert_eq!(libc::sigemptyset(&raw mut action.sa_mask), 0);
        assert_eq!(
            libc::sigaction(libc::SIGCHLD, &raw const action, std::ptr::null_mut()),
            0
        );
    }
}

fn block_only(signal: libc::c_int) {
    // SAFETY: The single-threaded fixture owns its mask and supplies valid set storage.
    unsafe {
        let mut mask = std::mem::zeroed();
        assert_eq!(libc::sigemptyset(&raw mut mask), 0);
        assert_eq!(libc::sigaddset(&raw mut mask, signal), 0);
        assert_eq!(
            libc::sigprocmask(libc::SIG_SETMASK, &raw const mask, std::ptr::null_mut()),
            0
        );
    }
}

fn sibling_notifications(python: &std::ffi::OsStr, script: &std::ffi::OsStr) -> io::Result<()> {
    use rustix::process::{Pid, WaitId, WaitIdOptions, waitid};

    extern "C" fn observe(_: libc::c_int) {}
    let pending = || {
        // SAFETY: sigpending initializes the queried set.
        unsafe {
            let mut set = std::mem::zeroed();
            assert_eq!(libc::sigpending(&raw mut set), 0);
            libc::sigismember(&raw const set, libc::SIGCHLD)
        }
    };

    block_only(libc::SIGCHLD);
    set_sigchld(observe as *const () as libc::sighandler_t, 0);
    let args = ["-IS", "-c", "import sys; sys.exit(37)"];
    let mut command = Command::new(python);
    let mut sibling = command.args(args).spawn()?;
    assert_eq!(command.get_program(), python);
    assert!(command.get_args().eq(args));
    waitid(
        WaitId::Pid(Pid::from_child(&sibling)),
        WaitIdOptions::EXITED | WaitIdOptions::NOWAIT,
    )?;
    assert_eq!(pending(), 1);
    // Rust rejects this path before fork. Installing SIG_DFL can still discard
    // the earlier notification, independently of consuming or reaping a child.
    let bad = Command::new(std::ffi::OsStr::from_bytes(b"bad\0name"));
    assert!(matches!(
        run_command(bad, None).outcome,
        RunOutcome::LaunchFailed(error)
            if error.kind() == io::ErrorKind::InvalidInput && error.raw_os_error().is_none()
    ));
    assert_eq!(pending(), 0);
    assert_eq!(sibling.wait()?.code(), Some(37));

    for (handler, flags) in [(libc::SIG_IGN, 0), (libc::SIG_DFL, libc::SA_NOCLDWAIT)] {
        set_sigchld(handler, flags);
        let mut sibling = Command::new(python)
            .args([
                "-IS",
                "-c",
                "import sys; sys.stdin.buffer.read(1); sys.exit(37)",
            ])
            .stdin(Stdio::piped())
            .spawn()?;
        let mut vendor = Command::new(python);
        vendor
            .arg("-IS")
            .arg(script)
            .arg("--release-sibling")
            .arg(sibling.id().to_string());
        vendor.stdout(sibling.stdin.take().unwrap());
        assert!(matches!(run_command(vendor, None).outcome, RunOutcome::Exited(s) if s.0 == 0));
        assert_eq!(sibling.wait()?.code(), Some(37));

        // A sibling that exits after restoration is automatically reaped.
        let error = Command::new(python)
            .args(["-IS", "-c", "pass"])
            .status()
            .unwrap_err();
        assert_eq!(error.raw_os_error(), Some(libc::ECHILD));
    }
    Ok(())
}

fn scratch_release(path: std::path::PathBuf) -> io::Result<i32> {
    use std::{fs, os::unix::fs::symlink};
    use tool_wrapper::scratch::{ScratchDirectory, ScratchRelease};

    let open_descriptors =
        || fs::read_dir("/proc/self/fd")?.try_fold(0, |count, entry| entry.map(|_| count + 1));
    let before = open_descriptors()?;
    let lease =
        ScratchDirectory::acquire_with_marker(path.clone(), "marker").map_err(io::Error::other)?;
    fs::create_dir_all(path.join("middle/leaf"))?;
    symlink("../../../keep", path.join("middle/leaf/link"))?;
    let result = lease.release();
    assert_eq!(open_descriptors()?, before);
    match result {
        ScratchRelease::Removed => println!("removed"),
        ScratchRelease::Unexamined(error) => {
            println!("unexamined {}", error.raw_os_error().unwrap());
        }
        ScratchRelease::RemovalFailed(error) => {
            println!("removal failed {}", error.raw_os_error().unwrap());
        }
        result => panic!("unexpected scratch release result {result:?}"),
    }
    Ok(0)
}

fn scratch_callback_order(
    tool: &Tool,
    path: std::path::PathBuf,
    program: &OsStr,
    implicit_pipe: bool,
) -> io::Result<i32> {
    struct RebindOnDrop(std::path::PathBuf);

    impl Drop for RebindOnDrop {
        fn drop(&mut self) {
            if self.0.exists() {
                std::fs::rename(&self.0, self.0.with_extension("moved")).unwrap();
            }
            std::fs::create_dir(&self.0).unwrap();
            std::fs::write(self.0.join("replacement"), b"untouched").unwrap();
        }
    }

    let scratch =
        tool_wrapper::scratch::ScratchDirectory::acquire(path.clone()).map_err(io::Error::other)?;
    std::fs::write(path.join("original"), b"owned")?;
    let rebind = RebindOnDrop(path);
    let mut command = Command::new(program);
    command.args(["-IS", "-c", "raise SystemExit(43)"]);
    if implicit_pipe {
        command.stdout(Stdio::piped());
    }
    let result = tool.run_then(command, Some(scratch), move || {
        std::hint::black_box(&rebind);
        panic!("failed producer invoked its completion callback");
    });
    if implicit_pipe {
        assert_eq!(result.unwrap_err().kind(), io::ErrorKind::InvalidInput);
        Ok(0)
    } else {
        result
    }
}

fn supervised_signal_state() -> io::Result<()> {
    set_sigchld(libc::SIG_IGN, 0);
    block_only(libc::SIGUSR1);
    let fixture = std::env::current_exe()?;
    let mut child = Command::new(&fixture);
    child.args(["signal-state", "-"]);
    let RunOutcome::Exited(status) = run_command(child, None).outcome else {
        panic!("expected signal-state child to exit");
    };
    assert_eq!(status.0, 0);
    check_signal_state();

    let missing = Command::new(fixture.join("missing"));
    let RunOutcome::LaunchFailed(error) = run_command(missing, None).outcome else {
        panic!("expected missing command to fail launching");
    };
    assert_eq!(error.kind(), io::ErrorKind::NotADirectory);
    check_signal_state();
    pending_signal_on_failed_spawn(&fixture)?;
    Ok(())
}

fn pending_signal_on_failed_spawn(fixture: &std::path::Path) -> io::Result<()> {
    use std::sync::atomic::{AtomicBool, Ordering};
    static DELIVERED: AtomicBool = AtomicBool::new(false);

    extern "C" fn observe(_: libc::c_int) {
        DELIVERED.store(true, Ordering::Relaxed);
    }

    let parent = rustix::process::getpid();
    let mut command = Command::new(fixture);
    // SAFETY: the isolated fixture is single-threaded. The handler only sets a
    // lock-free atomic flag. The child calls kill and constructs an errno error.
    let previous = unsafe {
        let mut handler: libc::sigaction = std::mem::zeroed();
        handler.sa_sigaction = observe as *const () as libc::sighandler_t;
        libc::sigemptyset(&raw mut handler.sa_mask);
        let mut previous = std::mem::zeroed();
        assert_eq!(
            libc::sigaction(libc::SIGUSR2, &raw const handler, &raw mut previous),
            0
        );
        command.pre_exec(move || {
            rustix::process::kill_process(parent, rustix::process::Signal::USR2)?;
            Err(io::Error::from_raw_os_error(libc::EIO))
        });
        previous
    };

    // The child sends while its parent is blocked waiting for the exec pipe.
    // The launch-error path must restore the saved mask and preserve EIO.
    let outcome = run_command(command, None).outcome;
    // SAFETY: previous is the action saved above for this same signal.
    let restored =
        unsafe { libc::sigaction(libc::SIGUSR2, &raw const previous, std::ptr::null_mut()) };
    assert_eq!(restored, 0);
    let RunOutcome::LaunchFailed(error) = outcome else {
        panic!("expected injected pre-exec error");
    };
    assert_eq!(error.raw_os_error(), Some(libc::EIO));
    assert!(DELIVERED.load(Ordering::Relaxed));
    check_signal_state();
    Ok(())
}

fn check_signal_state() {
    // SAFETY: Both calls query the signal state into initialized storage.
    unsafe {
        let mut child: libc::sigaction = std::mem::zeroed();
        assert_eq!(
            libc::sigaction(libc::SIGCHLD, std::ptr::null(), &raw mut child),
            0
        );
        assert_eq!(child.sa_sigaction, libc::SIG_IGN);
        let mut mask: libc::sigset_t = std::mem::zeroed();
        assert_eq!(libc::sigprocmask(0, std::ptr::null(), &raw mut mask), 0);
        assert_eq!(libc::sigismember(&raw const mask, libc::SIGUSR1), 1);
        assert_eq!(libc::sigismember(&raw const mask, libc::SIGUSR2), 0);
        assert_eq!(libc::sigismember(&raw const mask, libc::SIGCHLD), 0);
    }
}

// Install before the wrapper's pre-exec hook, in the child only. The filter
// supplies a real kernel errno for the two restoration calls on little-endian Linux.
fn fault_child_restoration(command: &mut Command, action: i32, mask: i32) {
    use libc::{BPF_ABS, BPF_JEQ, BPF_JMP, BPF_K, BPF_LD, BPF_RET, BPF_W, SECCOMP_RET_ALLOW};
    let instruction = |code: u32, k: u32, jf| libc::sock_filter {
        code: code as u16,
        jt: 0,
        jf,
        k,
    };
    let load = |offset: usize| instruction(BPF_LD | BPF_W | BPF_ABS, offset as u32, 0);
    let equals = |value, skip| instruction(BPF_JMP | BPF_JEQ | BPF_K, value, skip);
    let reply = |errno| {
        instruction(
            BPF_RET | BPF_K,
            if errno == 0 {
                SECCOMP_RET_ALLOW
            } else {
                libc::SECCOMP_RET_ERRNO | errno as u32
            },
            0,
        )
    };
    let syscall = load(std::mem::offset_of!(libc::seccomp_data, nr));
    let argument = load(std::mem::offset_of!(libc::seccomp_data, args));
    let mut filter = [
        syscall,
        equals(libc::SYS_rt_sigaction as u32, 3),
        argument,
        equals(libc::SIGCHLD as u32, 1),
        reply(action),
        syscall,
        equals(libc::SYS_rt_sigprocmask as u32, 3),
        argument,
        equals(libc::SIG_SETMASK as u32, 1),
        reply(mask),
        reply(0),
    ];
    // SAFETY: These prctl calls use only the child's initialized stack data.
    // The kernel copies the filter during PR_SET_SECCOMP.
    unsafe {
        command.pre_exec(move || {
            let program = libc::sock_fprog {
                len: filter.len() as u16,
                filter: filter.as_mut_ptr(),
            };
            if libc::prctl(libc::PR_SET_NO_NEW_PRIVS, 1usize, 0usize, 0usize, 0usize) < 0
                || libc::prctl(
                    libc::PR_SET_SECCOMP,
                    libc::SECCOMP_MODE_FILTER as usize,
                    (&raw const program) as usize,
                    0usize,
                    0usize,
                ) < 0
            {
                return Err(io::Error::last_os_error());
            }
            Ok(())
        });
    }
}

fn spawn_closed_stdio(
    tool: Tool,
    vendor: std::path::PathBuf,
    hook: Option<&[u8]>,
) -> io::Result<i32> {
    let mut files = InputFiles::default();
    let input = files
        .stage(c"stdio-spawn", b"staged contents")
        .map_err(|e| e.source)?;
    let mut tool = tool;
    let staged = PreparedArgs::new(vec![b"read-staged-stdio".to_vec(), input], files);
    tool.set_vendor(vendor);
    for fd in [0, 2] {
        // SAFETY: this fixture owns its standard streams and is single-threaded.
        assert_eq!(unsafe { libc::close(fd) }, 0);
    }
    tool_wrapper::process::save_invocation();
    let mut command = tool.command_prepared(Some(staged));
    drop(tool);
    match hook {
        None => (),
        // SAFETY: constructing a raw errno requires no allocator or lock.
        Some(b"reject") => unsafe {
            command.pre_exec(|| Err(io::Error::from_raw_os_error(libc::EACCES)));
        },
        // SAFETY: the simple ErrorKind representation needs no allocation.
        Some(b"reject-kind") => unsafe {
            command.pre_exec(|| Err(io::ErrorKind::PermissionDenied.into()));
        },
        // SAFETY: _exit is async-signal-safe and this hook runs in the forked child.
        Some(b"exit") => unsafe {
            command.pre_exec(|| libc::_exit(127));
        },
        Some(other) => panic!("unexpected hook: {other:?}"),
    }

    let report = run_command(command, None);
    for fd in [0, 2] {
        // SAFETY: F_GETFD queries the raw standard slot even when it is closed.
        assert_eq!(unsafe { libc::fcntl(fd, libc::F_GETFD) }, -1);
        assert_eq!(io::Error::last_os_error().raw_os_error(), Some(libc::EBADF));
    }
    assert!(report.restoration_error().is_none());
    match report.outcome {
        RunOutcome::LaunchFailed(error) => println!("launch {}", error.raw_os_error().unwrap()),
        RunOutcome::Exited(status) => println!("wait {}", status.0),
        RunOutcome::SetupFailed(error) | RunOutcome::SupervisionFailed { error, .. } => {
            return Err(error);
        }
    }
    Ok(0)
}

fn lease_descriptors(path: &OsStr) -> io::Result<Vec<i32>> {
    let mut descriptors = Vec::new();
    for entry in std::fs::read_dir("/proc/self/fd")? {
        let entry = entry?;
        if std::fs::read_link(entry.path()).is_ok_and(|p| p.as_os_str() == path) {
            descriptors.push(entry.file_name().to_str().unwrap().parse().unwrap());
        }
    }
    Ok(descriptors)
}

fn closed_stderr(mut tool: Tool) -> io::Result<i32> {
    assert!(caller_state().closed_stdio[2]);
    let flags = |fd| {
        // SAFETY: F_GETFD only queries the descriptor and accepts a closed one.
        unsafe { libc::fcntl(fd, libc::F_GETFD) }
    };
    assert!(flags(2) >= 0);

    // Exercise an actual free stdio slot at allocation time. A prepared
    // command marks this slot close-on-exec in its child.
    // SAFETY: This isolated single-threaded fixture owns its standard streams.
    assert_eq!(unsafe { libc::close(2) }, 0);
    let mut files = InputFiles::default();
    let path = files
        .stage(c"failed-exec-test", b"staged contents")
        .map_err(|e| e.source)?;
    let fd = std::path::Path::new(std::ffi::OsStr::from_bytes(&path))
        .file_name()
        .unwrap()
        .to_str()
        .unwrap()
        .parse()
        .unwrap();
    assert!(fd > libc::STDERR_FILENO);
    tool.set_vendor(std::env::current_exe()?);
    let read = tool.command_prepared(Some(PreparedArgs::new(
        vec![b"read-staged".to_vec(), path],
        files,
    )));
    assert!(matches!(run_command(read, None).outcome, RunOutcome::Exited(s) if s.0 == 0));
    assert_eq!(flags(fd), -1);
    // Child stdio restoration marks slot 2. Preserve the same locked open
    // file description under an independent, command-owned slot above stderr.
    {
        use std::os::fd::AsRawFd;
        let low = tool_wrapper::files::anonymous_file(c"low-scratch-lease")?;
        let high = tool_wrapper::files::anonymous_file(c"high-scratch-lease")?;
        assert_eq!(low.as_raw_fd(), libc::STDERR_FILENO);
        for lease in [&low, &high] {
            lease.lock()?;
            let slot = lease.as_raw_fd();
            let path = std::fs::read_link(format!("/proc/self/fd/{slot}"))?;
            let mut check =
                tool.command_from([b"check-lease".as_slice(), path.as_os_str().as_bytes()]);
            if slot > libc::STDERR_FILENO {
                // SAFETY: Rebind only the child's source slot using the live low
                // descriptor. The command must still pass the original lease.
                unsafe {
                    check.pre_exec(move || {
                        if libc::dup3(libc::STDERR_FILENO, slot, libc::O_CLOEXEC) < 0 {
                            return Err(io::Error::last_os_error());
                        }
                        Ok(())
                    });
                }
            }
            assert!(
                matches!(run_command(check, Some(lease)).outcome, RunOutcome::Exited(s) if s.0 == 0)
            );
            assert_eq!(lease_descriptors(path.as_os_str())?, [slot]);
            assert_eq!(flags(slot), libc::FD_CLOEXEC);
        }
    }
    // A later hook fails after the input hook has cleared close-on-exec.
    // The command was built by tool, but a different Tool receives exec.
    let mut files = InputFiles::default();
    let path = files
        .stage(c"next-failed-exec-test", b"next")
        .map_err(|e| e.source)?;
    let fd = std::path::Path::new(std::ffi::OsStr::from_bytes(&path))
        .file_name()
        .unwrap()
        .to_str()
        .unwrap()
        .parse()
        .unwrap();
    let mut failed = tool.command_prepared(Some(PreparedArgs::new(Vec::new(), files)));
    // SAFETY: constructing a fixed errno is async-signal-safe.
    unsafe { failed.pre_exec(|| Err(io::Error::from_raw_os_error(libc::EIO))) };
    let code = tool_wrapper::process::wrapper_main(
        tool_wrapper::process::Invocation::Standalone(None),
        |other| Ok(other.exec(failed)),
    );
    assert_eq!(code, ExitCode::from(127));
    assert_eq!(flags(fd), -1);
    tool.set_vendor(tool.installed_path().join("absent"));
    assert_eq!(tool.forward(), 127);
    assert_eq!(flags(2), -1);
    assert_eq!(flags(fd), -1);
    Ok(0)
}

fn in_place_environment(tool: &Tool, path: &OsStr) -> i32 {
    use std::sync::atomic::{AtomicBool, Ordering::Relaxed};

    unsafe extern "C" {
        static environ: *const *const std::ffi::c_char;
    }
    static SAW_INHERITED: AtomicBool = AtomicBool::new(false);

    let mut command = Command::new("probe-env");
    command.env_clear().env("PATH", path);
    // SAFETY: This isolated fixture is single-threaded. The hook just reads
    // the live pointer and records its identity without allocating or locking.
    let inherited = unsafe {
        let inherited = environ as usize;
        command.pre_exec(move || {
            SAW_INHERITED.store(environ as usize == inherited, Relaxed);
            Ok(())
        });
        inherited
    };
    assert_eq!(tool.exec(command), 127);
    assert!(SAW_INHERITED.load(Relaxed));
    // SAFETY: The same fixture thread reads the pointer after exec returned.
    assert_eq!(unsafe { environ as usize }, inherited);
    0
}

fn read_supervised_environment(expected_directory: &OsStr) -> io::Result<i32> {
    use std::io::Write;

    unsafe extern "C" {
        static environ: *const *const std::ffi::c_char;
    }
    assert_eq!(std::env::current_dir()?.as_os_str(), expected_directory);
    let mut output = io::stdout().lock();
    // SAFETY: This isolated command reads the live, NUL-terminated
    // environment vector before any thread can change its entries.
    unsafe {
        let mut row = environ;
        while !(*row).is_null() {
            output.write_all(std::ffi::CStr::from_ptr(*row).to_bytes())?;
            output.write_all(b"\0")?;
            row = row.add(1);
        }
    }
    Ok(0)
}

fn supervised_environment(directory: &OsStr, mode: &OsStr) -> io::Result<i32> {
    let parent_directory = std::env::current_dir()?;
    let parent_environment = std::env::var_os("Z");
    let mut command = Command::new("./probe");
    command
        .current_dir(directory)
        .args([OsStr::new("read-supervised-environment"), directory]);
    match mode.as_bytes() {
        b"replace" => {
            command
                .env_remove("Z")
                .env("B", OsStr::from_bytes(b"later\0overwritten"))
                .env("B", "set");
        }
        b"clear" => {
            command
                .env("B", OsStr::from_bytes(b"later\0cleared"))
                .env_clear();
        }
        b"bad-env" => {
            command.env("B", OsStr::from_bytes(b"final\0bad"));
        }
        b"sticky-cwd" => {
            command
                .current_dir(OsStr::from_bytes(b"bad\0cwd"))
                .current_dir(directory);
        }
        b"missing-cwd" => {
            command.current_dir("tool-wrapper-absent-cwd");
        }
        b"inherit" | b"hook-error" => {}
        _ => unreachable!(),
    }

    let hook_error = mode == "hook-error";
    // SAFETY: The hook observes a child path and the inherited environment
    // using async-signal-safe operations. It takes no locks and allocates no
    // storage. The environment read uses the already fixed fork snapshot.
    unsafe {
        command.pre_exec(move || {
            unsafe extern "C" {
                static environ: *const *const std::ffi::c_char;
            }
            // Inspect the first raw entry so this check also works with
            // duplicate keys. A replacement is installed only after hooks.
            if libc::access(c"./probe".as_ptr(), libc::F_OK) != 0
                || environ.is_null()
                || (*environ).is_null()
                || std::ffi::CStr::from_ptr(*environ) != c"Z=first"
            {
                return Err(io::Error::from_raw_os_error(libc::EIO));
            }
            if hook_error {
                return Err(io::Error::from_raw_os_error(libc::EACCES));
            }
            Ok(())
        });
    }
    let outcome = run_command(command, None).outcome;
    assert_eq!(std::env::current_dir()?, parent_directory);
    assert_eq!(std::env::var_os("Z"), parent_environment);
    match (mode.as_bytes(), outcome) {
        (b"bad-env" | b"sticky-cwd", RunOutcome::LaunchFailed(error)) => {
            assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
        }
        (b"missing-cwd", RunOutcome::LaunchFailed(error)) => {
            assert_eq!(error.raw_os_error(), Some(libc::ENOENT));
        }
        (b"hook-error", RunOutcome::LaunchFailed(error)) => {
            assert_eq!(error.raw_os_error(), Some(libc::EACCES));
        }
        (b"inherit" | b"replace" | b"clear", RunOutcome::Exited(status)) => assert_eq!(status.0, 0),
        (_, result) => panic!("unexpected supervised environment result {result:?} for {mode:?}"),
    }
    Ok(0)
}

fn check_path_coordinates() -> io::Result<()> {
    use std::path::{Path, absolute};

    for (spelling, name, parent) in [
        (
            b"//tool".as_slice(),
            Some(b"tool".as_slice()),
            Some(b"/".as_slice()),
        ),
        (b"/one//./two/.", Some(b"two"), Some(b"/one")),
        (b"./tool", Some(b"tool"), Some(b".")),
        (b"/one/..", None, Some(b"/one")),
        (b"/", None, None),
        (b"/dir/\xff", Some(b"\xff"), Some(b"/dir")),
    ] {
        let path = Path::new(OsStr::from_bytes(spelling));
        assert_eq!(path.file_name().map(OsStrExt::as_bytes), name);
        assert_eq!(path.parent().map(|p| p.as_os_str().as_bytes()), parent);
    }

    for (spelling, expected) in [
        (b"//one//./../two/".as_slice(), b"//one/../two/".as_slice()),
        (b"///one/./\xff", b"/one/\xff"),
    ] {
        assert_eq!(
            absolute(OsStr::from_bytes(spelling))?
                .as_os_str()
                .as_bytes(),
            expected
        );
    }
    let cwd = std::env::current_dir()?;
    let relative = absolute("./one//../two/")?;
    assert_eq!(
        relative.as_os_str().as_bytes(),
        cwd.join("one/../two/").as_os_str().as_bytes()
    );
    assert_eq!(
        absolute("").unwrap_err().kind(),
        io::ErrorKind::InvalidInput
    );
    Ok(())
}
