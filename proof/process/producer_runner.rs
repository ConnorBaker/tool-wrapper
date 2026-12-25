//! Observe the command handoff at the entry to the Verus-checked launch driver.

use super::watched_signals;
use crate::process::{
    ChildCleanup, SignalRestoration, UnrestoredStop, child, exec, launch, run_command,
    run_command_report,
};
use launch::{CommandResult as Outcome, Report};
use rustix::process::Pid;
use std::cell::Cell;
use std::ffi::{CStr, CString, OsStr};
use std::fs::File;
use std::io;
use std::os::fd::{AsRawFd, FromRawFd};
use std::os::unix::process::CommandExt;
use std::process::Command;
use std::sync::atomic::{AtomicI32, AtomicPtr, AtomicU8, Ordering::Relaxed};

static RETIRED: AtomicU8 = AtomicU8::new(0);
static DIAGNOSTIC: AtomicU8 = AtomicU8::new(0);
static CALLS: AtomicU8 = AtomicU8::new(0);
thread_local! {
    static OFFER: Cell<Option<Report<i32>>> = const { Cell::new(None) };
    static PAYLOAD: Cell<Option<(*const (), i32)>> = const { Cell::new(None) };
}

static LEASE: AtomicI32 = AtomicI32::new(-1);
static PID: AtomicI32 = AtomicI32::new(0);
static INDEX: AtomicU8 = AtomicU8::new(u8::MAX);
static BYTE: AtomicU8 = AtomicU8::new(0);

fn primary(&word: &i32) -> io::Error {
    if kani::any() {
        let error = io::Error::other("x");
        PAYLOAD.set(Some((
            std::ptr::from_ref(error.get_ref().unwrap()).cast(),
            word,
        )));
        error
    } else {
        io::Error::from_raw_os_error(word)
    }
}

fn error_word(error: &io::Error) -> i32 {
    if let Some((ptr, word)) = PAYLOAD.get() {
        assert_eq!(error.kind(), io::ErrorKind::Other);
        assert_eq!(
            std::ptr::from_ref(error.get_ref().unwrap()).cast::<()>(),
            ptr
        );
        word
    } else {
        error.raw_os_error().unwrap()
    }
}

// The harness changes only the error representation at handoff. The
// primary may be boxed. Cleanup and restoration always carry errno.
fn map_errors<E, T>(
    report: &Report<E>,
    primary: impl Fn(&E) -> T,
    os: impl Fn(&E) -> T,
) -> Report<T> {
    use ChildCleanup::*;
    use SignalRestoration::*;
    let outcome = match &report.outcome {
        Outcome::SetupFailed(e) => Outcome::SetupFailed(primary(e)),
        Outcome::LaunchFailed(e) => Outcome::LaunchFailed(primary(e)),
        Outcome::Exited(status) => Outcome::Exited(*status),
        Outcome::SupervisionFailed {
            error,
            cleanup,
            unrestored_stop,
        } => Outcome::SupervisionFailed {
            error: primary(error),
            cleanup: match cleanup {
                Reaped(status) => Reaped(*status),
                OwnershipLost => OwnershipLost,
                ProbeFailed(e) => ProbeFailed(os(e)),
                KillFailed(e) => KillFailed(os(e)),
                WaitFailed(e) => WaitFailed(os(e)),
            },
            unrestored_stop: unrestored_stop.as_ref().map(|stop| UnrestoredStop {
                signal: stop.signal,
                error: os(&stop.error),
            }),
        },
    };
    let reply = |r: &Result<(), E>| r.as_ref().map(|_| ()).map_err(&os);
    let restoration = match &report.restoration {
        Unchanged => Unchanged,
        Rollback { mask } => Rollback { mask: reply(mask) },
        Attempted { disposition, mask } => Attempted {
            disposition: reply(disposition),
            mask: reply(mask),
        },
    };
    Report {
        outcome,
        restoration,
    }
}

// A borrowed allocation in Command survives moves into the runner and diagnostic.
static DIR: AtomicPtr<u8> = AtomicPtr::new(std::ptr::null_mut());
fn directory(command: &Command) -> *mut u8 {
    let path = command.get_current_dir().unwrap();
    path.as_os_str().as_encoded_bytes().as_ptr().cast_mut()
}

fn parent_id() -> Pid {
    let raw: i32 = kani::any_where(|p| *p > 0);
    PID.store(raw, Relaxed);
    Pid::from_raw(raw).unwrap()
}

fn watched() -> libc::sigset_t {
    let bytes: [u8; size_of::<libc::sigset_t>()] = kani::any();
    let index: u8 = kani::any_where(|i| usize::from(*i) < bytes.len());
    INDEX.store(index, Relaxed);
    BYTE.store(bytes[usize::from(index)], Relaxed);
    // SAFETY: Linux sigset_t is integer storage and every byte is initialized.
    unsafe { std::mem::transmute(bytes) }
}

fn launch_model(
    command: &mut Command,
    lease: Option<&File>,
    pid: i32,
    mask: &libc::sigset_t,
) -> Report<io::Error> {
    assert_eq!(CALLS.fetch_add(1, Relaxed), 0);
    assert!(pid > 0);
    assert_eq!(pid, PID.load(Relaxed));
    let index = usize::from(INDEX.load(Relaxed));
    assert!(index < size_of::<libc::sigset_t>());
    // SAFETY: watched initializes the complete mask and selects an in-bounds offset.
    let actual = unsafe { *std::ptr::from_ref(mask).cast::<u8>().add(index) };
    assert_eq!(actual, BYTE.load(Relaxed));
    assert_eq!(
        lease.map(AsRawFd::as_raw_fd).unwrap_or(-1),
        LEASE.load(Relaxed)
    );
    assert_eq!(directory(command), DIR.load(Relaxed));
    command.current_dir("!");
    DIR.store(directory(command), Relaxed);
    let report = OFFER.take().unwrap();
    let result = map_errors(&report, primary, |&n| io::Error::from_raw_os_error(n));
    OFFER.set(Some(report));
    result
}

struct Retirement;

impl Drop for Retirement {
    fn drop(&mut self) {
        assert_eq!(CALLS.load(Relaxed), 1);
        assert_eq!(RETIRED.fetch_add(1, Relaxed), 0);
    }
}

fn observe_diagnostic(name: &OsStr, program: &OsStr, error: &io::Error) {
    assert_eq!(CALLS.load(Relaxed), 1);
    assert_eq!(RETIRED.load(Relaxed), 0);
    assert_eq!(DIAGNOSTIC.fetch_add(1, Relaxed), 0);
    let offered = OFFER.take().unwrap();
    let Outcome::LaunchFailed(word) = &offered.outcome else {
        panic!()
    };
    assert_eq!(name.as_encoded_bytes(), b"tool");
    assert_eq!(program.as_encoded_bytes(), b"x");
    assert_eq!(error_word(error), *word);
    OFFER.set(Some(offered));
}

// Kani does not lower the pinned core runtime strlen call. The borrowed
// bytes are exactly the initialized prefix before the CStr terminator.
unsafe fn c_str_borrow<'a>(value: *const std::ffi::c_char) -> &'a CStr {
    let pointer = value.cast::<u8>();
    let mut length = 0;
    // SAFETY: the CStr invariant supplies readable bytes through its first NUL.
    unsafe {
        while *pointer.add(length) != 0 {
            length += 1;
        }
        CStr::from_bytes_with_nul_unchecked(std::slice::from_raw_parts(pointer, length + 1))
    }
}

unsafe fn c_str_owner(value: *mut std::ffi::c_char) -> CString {
    // SAFETY: from_raw consumes the matching CString allocation. Its length
    // was unchanged while raw and includes exactly one terminating NUL.
    unsafe {
        let size = c_str_borrow(value).to_bytes_with_nul().len();
        CString::from_vec_with_nul_unchecked(Vec::from_raw_parts(value.cast(), size, size))
    }
}

#[kani::proof]
#[kani::unwind(5)]
#[kani::stub(launch::run, launch_model)]
#[kani::stub(rustix::process::getpid, parent_id)]
#[kani::stub(watched_signals, watched)]
#[kani::stub(exec::launch_failed, observe_diagnostic)]
#[kani::stub(CStr::from_ptr, c_str_borrow)]
#[kani::stub(CString::from_raw, c_str_owner)]
fn native_producer_returns_launch_result() {
    use Outcome::*;
    use SignalRestoration::Attempted;
    let expected: Report<i32> = kani::any();
    // A failed setup may require a rollback. Every later stage restores both parts.
    kani::assume(
        matches!(expected.outcome, SetupFailed(_))
            != matches!(expected.restoration, Attempted { .. }),
    );
    OFFER.set(Some(expected));
    let scratch = kani::any::<bool>().then(|| {
        let fd: i32 = kani::any_where(|fd| *fd >= 0);
        LEASE.store(fd, Relaxed);
        // SAFETY: the environment supplies one already-open descriptor for the lease.
        crate::scratch::runner_scratch(unsafe { File::from_raw_fd(fd) })
    });
    // The caller still owns the scratch lease when the command is retired.
    let scratch = std::mem::ManuallyDrop::new(scratch);
    let mut command = Command::new("x");
    command.current_dir("x");
    DIR.store(directory(&command), Relaxed);
    let retirement = Retirement;
    // SAFETY: the model never invokes this caller hook.
    unsafe {
        command.pre_exec(move || {
            std::hint::black_box(&retirement);
            Ok(())
        });
    }
    let diagnose = kani::any::<bool>();
    let lease = scratch
        .as_ref()
        .and_then(crate::scratch::ScratchDirectory::lease);
    let result = if diagnose {
        run_command_report(command, lease, Some(OsStr::new("tool")))
    } else {
        run_command(command, lease)
    };
    assert_eq!(CALLS.load(Relaxed), 1);
    let expected = OFFER.take().unwrap();
    assert_eq!(RETIRED.load(Relaxed), 1);
    assert_eq!(
        DIAGNOSTIC.load(Relaxed),
        u8::from(diagnose && matches!(expected.outcome, LaunchFailed(_)))
    );
    let result = std::mem::ManuallyDrop::new(result);
    assert_eq!(
        map_errors(&result, error_word, |e| e.raw_os_error().unwrap()),
        expected
    );
    let permit = result.authorizes_edit();
    let zero = matches!(expected.outcome, Exited(child::WaitStatus(0)));
    assert_eq!(
        permit,
        zero && matches!(
            expected.restoration,
            Attempted {
                disposition: Ok(()),
                mask: Ok(())
            }
        )
    );
    let boxed = PAYLOAD.get().is_some();
    let both = matches!(
        expected.restoration,
        Attempted {
            disposition: Err(_),
            mask: Err(_)
        }
    );
    kani::cover!(permit, "output edit admitted after both restores");
    kani::cover!(
        zero && both,
        "output refusal preserves both restoration failures"
    );
    kani::cover!(
        zero && !permit
            && matches!(
                expected.restoration,
                Attempted {
                    mask: Err(0),
                    disposition: Ok(())
                }
            ),
        "a zero error number is still a restoration failure"
    );
    match expected.outcome {
        SupervisionFailed {
            error,
            cleanup,
            unrestored_stop,
        } => {
            kani::cover!(
                matches!(cleanup, ChildCleanup::ProbeFailed(_)),
                "probe failure"
            );
            kani::cover!(
                matches!(cleanup, ChildCleanup::OwnershipLost),
                "lost ownership"
            );
            kani::cover!(
                matches!(cleanup, ChildCleanup::KillFailed(_)),
                "kill failure"
            );
            kani::cover!(!boxed, "supervision errno");
            kani::cover!(boxed, "original supervision error payload");
            kani::cover!(
                boxed && unrestored_stop.is_some(),
                "output refusal preserves boxed supervision error and stop failure"
            );
            kani::cover!(
                matches!(&unrestored_stop, Some(s) if s.signal==libc::SIGTSTP && s.error!=error),
                "job-control restoration retains its own signal and errno"
            );
            kani::cover!(
                matches!(cleanup,ChildCleanup::Reaped(s) if s.0!=error),
                "distinct cleanup wait word"
            );
            kani::cover!(
                matches!(cleanup,ChildCleanup::WaitFailed(n) if n!=error)
                    && matches!(expected.restoration,Attempted {disposition:Err(d),mask:Err(m)} if d!=m),
                "primary cleanup and restoration failures coexist"
            );
        }
        LaunchFailed(_) => {
            kani::cover!(!boxed, "launch errno");
            kani::cover!(boxed, "original launch error payload");
        }
        Exited(child::WaitStatus(word)) => {
            kani::cover!(word == 127 << 8, "child exited 127");
            kani::cover!(word == 0, "exact zero");
            kani::cover!(word == 1 << 16, "nonzero wait word with zero exit byte");
        }
        SetupFailed(_) => kani::cover!(
            matches!(
                expected.restoration,
                SignalRestoration::Rollback { mask: Err(_) }
            ),
            "setup and rollback failures"
        ),
    }
    kani::cover!(scratch.is_none(), "no scratch");
    kani::cover!(
        scratch.is_some() && LEASE.load(Relaxed) >= 0,
        "borrowed scratch lease"
    );
}
