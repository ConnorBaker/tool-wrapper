//! Observe the command handoff at the entry to the Verus-checked launch driver.

use super::{LinuxLaunch, watched_signals};
use crate::inheritance::HookTarget;
use crate::process::{
    ChildCleanup, RunOutcome, SignalRestoration, UnrestoredStop, child, exec, launch, run_command,
    run_command_report,
};
use rustix::process::Pid;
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
static TAG: AtomicU8 = AtomicU8::new(0);
static RESTORATION: AtomicU8 = AtomicU8::new(0);
static MASK_ERRNO: AtomicI32 = AtomicI32::new(0);
static ACTION_ERRNO: AtomicI32 = AtomicI32::new(0);
static CLEANUP: AtomicU8 = AtomicU8::new(0);
static CLEANUP_WORD: AtomicI32 = AtomicI32::new(0);
static STOP_SIGNAL: AtomicI32 = AtomicI32::new(0);
static STOP_ERRNO: AtomicI32 = AtomicI32::new(0);
static WORD: AtomicI32 = AtomicI32::new(0);
static LEASE: AtomicI32 = AtomicI32::new(-1);
static PID: AtomicI32 = AtomicI32::new(0);
static INDEX: AtomicU8 = AtomicU8::new(u8::MAX);
static BYTE: AtomicU8 = AtomicU8::new(0);

// Remember the boxed payload itself so replacing an error with its kind is observable.
static PAYLOAD: AtomicPtr<()> = AtomicPtr::new(std::ptr::null_mut());

fn error(word: i32) -> io::Error {
    if kani::any() {
        let e = io::Error::other("x");
        PAYLOAD.store(
            std::ptr::from_ref(e.get_ref().unwrap()).cast_mut().cast(),
            Relaxed,
        );
        e
    } else {
        io::Error::from_raw_os_error(word)
    }
}

fn error_word(error: &io::Error) -> i32 {
    let expected = PAYLOAD.load(Relaxed);
    if expected.is_null() {
        error.raw_os_error().unwrap()
    } else {
        assert_eq!(error.kind(), io::ErrorKind::Other);
        assert_eq!(
            std::ptr::from_ref(error.get_ref().unwrap()).cast::<()>(),
            expected.cast_const()
        );
        WORD.load(Relaxed)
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

trait Observe: launch::Parent {
    fn unrestored_stop() -> Option<UnrestoredStop<Self::Error>>;
    fn cleanup() -> ChildCleanup<Self::Error>;
    fn restoration() -> SignalRestoration<Self::Error>;
    fn observed(
        &mut self,
        command: &mut Self::Command,
        lease: Option<&<Self::Command as HookTarget>::File>,
        pid: i32,
        mask: &Self::Mask,
    ) -> launch::CommandResult<Self::Error>;
}

fn launch_model<P: Observe>(
    parent: &mut P,
    command: &mut P::Command,
    lease: Option<&<P::Command as HookTarget>::File>,
    _: &mut P::Signals,
    pid: i32,
    mask: &P::Mask,
) -> launch::Report<P::Error> {
    launch::Report {
        outcome: parent.observed(command, lease, pid, mask),
        restoration: P::restoration(),
    }
}

fn reply(errno: i32) -> io::Result<()> {
    if errno == 0 {
        Ok(())
    } else {
        Err(io::Error::from_raw_os_error(errno))
    }
}

impl Observe for LinuxLaunch {
    fn unrestored_stop() -> Option<UnrestoredStop<io::Error>> {
        let signal = STOP_SIGNAL.load(Relaxed);
        (signal != 0).then(|| UnrestoredStop {
            signal,
            error: io::Error::from_raw_os_error(STOP_ERRNO.load(Relaxed)),
        })
    }
    fn cleanup() -> ChildCleanup<io::Error> {
        let word = CLEANUP_WORD.load(Relaxed);
        match CLEANUP.load(Relaxed) {
            1 => ChildCleanup::Reaped(child::WaitStatus(word)),
            2 => ChildCleanup::OwnershipLost,
            3 => ChildCleanup::ProbeFailed(io::Error::from_raw_os_error(word)),
            4 => ChildCleanup::KillFailed(io::Error::from_raw_os_error(word)),
            _ => ChildCleanup::WaitFailed(io::Error::from_raw_os_error(word)),
        }
    }

    fn restoration() -> SignalRestoration<io::Error> {
        match RESTORATION.load(Relaxed) {
            0 => SignalRestoration::Unchanged,
            1 => SignalRestoration::Rollback {
                mask: reply(MASK_ERRNO.load(Relaxed)),
            },
            _ => SignalRestoration::Attempted {
                disposition: reply(ACTION_ERRNO.load(Relaxed)),
                mask: reply(MASK_ERRNO.load(Relaxed)),
            },
        }
    }
    fn observed(
        &mut self,
        command: &mut Command,
        lease: Option<&File>,
        pid: i32,
        mask: &libc::sigset_t,
    ) -> RunOutcome {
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
        let word = WORD.load(Relaxed);
        match TAG.load(Relaxed) {
            0 => RunOutcome::SupervisionFailed {
                error: error(word),
                cleanup: Self::cleanup(),
                unrestored_stop: Self::unrestored_stop(),
            },
            1 => RunOutcome::LaunchFailed(error(word)),
            2 => RunOutcome::Exited(child::WaitStatus(word)),
            _ => RunOutcome::SetupFailed(error(word)),
        }
    }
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
    assert_eq!(TAG.load(Relaxed), 1);
    assert_eq!(name.as_encoded_bytes(), b"tool");
    assert_eq!(program.as_encoded_bytes(), b"x");
    assert_eq!(error_word(error), WORD.load(Relaxed));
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
    let word: i32 = kani::any();
    let tag: u8 = kani::any_where(|tag| *tag <= 3);
    let restoration = if tag == 3 {
        kani::any_where(|v: &u8| *v < 2)
    } else {
        2
    };
    let mask_errno: i32 = kani::any();
    let action_errno: i32 = kani::any();
    let cleanup = if tag == 0 {
        kani::any_where(|v: &u8| (1..6).contains(v))
    } else {
        0
    };
    let cleanup_word: i32 = kani::any();
    let stop_signal: i32 = if tag == 0 { kani::any() } else { 0 };
    let stop_errno: i32 = kani::any();
    STOP_SIGNAL.store(stop_signal, Relaxed);
    STOP_ERRNO.store(stop_errno, Relaxed);
    RESTORATION.store(restoration, Relaxed);
    MASK_ERRNO.store(mask_errno, Relaxed);
    ACTION_ERRNO.store(action_errno, Relaxed);
    CLEANUP.store(cleanup, Relaxed);
    CLEANUP_WORD.store(cleanup_word, Relaxed);
    WORD.store(word, Relaxed);
    TAG.store(tag, Relaxed);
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
    assert_eq!(RETIRED.load(Relaxed), 1);
    assert_eq!(DIAGNOSTIC.load(Relaxed), u8::from(diagnose && tag == 1));
    // The launch model supplies both restore replies for every exited child.
    let authorized = result.authorizes_edit();
    assert_eq!(
        authorized,
        tag == 2 && word == 0 && action_errno == 0 && mask_errno == 0
    );
    kani::cover!(authorized, "output edit admitted after both restores");
    kani::cover!(
        !authorized && tag == 2 && word == 0 && action_errno != 0 && mask_errno != 0,
        "output refusal preserves both restoration failures"
    );
    kani::cover!(
        !authorized && tag == 0 && !PAYLOAD.load(Relaxed).is_null() && stop_signal != 0,
        "output refusal preserves boxed supervision error and stop failure"
    );
    // Observe the public handoff before the caller drops its arbitrary error payloads.
    let result = std::mem::ManuallyDrop::new(result);
    let (cleanup_result, stop) = match &result.outcome {
        RunOutcome::SupervisionFailed {
            cleanup,
            unrestored_stop,
            ..
        } => (Some(cleanup), unrestored_stop.as_ref()),
        _ => (None, None),
    };
    assert_eq!(
        stop.map(|s| (s.signal, s.error.raw_os_error().unwrap())),
        (stop_signal != 0).then_some((stop_signal, stop_errno))
    );
    kani::cover!(
        stop_signal == libc::SIGTSTP && stop_errno != word && tag == 0,
        "job-control restoration retains its own signal and errno"
    );
    let errno = |result: &io::Result<()>| match result {
        Err(e) => e.raw_os_error().unwrap(),
        Ok(()) => 0,
    };
    let observed_restore = match &result.restoration {
        SignalRestoration::Unchanged => (0, 0, 0),
        SignalRestoration::Rollback { mask } => (1, 0, errno(mask)),
        SignalRestoration::Attempted { disposition, mask } => (2, errno(disposition), errno(mask)),
    };
    assert_eq!(
        observed_restore,
        (
            restoration,
            if restoration == 2 { action_errno } else { 0 },
            if restoration != 0 { mask_errno } else { 0 }
        )
    );
    let observed_cleanup = match cleanup_result {
        None => (0, 0),
        Some(ChildCleanup::Reaped(status)) => (1, status.0),
        Some(ChildCleanup::OwnershipLost) => (2, 0),
        Some(ChildCleanup::ProbeFailed(e)) => (3, e.raw_os_error().unwrap()),
        Some(ChildCleanup::KillFailed(e)) => (4, e.raw_os_error().unwrap()),
        Some(ChildCleanup::WaitFailed(e)) => (5, e.raw_os_error().unwrap()),
    };
    assert_eq!(
        observed_cleanup,
        (
            cleanup,
            if cleanup == 0 || cleanup == 2 {
                0
            } else {
                cleanup_word
            }
        )
    );
    kani::cover!(
        cleanup == 1 && cleanup_word != word,
        "distinct cleanup wait word"
    );
    kani::cover!(
        tag == 0
            && cleanup == 5
            && restoration == 2
            && mask_errno != 0
            && action_errno != 0
            && mask_errno != action_errno
            && cleanup_word != word,
        "primary cleanup and restoration failures coexist"
    );
    let observed = match &result.outcome {
        RunOutcome::SupervisionFailed { error, .. } => (0, error_word(error)),
        RunOutcome::LaunchFailed(error) => (1, error_word(error)),
        RunOutcome::Exited(status) => (2, status.0),
        RunOutcome::SetupFailed(error) => (3, error_word(error)),
    };
    let blocked_completion =
        tag == 2 && word == 0 && (observed_restore.1 != 0 || observed_restore.2 != 0);
    assert_eq!(observed, (tag, word));
    kani::cover!(
        blocked_completion,
        "zero exit blocked by restoration failure"
    );
    let boxed = !PAYLOAD.load(Relaxed).is_null();
    kani::cover!(observed.0 == 0 && !boxed, "supervision errno");
    kani::cover!(observed.0 == 1 && !boxed, "launch errno");
    kani::cover!(
        observed.0 == 0 && boxed,
        "original supervision error payload"
    );
    kani::cover!(observed.0 == 1 && boxed, "original launch error payload");
    kani::cover!(observed == (2, 127 << 8), "child exited 127");
    kani::cover!(observed == (2, 0), "exact zero");
    kani::cover!(
        observed == (2, 1 << 16),
        "nonzero wait word with zero exit byte"
    );
    kani::cover!(scratch.is_none(), "no scratch");
    kani::cover!(
        scratch.is_some() && LEASE.load(Relaxed) >= 0,
        "borrowed scratch lease"
    );
}
