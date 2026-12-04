//! Observe the concrete Runner at the entry to the Verus-checked launch driver.

use super::{LinuxLaunch, Pid, Tool, child, launch, producer};
use producer::Runner;
use std::fs::File;
use std::io;
use std::os::fd::{AsRawFd, FromRawFd};
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicI32, AtomicPtr, AtomicU8, Ordering::Relaxed};

static CALLS: AtomicU8 = AtomicU8::new(0);
static TAG: AtomicU8 = AtomicU8::new(0);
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

fn error_word(error: io::Error) -> i32 {
    let error = std::mem::ManuallyDrop::new(error);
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
    fn observed(&mut self, pid: i32, mask: &Self::Mask) -> producer::RunResult<Self::Error>;
}
fn launch_model<P: Observe, S>(
    parent: &mut P,
    _: &mut S,
    pid: i32,
    mask: &P::Mask,
) -> producer::RunResult<P::Error> {
    parent.observed(pid, mask)
}
impl Observe for LinuxLaunch<'_> {
    fn observed(&mut self, pid: i32, mask: &libc::sigset_t) -> producer::RunResult<io::Error> {
        assert_eq!(CALLS.fetch_add(1, Relaxed), 0);
        assert!(pid > 0);
        assert_eq!(pid, PID.load(Relaxed));
        let index = usize::from(INDEX.load(Relaxed));
        assert!(index < size_of::<libc::sigset_t>());
        // SAFETY: watched initializes the complete mask and selects an in-bounds offset.
        let actual = unsafe { *std::ptr::from_ref(mask).cast::<u8>().add(index) };
        assert_eq!(actual, BYTE.load(Relaxed));
        assert!(self.saved.is_none());
        assert_eq!(
            self.lease.map(AsRawFd::as_raw_fd).unwrap_or(-1),
            LEASE.load(Relaxed)
        );
        assert_eq!(directory(self.command), DIR.load(Relaxed));
        self.command.current_dir("!");
        DIR.store(directory(self.command), Relaxed);
        let word = WORD.load(Relaxed);
        match TAG.load(Relaxed) {
            0 => Err(error(word)),
            1 => Ok(child::Outcome::LaunchFailed(error(word))),
            _ => Ok(child::Outcome::Exited(child::WaitStatus(word))),
        }
    }
}

#[kani::proof]
#[kani::unwind(5)]
#[kani::stub(launch::run, launch_model)]
#[kani::stub(rustix::process::getpid, parent_id)]
#[kani::stub(super::watched_signals, watched)]
fn native_producer_returns_launch_result() {
    let word: i32 = kani::any();
    let tag: u8 = kani::any_where(|tag| *tag <= 2);
    WORD.store(word, Relaxed);
    TAG.store(tag, Relaxed);
    let scratch = kani::any::<bool>().then(|| {
        let fd: i32 = kani::any_where(|fd| *fd >= 0);
        LEASE.store(fd, Relaxed);
        // SAFETY: the environment supplies one already-open descriptor for the lease.
        crate::scratch::runner_scratch(unsafe { File::from_raw_fd(fd) })
    });
    // The oracle inspects the owners at handoff to completion, before their destruction.
    let scratch = std::mem::ManuallyDrop::new(scratch);
    let tool = Tool {
        name: Default::default(),
        args: vec![],
        launcher_options: vec![],
        argv0: Default::default(),
        installed: PathBuf::new(),
        vendor: PathBuf::new(),
        inputs: Default::default(),
    };
    let mut command = Command::new("x");
    command.current_dir("x");
    DIR.store(directory(&command), Relaxed);
    let (diagnostic, result) = Runner::supervise(&mut &tool, command, &scratch);
    assert_eq!(CALLS.load(Relaxed), 1);
    assert!(std::ptr::eq(diagnostic.tool, &tool));
    assert_eq!(directory(&diagnostic.command), DIR.load(Relaxed));
    std::mem::forget(diagnostic);
    let observed = match result {
        Err(error) => (0, error_word(error)),
        Ok(child::Outcome::LaunchFailed(error)) => (1, error_word(error)),
        Ok(child::Outcome::Exited(status)) => (2, status.0),
    };
    assert_eq!(observed, (tag, word));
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
