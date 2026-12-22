//! Exercise the production scratch attempt under symbolic platform replies.
//!
//! The mkdir and flock stubs supply syscall replies and thread-local errno.
//! A successful openat supplies a fresh directory descriptor for flock.
//! Filesystem state, actual permissions and close are outside this check.
//! The model permits one EINTR before a terminal openat reply.

use super::{ScratchPath, acquire::Acquire};
use rustix::fs::{Mode, OFlags};
use rustix::io::Errno;
use std::ffi::{CStr, OsStr};
use std::io;
use std::os::fd::{AsRawFd, BorrowedFd, FromRawFd, IntoRawFd, OwnedFd};
use std::os::unix::ffi::OsStrExt;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicI32, AtomicU8, Ordering::Relaxed};

static MKDIR_ERRNO: AtomicI32 = AtomicI32::new(0);
static OPEN_ERRNO: AtomicI32 = AtomicI32::new(0);
static LOCK_ERRNO: AtomicI32 = AtomicI32::new(0);
static FIRST_OPEN_INTERRUPTED: AtomicBool = AtomicBool::new(false);
static OPENED_FD: AtomicI32 = AtomicI32::new(0);
static PARENT_COMPONENT: AtomicU8 = AtomicU8::new(0);
static FINAL_COMPONENT: AtomicU8 = AtomicU8::new(0);
static CALL_COUNT: AtomicU8 = AtomicU8::new(0);

fn expected_path() -> [u8; 4] {
    [
        b'/',
        PARENT_COMPONENT.load(Relaxed),
        b'/',
        FINAL_COMPONENT.load(Relaxed),
    ]
}

unsafe extern "C" fn mkdir(path: *const libc::c_char, mode: libc::mode_t) -> libc::c_int {
    assert_eq!(CALL_COUNT.fetch_add(1, Relaxed), 0);
    assert_eq!(mode, 0o700);
    let expected = expected_path();
    // The stub checks the fixed path shape, including std's terminator.
    let path = unsafe { std::slice::from_raw_parts(path.cast::<u8>(), expected.len() + 1) };
    assert_eq!(path[..expected.len()], expected);
    assert_eq!(path[expected.len()], 0);
    libc_reply(MKDIR_ERRNO.load(Relaxed))
}

unsafe extern "C" fn flock(fd: libc::c_int, flags: libc::c_int) -> libc::c_int {
    let call = CALL_COUNT.fetch_add(1, Relaxed);
    assert_eq!(call, 2 + u8::from(FIRST_OPEN_INTERRUPTED.load(Relaxed)));
    assert_eq!(fd, OPENED_FD.load(Relaxed));
    assert_eq!(flags, libc::LOCK_EX);
    libc_reply(LOCK_ERRNO.load(Relaxed))
}

fn libc_reply(code: i32) -> libc::c_int {
    if code == 0 {
        0
    } else {
        // Both declarations of __errno_location use CBMC's same errno cell.
        unsafe { *libc::__errno_location() = code };
        -1
    }
}

fn open_directory(
    directory: BorrowedFd<'_>,
    path: &CStr,
    flags: OFlags,
    mode: Mode,
) -> Result<OwnedFd, Errno> {
    let call = CALL_COUNT.fetch_add(1, Relaxed);
    assert!(call == 1 || (call == 2 && FIRST_OPEN_INTERRUPTED.load(Relaxed)));
    assert_eq!(directory.as_raw_fd(), libc::AT_FDCWD);
    assert_eq!(path.to_bytes(), expected_path());
    assert_eq!(
        flags,
        OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC
    );
    assert_eq!(mode, Mode::empty());

    if call == 1 && FIRST_OPEN_INTERRUPTED.load(Relaxed) {
        return Err(Errno::INTR);
    }
    let code = OPEN_ERRNO.load(Relaxed);
    if code == 0 {
        // The modeled successful syscall transfers an already-open directory
        // descriptor. The harness consumes this owner without a real close.
        Ok(unsafe { OwnedFd::from_raw_fd(OPENED_FD.load(Relaxed)) })
    } else {
        Err(Errno::from_raw_os_error(code))
    }
}

#[kani::proof]
#[kani::unwind(6)]
#[kani::stub(libc::mkdir, mkdir)]
#[kani::stub(libc::flock, flock)]
#[kani::stub(rustix::backend::fs::syscalls::openat, open_directory)]
fn native_scratch_attempt_preserves_path_order_and_outcome() {
    let mkdir_errno = kani::any_where::<i32, _>(|e| (0..=4095).contains(e));
    let open_errno = kani::any_where::<i32, _>(|e| (0..=4095).contains(e) && *e != libc::EINTR);
    let lock_errno = kani::any_where::<i32, _>(|e| (0..=4095).contains(e));
    let retry: bool = kani::any();
    let handle = kani::any_where::<i32, _>(|fd| *fd >= 3);
    let name = kani::any_where::<u8, _>(|b| *b != 0 && *b != b'/' && *b != b'.');
    let parent_name = kani::any_where::<u8, _>(|b| *b != b'/');
    MKDIR_ERRNO.store(mkdir_errno, Relaxed);
    OPEN_ERRNO.store(open_errno, Relaxed);
    LOCK_ERRNO.store(lock_errno, Relaxed);
    FIRST_OPEN_INTERRUPTED.store(retry, Relaxed);
    OPENED_FD.store(handle, Relaxed);
    PARENT_COMPONENT.store(parent_name, Relaxed);
    FINAL_COMPONENT.store(name, Relaxed);

    // A byte path with a valid final component and a parent that can contain NUL.
    let path = [b'/', parent_name, b'/', name];
    let mut location = ScratchPath(PathBuf::from(OsStr::from_bytes(&path)));
    let result = Acquire::open(&mut location);
    kani::cover!(parent_name == 0 && CALL_COUNT.load(Relaxed) == 0);
    if parent_name == 0 {
        let error = result.unwrap_err();
        assert_eq!(error.raw_os_error(), None);
        assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
        assert_eq!(CALL_COUNT.load(Relaxed), 0);
        return;
    }

    let admitted = mkdir_errno == 0 || mkdir_errno == libc::EEXIST;
    match result {
        Ok(Some(file)) => {
            assert!(admitted && open_errno == 0);
            match location.lock(&file) {
                Ok(()) => assert_eq!(lock_errno, 0),
                Err(error) => {
                    assert_ne!(lock_errno, 0);
                    assert_eq!(error.raw_os_error(), Some(lock_errno));
                }
            }
            assert_eq!(file.into_raw_fd(), handle);
        }
        Ok(None) => {
            assert!(admitted && open_errno == libc::ENOENT);
        }
        Err(error) => {
            assert!(!admitted || (open_errno != 0 && open_errno != libc::ENOENT));
            assert_eq!(
                error.raw_os_error(),
                Some(if admitted { open_errno } else { mkdir_errno })
            );
        }
    }
    assert_eq!(
        CALL_COUNT.load(Relaxed),
        1 + u8::from(admitted)
            + u8::from(admitted && retry)
            + u8::from(admitted && open_errno == 0)
    );
    kani::cover!(mkdir_errno == libc::EACCES && open_errno == 0 && CALL_COUNT.load(Relaxed) == 1);
    kani::cover!(mkdir_errno == libc::EEXIST && open_errno == 0 && lock_errno == 0 && !retry);
    kani::cover!(
        mkdir_errno == libc::EEXIST && open_errno == libc::ENOENT && CALL_COUNT.load(Relaxed) == 2
    );
    kani::cover!(mkdir_errno == 0 && open_errno == libc::ENOTDIR && CALL_COUNT.load(Relaxed) == 2);
    kani::cover!(mkdir_errno == 0 && open_errno == 0 && lock_errno == libc::EINTR && retry);
}
