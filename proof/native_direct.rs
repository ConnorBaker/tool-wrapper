//! Bind direct output lookup, open and unlink to the exact native operands.

use super::direct::Output;
use super::generated::DirectOutput;
use crate::artifact::Artifact;
use crate::file_identity::Entry;
use rustix::fs::{self, AtFlags, Mode, OFlags, Stat};
use rustix::io::Errno;
use rustix::path::Arg;
use std::ffi::OsStr;
use std::fs::File;
use std::io;
use std::ops::Drop;
use std::os::fd::{AsFd, AsRawFd, FromRawFd, IntoRawFd, OwnedFd};
use std::os::unix::ffi::OsStrExt;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicI32, AtomicU8, Ordering::Relaxed};

type Editor = fn(&mut Artifact<'_>) -> io::Result<()>;

static PATH_BYTE: AtomicU8 = AtomicU8::new(0);
static FD: AtomicI32 = AtomicI32::new(0);
static ERRNO: AtomicI32 = AtomicI32::new(0);
static ATTEMPT: AtomicU8 = AtomicU8::new(0);
static INSPECT_ERROR: AtomicI32 = AtomicI32::new(0);
static CLOSED: AtomicBool = AtomicBool::new(false);
static RETRY: AtomicBool = AtomicBool::new(false);

fn exact_path<P: Arg>(path: P) {
    assert_eq!(
        path.as_cow_c_str().unwrap().to_bytes(),
        [PATH_BYTE.load(Relaxed)]
    );
}

fn cwd<D: AsFd>(directory: D) {
    assert_eq!(directory.as_fd().as_raw_fd(), libc::AT_FDCWD);
}

fn modeled_result() -> Result<(), Errno> {
    match ERRNO.load(Relaxed) {
        0 => Ok(()),
        error => Err(Errno::from_raw_os_error(error)),
    }
}

fn metadata() -> Stat {
    // SAFETY: on both supported Linux targets, Stat contains only integer data.
    let mut stat: Stat = unsafe { std::mem::zeroed() };
    stat.st_dev = 21;
    stat.st_ino = 22;
    stat.st_mode = libc::S_IFREG;
    stat.st_size = 23;
    stat.st_mtime = 24;
    stat.st_mtime_nsec = 25;
    stat.st_ctime = 26;
    stat.st_ctime_nsec = 27;
    stat.st_nlink = 28;
    stat
}

fn assert_entry(entry: Entry) {
    assert!(entry.regular);
    assert_eq!(entry.version.identity, (21, 22));
    assert_eq!(entry.version.size, 23);
    assert_eq!(entry.version.modified, (24, 25));
    assert_eq!(entry.version.changed, (26, 27));
    assert_eq!(entry.links, 28);
}

fn stat_at<P: Arg, D: AsFd>(dir: D, path: P, flags: AtFlags) -> Result<Stat, Errno> {
    assert_eq!(ATTEMPT.fetch_add(1, Relaxed), 0);
    cwd(dir);
    exact_path(path);
    assert_eq!(flags, AtFlags::SYMLINK_NOFOLLOW);
    modeled_result().map(|()| metadata())
}

fn open<P: Arg>(path: P, flags: OFlags, mode: Mode) -> Result<OwnedFd, Errno> {
    exact_path(path);
    assert_eq!(
        flags,
        OFlags::RDWR | OFlags::NOFOLLOW | OFlags::NOCTTY | OFlags::NONBLOCK | OFlags::CLOEXEC
    );
    assert!(mode.is_empty());
    let prior = ATTEMPT.fetch_add(1, Relaxed);
    if RETRY.load(Relaxed) && prior == 0 {
        Err(Errno::INTR)
    } else {
        assert_eq!(prior, u8::from(RETRY.load(Relaxed)));
        modeled_result()?;
        // SAFETY: this modeled open transfers the only owner of the selected slot.
        Ok(unsafe { OwnedFd::from_raw_fd(FD.load(Relaxed)) })
    }
}

fn fstat<D: AsFd>(file: D) -> Result<Stat, Errno> {
    assert_eq!(
        ATTEMPT.fetch_add(1, Relaxed),
        1 + u8::from(RETRY.load(Relaxed))
    );
    assert_eq!(file.as_fd().as_raw_fd(), FD.load(Relaxed));
    match INSPECT_ERROR.load(Relaxed) {
        0 => Ok(metadata()),
        error => Err(Errno::from_raw_os_error(error)),
    }
}

fn close(file: &mut OwnedFd) {
    assert_eq!(file.as_raw_fd(), FD.load(Relaxed));
    assert_eq!(ATTEMPT.load(Relaxed), 2 + u8::from(RETRY.load(Relaxed)));
    assert!(!CLOSED.swap(true, Relaxed));
}

fn unlink<P: Arg, D: AsFd>(dir: D, path: P, flags: AtFlags) -> Result<(), Errno> {
    assert_eq!(ATTEMPT.fetch_add(1, Relaxed), 0);
    cwd(dir);
    exact_path(path);
    assert!(flags.is_empty());
    modeled_result()
}

fn path() -> PathBuf {
    let byte = kani::any_where(|b| *b != 0 && *b != b'/');
    PATH_BYTE.store(byte, Relaxed);
    PathBuf::from(OsStr::from_bytes(&[byte]))
}

fn errno() -> i32 {
    let errno = kani::any_where(|e| (0..=4095).contains(e));
    ERRNO.store(errno, Relaxed);
    errno
}

#[kani::proof]
#[kani::unwind(6)]
#[kani::stub(fs::statat, stat_at)]
fn native_direct_lookup_preserves_entry_or_errno() {
    let path = path();
    let error = errno();
    let result = <DirectOutput as Output<PathBuf, File, Editor, io::Error>>::lookup(
        &mut DirectOutput,
        &path,
    );
    assert_eq!(ATTEMPT.load(Relaxed), 1);
    match result {
        Ok(Some(entry)) => {
            assert_eq!(error, 0);
            assert_entry(entry);
        }
        Ok(None) => assert_eq!(error, libc::ENOENT),
        Err(e) => {
            assert!(error != 0 && error != libc::ENOENT);
            assert_eq!(e.raw_os_error(), Some(error));
        }
    }
    kani::cover!(
        error == libc::ENOENT,
        "only ENOENT means direct path absent"
    );
}

#[kani::proof]
#[kani::unwind(6)]
#[kani::stub(fs::open, open)]
#[kani::stub(fs::fstat, fstat)]
#[kani::stub(<OwnedFd as Drop>::drop, close)]
fn native_direct_open_checks_the_new_descriptor() {
    let path = path();
    let error = errno();
    kani::assume(error != libc::EINTR);
    let fd = kani::any_where(|fd| *fd >= 3);
    FD.store(fd, Relaxed);
    let retry: bool = kani::any();
    RETRY.store(retry, Relaxed);
    let inspect_error = if kani::any() { libc::EIO } else { 0 };
    INSPECT_ERROR.store(inspect_error, Relaxed);
    let result =
        <DirectOutput as Output<PathBuf, File, Editor, io::Error>>::open(&mut DirectOutput, &path);
    assert_eq!(
        ATTEMPT.load(Relaxed),
        1 + u8::from(retry) + u8::from(error == 0)
    );
    assert_eq!(CLOSED.load(Relaxed), error == 0 && inspect_error != 0);
    let final_error = if error == 0 { inspect_error } else { error };
    match result {
        Ok((file, entry)) => {
            assert_eq!(final_error, 0);
            assert_eq!(file.into_raw_fd(), fd);
            assert_entry(entry);
        }
        Err(e) => {
            assert_ne!(final_error, 0);
            assert_eq!(e.raw_os_error(), Some(final_error));
        }
    }
    kani::cover!(
        retry && final_error == 0,
        "interrupted open retries and checks retained descriptor"
    );
    kani::cover!(error == libc::ELOOP, "no-follow open preserves ELOOP");
    kani::cover!(
        error == 0 && inspect_error != 0,
        "failed descriptor stat releases the new slot"
    );
}

#[kani::proof]
#[kani::unwind(6)]
#[kani::stub(fs::unlinkat, unlink)]
fn native_direct_unlink_uses_path_while_file_is_borrowed() {
    let path = path();
    let error = errno();
    let fd = kani::any_where(|fd| *fd >= 3);
    // SAFETY: the modeled caller holds this live descriptor through unlink.
    let file = unsafe { File::from_raw_fd(fd) };
    let result = <DirectOutput as Output<PathBuf, File, Editor, io::Error>>::unlink(
        &mut DirectOutput,
        &path,
        &file,
    );
    assert_eq!(ATTEMPT.load(Relaxed), 1);
    assert_eq!(file.into_raw_fd(), fd);
    assert_eq!(
        result.err().and_then(|e| e.raw_os_error()),
        (error != 0).then_some(error)
    );
    kani::cover!(error == libc::ENOENT, "unlink race is retained as ENOENT");
}
