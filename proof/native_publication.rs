//! Bind the real publication adapter to its dependency calls.

use super::publication::{Lookup, Publication};
use super::{Artifact, Filesystem};
use rustix::fs::{self, AtFlags, RenameFlags, Stat};
use rustix::io::Errno;
use rustix::path::Arg;
use std::ffi::OsStr;
use std::fs::File;
use std::io;
use std::os::fd::{AsFd, AsRawFd, FromRawFd, IntoRawFd};
use std::os::unix::ffi::OsStrExt;
use std::path::PathBuf;
use std::sync::atomic::{AtomicI32, AtomicU8, AtomicU32, Ordering::Relaxed};

type Editor = fn(&mut Artifact<'_>) -> io::Result<()>;

static PARENT: AtomicI32 = AtomicI32::new(0);
static NAME: AtomicU8 = AtomicU8::new(0);
static SOURCE: AtomicU8 = AtomicU8::new(0);
static ERRNO: AtomicI32 = AtomicI32::new(0);
static MODE: AtomicU32 = AtomicU32::new(0);
static CALL: AtomicU8 = AtomicU8::new(0);

fn reply() -> Result<(), Errno> {
    let raw = ERRNO.load(Relaxed);
    if raw == 0 {
        Ok(())
    } else {
        Err(Errno::from_raw_os_error(raw))
    }
}

fn stat<P: Arg, D: AsFd>(dir: D, path: P, flags: AtFlags) -> Result<Stat, Errno> {
    assert_eq!(CALL.swap(1, Relaxed), 0);
    assert_eq!(dir.as_fd().as_raw_fd(), PARENT.load(Relaxed));
    assert_eq!(
        path.as_cow_c_str().unwrap().to_bytes(),
        [NAME.load(Relaxed)]
    );
    assert_eq!(flags, AtFlags::SYMLINK_NOFOLLOW);
    reply()?;
    // SAFETY: on both supported Linux targets, Stat contains only integer data.
    let mut stat: Stat = unsafe { std::mem::zeroed() };
    stat.st_mode = MODE.load(Relaxed);
    Ok(stat)
}

fn rename_check<P: Arg, Q: Arg, D: AsFd, F: AsFd>(old: D, from: P, new: F, name: Q) {
    assert_eq!(old.as_fd().as_raw_fd(), libc::AT_FDCWD);
    assert_eq!(new.as_fd().as_raw_fd(), PARENT.load(Relaxed));
    assert_eq!(
        from.as_cow_c_str().unwrap().to_bytes(),
        [b'/', SOURCE.load(Relaxed)]
    );
    assert_eq!(
        name.as_cow_c_str().unwrap().to_bytes(),
        [NAME.load(Relaxed)]
    );
}

fn rename<P: Arg, Q: Arg, D: AsFd, F: AsFd>(old: D, from: P, new: F, name: Q) -> Result<(), Errno> {
    assert_eq!(CALL.swap(2, Relaxed), 0);
    rename_check(old, from, new, name);
    reply()
}

fn rename_exclusive<P: Arg, Q: Arg, D: AsFd, F: AsFd>(
    old: D,
    from: P,
    new: F,
    name: Q,
    flags: RenameFlags,
) -> Result<(), Errno> {
    assert_eq!(CALL.swap(3, Relaxed), 0);
    assert_eq!(flags, RenameFlags::NOREPLACE);
    rename_check(old, from, new, name);
    reply()
}

fn filename() -> u8 {
    kani::any_where(|b| *b != 0 && *b != b'/' && *b != b'.')
}

fn parent() -> File {
    let fd: i32 = kani::any_where(|fd| *fd >= 3);
    PARENT.store(fd, Relaxed);
    // SAFETY: the modeled caller holds this live directory descriptor.
    unsafe { File::from_raw_fd(fd) }
}

fn error() -> i32 {
    let raw: i32 = kani::any_where(|e| (0..=4095).contains(e));
    ERRNO.store(raw, Relaxed);
    raw
}

#[kani::proof]
#[kani::unwind(6)]
#[kani::stub(fs::statat, stat)]
fn native_destination_checks_exact_directory_name_and_nofollow() {
    let parent = parent();
    let name = filename();
    NAME.store(name, Relaxed);
    let raw = error();
    let mode: u32 = kani::any();
    MODE.store(mode, Relaxed);

    let result = <Filesystem as Publication<PathBuf, File, Editor, io::Error>>::destination(
        &mut Filesystem,
        &parent,
        &[name],
    );
    assert_eq!(CALL.load(Relaxed), 1);
    match result {
        Lookup::Present(regular) => {
            assert_eq!(raw, 0);
            assert_eq!(regular, mode & libc::S_IFMT == libc::S_IFREG);
        }
        Lookup::Missing(e) => {
            assert_eq!(raw, libc::ENOENT);
            assert_eq!(e.raw_os_error(), Some(raw));
        }
        Lookup::Failed(e) => {
            assert!(raw != 0 && raw != libc::ENOENT);
            assert_eq!(e.raw_os_error(), Some(raw));
        }
    }
    kani::cover!(
        raw == 0 && mode & libc::S_IFMT == libc::S_IFLNK,
        "symlink entry stays nonregular"
    );
    kani::cover!(raw == libc::ENOENT, "absent destination preserves ENOENT");
    kani::cover!(raw == libc::ENOTDIR, "other lookup error stays a failure");
    let _ = parent.into_raw_fd();
}

#[kani::proof]
#[kani::unwind(6)]
#[kani::stub(fs::renameat, rename)]
#[kani::stub(fs::renameat_with, rename_exclusive)]
fn native_rename_checks_source_directory_and_exclusivity() {
    let parent = parent();
    let name = filename();
    NAME.store(name, Relaxed);
    let source = filename();
    SOURCE.store(source, Relaxed);
    let bytes = [b'/', source];
    let from = PathBuf::from(OsStr::from_bytes(&bytes));
    let raw = error();
    let exclusive: bool = kani::any();

    let result = <Filesystem as Publication<PathBuf, File, Editor, io::Error>>::rename(
        &mut Filesystem,
        &from,
        &parent,
        &[name],
        exclusive,
    );
    assert_eq!(CALL.load(Relaxed), if exclusive { 3 } else { 2 });
    assert_eq!(
        result.err().and_then(|e| e.raw_os_error()),
        (raw != 0).then_some(raw)
    );
    kani::cover!(!exclusive && raw == 0, "replacement uses renameat");
    kani::cover!(
        exclusive && raw == libc::EEXIST,
        "exclusive collision preserves EEXIST"
    );
    kani::cover!(
        exclusive && raw == libc::ENOSYS,
        "unavailable renameat2 preserves ENOSYS"
    );
    let _ = parent.into_raw_fd();
}

unsafe extern "C" {
    fn publication_sync_script(fd: i32, interruptions: u32, terminal: i32) -> u32;
    fn publication_sync_finished() -> u32;
}

/// Verify the production adapter and std sync above the libc ABI.
pub fn check_sync() {
    let descriptor = kani::any_where(|fd: &i32| *fd >= 3);
    let interruptions = kani::any_where(|count: &u32| *count <= 3);
    let terminal = kani::any_where(|e: &i32| (0..=4095).contains(e) && *e != libc::EINTR);
    // SAFETY: the linked script supplies every fsync success and errno for this descriptor.
    unsafe { publication_sync_script(descriptor, interruptions, terminal) };
    // SAFETY: the ABI model owns this slot for the duration of the call.
    let file = unsafe { File::from_raw_fd(descriptor) };
    let reply =
        <Filesystem as Publication<PathBuf, File, Editor, io::Error>>::sync(&mut Filesystem, &file);
    assert_eq!(
        reply.err().and_then(|error| error.raw_os_error()),
        (terminal != 0).then_some(terminal),
    );
    // SAFETY: validate that this call consumed the initialized script.
    unsafe { publication_sync_finished() };
    kani::cover!(
        interruptions == 3 && terminal == libc::EIO,
        "retry and return EIO"
    );
    kani::cover!(
        interruptions == 0 && terminal == 0,
        "success on the first attempt"
    );
    assert_eq!(file.into_raw_fd(), descriptor);
}
