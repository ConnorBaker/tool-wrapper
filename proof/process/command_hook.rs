//! Exercise the installed closure with real File owners. Only the
//! returning fcntl results and OwnedFd destructor are modeled.

use super::callback;
use rustix::io::{Errno, FdFlags};
use std::fs::File;
use std::ops::Drop;
use std::os::fd::{AsFd, AsRawFd, FromRawFd, OwnedFd};
use std::sync::atomic::{AtomicU8, Ordering::Relaxed};

static FAIL: AtomicU8 = AtomicU8::new(0);
static CALLS: AtomicU8 = AtomicU8::new(0);
static INHERITED: AtomicU8 = AtomicU8::new(0);
static CLOSED: AtomicU8 = AtomicU8::new(0);

fn set<F: AsFd>(file: F, flags: FdFlags) -> Result<(), Errno> {
    let fd = file.as_fd().as_raw_fd();
    assert_eq!(flags, FdFlags::empty());
    assert_eq!(CLOSED.load(Relaxed), 0);
    assert_eq!(fd, 3 + i32::from(CALLS.fetch_add(1, Relaxed)));
    let bit = 1u8 << fd;
    if FAIL.load(Relaxed) & bit != 0 {
        return Err(Errno::from_raw_os_error(fd));
    }
    let prior = INHERITED.load(Relaxed);
    INHERITED.store(prior | bit, Relaxed);
    Ok(())
}

fn close(owner: &mut OwnedFd) {
    INHERITED.fetch_and(!(1 << owner.as_raw_fd()), Relaxed);
    assert_eq!(
        owner.as_raw_fd(),
        3 + i32::from(CLOSED.fetch_add(1, Relaxed))
    );
}

#[kani::proof]
#[kani::unwind(6)]
#[kani::stub(rustix::io::fcntl_setfd, set)]
#[kani::stub(<OwnedFd as Drop>::drop, close)]
fn command_closure_retains_and_releases_its_files() {
    let (enable, called): (u8, bool) = kani::any();
    FAIL.store(enable, Relaxed);
    // SAFETY: The model transfers three distinct live slots to the closure.
    let files = unsafe {
        vec![
            File::from_raw_fd(3),
            File::from_raw_fd(4),
            File::from_raw_fd(5),
        ]
    };
    let callback = callback(files);
    let (errno, inherited, attempts) = match (called, enable & 56) {
        (false, _) => (None, 0, 0),
        (true, 0) => (None, 56, 3),
        (true, 32) => (Some(5), 24, 3),
        (true, mask) if mask & 8 == 0 => (Some(4), 8, 2),
        (true, _) => (Some(3), 0, 1),
    };
    if called {
        let result = callback();
        assert_eq!(result.is_ok(), errno.is_none());
        assert_eq!(result.err().and_then(|e| e.raw_os_error()), errno);
        kani::cover!(errno == Some(3), "failure at first descriptor");
        kani::cover!(errno == Some(4), "failure at second descriptor");
        kani::cover!(errno == Some(5), "failure at third descriptor");
    }
    assert_eq!(INHERITED.load(Relaxed), inherited);
    assert_eq!(CALLS.load(Relaxed), attempts);
    assert_eq!(CLOSED.load(Relaxed), 0);
    drop(callback);
    assert_eq!(CLOSED.load(Relaxed), 3);
    assert_eq!(CALLS.load(Relaxed), attempts);
    assert_eq!(INHERITED.load(Relaxed), 0);
    kani::cover!(!called, "uncalled hook dropped");
    kani::cover!(inherited == 56, "all three enabled");
    kani::cover!(inherited == 8, "partial activation closes all three");
}
