//! Check the ownership transfer to Linux close and the interpretation of its reply.

use super::{direct, generated::DirectOutput};
use std::{fs::File, io, os::fd::FromRawFd, path::PathBuf};

unsafe extern "C" {
    fn close_script(fd: i32, raw: i32, errno: i32) -> usize;
    fn close_errno_samples() -> u32;
}

#[doc(hidden)]
pub fn check() {
    let fd: i32 = kani::any();
    kani::assume(fd >= 0);
    let failed: bool = kani::any();
    let errno: i32 = kani::any();
    kani::assume((1..=4095).contains(&errno));
    let raw = if failed { -1 } else { 0 };
    // SAFETY: The C model accepts this descriptor and the selected reply.
    assert_eq!(unsafe { close_script(fd, raw, errno) }, size_of::<i32>());
    // SAFETY: The modeled slot has one Rust owner and the close boundary
    // consumes it. The harness creates no other File for this slot.
    let file = unsafe { File::from_raw_fd(fd) };
    type Editor = fn(&mut crate::artifact::Artifact<'_>) -> io::Result<()>;
    let reply = <DirectOutput as direct::Output<PathBuf, File, Editor, io::Error>>::close(
        &mut DirectOutput,
        file,
    );
    match (failed, errno, reply) {
        (false, _, direct::Close::Released) | (true, libc::EINTR, direct::Close::Interrupted) => (),
        (true, _, direct::Close::Failed(error)) => {
            assert_ne!(errno, libc::EINTR);
            assert_eq!(error.raw_os_error(), Some(errno));
        }
        _ => panic!("close outcome disagrees with the syscall reply"),
    }
    // SAFETY: The model checks the close count before reporting errno samples.
    assert_eq!(unsafe { close_errno_samples() }, u32::from(failed));
    kani::cover!(!failed, "successful release ignores stale errno");
    kani::cover!(
        failed && errno == libc::EINTR,
        "interrupted release without retry"
    );
    kani::cover!(
        failed && errno == libc::EIO,
        "writeback failure preserves errno"
    );
}
