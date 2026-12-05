//! Check the native Unix FileExt operands and its conversion of libc results.

use std::fs::File;
use std::mem::ManuallyDrop;
use std::os::{fd::FromRawFd, unix::fs::FileExt};

unsafe extern "C" {
    fn positioned_script(
        fd: i32,
        ptr: *const u8,
        len: usize,
        offset: i64,
        write: i32,
        result: isize,
        errno: i32,
    ) -> usize;
    fn positioned_errno_samples() -> u32;
}

#[kani::proof]
#[kani::unwind(7)]
fn native_positioned_io_matches_linux_abi() {
    let fd: i32 = kani::any();
    kani::assume(fd >= 0);
    // SAFETY: The C model supplies this open descriptor for the operation.
    // It models no close; keep the synthetic descriptor out of Drop.
    let file = ManuallyDrop::new(unsafe { File::from_raw_fd(fd) });
    let offset: u64 = kani::any();
    let start = usize::from(kani::any::<bool>());
    let len = usize::from(kani::any::<u8>());
    kani::assume(len <= 3);
    let mut backing = [31u8; 5];
    let buf = &mut backing[start..start + len];
    let write: bool = kani::any();
    let result: isize = kani::any();
    kani::assume((-1..=len as isize).contains(&result));
    let errno: i32 = kani::any();
    kani::assume((1..=4095).contains(&errno));

    // SAFETY: The model retains the pointer for one call within the slice lifetime.
    let width = unsafe {
        positioned_script(
            fd,
            buf.as_ptr(),
            len,
            offset as i64,
            write.into(),
            result,
            errno,
        )
    };
    assert_eq!(width, size_of::<i64>());
    let actual = if write {
        file.write_at(buf, offset)
    } else {
        file.read_at(buf, offset)
    };
    // SAFETY: The linked model checks the call count and returns the observed errno samples.
    assert_eq!(
        unsafe { positioned_errno_samples() },
        u32::from(result == -1)
    );
    assert_eq!(
        actual.map_err(|e| e.raw_os_error()),
        if result == -1 {
            Err(Some(errno))
        } else {
            Ok(result as usize)
        }
    );
    if !write && result > 0 {
        assert_eq!(buf[0], 42);
    }

    kani::cover!(
        write && offset > i64::MAX as u64 && result == -1,
        "write signed offset with errno"
    );
    kani::cover!(
        !write && start == 1 && result == 1 && len == 3,
        "short interior read"
    );
    kani::cover!(!write && result == -1, "failed read");
    kani::cover!(write && result == 0 && len == 0, "empty write succeeds");
}

fn main() {}
