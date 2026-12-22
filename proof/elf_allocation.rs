//! Check the allocation-failure refinement of a production artifact read.

use super::{Artifact, FileArtifact};
use std::{fs::File, io, mem::ManuallyDrop, os::fd::FromRawFd};

unsafe extern "C" {
    fn fail_artifact_reservation(count: usize) -> i32;
    fn artifact_reservation_attempts() -> u32;
}

/// A failed reservation reports its cause before any positioned read.
pub fn check() {
    let offset: u64 = kani::any();
    let count: u64 = kani::any();
    let fd: i32 = kani::any();
    let limit = isize::MAX as u64;
    kani::assume(fd >= 0 && offset < limit && count > 0 && count <= limit - offset);
    // SAFETY: The ABI model supplies the borrowed slot and models no close.
    let file = ManuallyDrop::new(unsafe { File::from_raw_fd(fd) });
    let mut artifact = Artifact::File(FileArtifact {
        file: &file,
        size: offset + count,
    });
    // SAFETY: The model checks the allocation size for this one read.
    assert_eq!(unsafe { fail_artifact_reservation(count as usize) }, 0);
    let result = artifact.read(offset, count);
    assert!(result.is_err_and(|error| error.kind() == io::ErrorKind::OutOfMemory));
    // SAFETY: The model returns its recorded count and disarms the fault.
    assert_eq!(unsafe { artifact_reservation_attempts() }, 1);
    kani::cover!(offset == 0 && count == 64, "failed ELF header reservation");
    kani::cover!(
        offset > u64::from(u32::MAX) && count == 192,
        "failed reservation at a large file offset"
    );
    kani::cover!(
        count > u64::from(u32::MAX),
        "failed reservation with a large byte count"
    );
}
