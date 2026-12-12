//! Check the native staging entry against exact descriptor and buffer observations.
use super::InputFiles;
use rustix::fs::{MemfdFlags, memfd_create as create_memfd};
use rustix::io::Errno;
use std::ffi::CStr;
use std::fs::File;
use std::io;
use std::ops::Drop;
use std::os::fd::{AsFd, AsRawFd, FromRawFd, IntoRawFd, OwnedFd};
use std::os::unix::fs::FileExt;
use std::sync::Arc;
use std::sync::atomic::{AtomicI32, AtomicU8, Ordering::Relaxed};

const CREATED: u8 = 1;
const WROTE_PREFIX: u8 = 2;
const WROTE_TAIL: u8 = 3;
const DUPLICATED: u8 = 4;
const SOURCE: i32 = 1;
const NEW: i32 = 5;
const PRIOR: i32 = 6;

static STEP: AtomicU8 = AtomicU8::new(0);
static CLOSES: AtomicU8 = AtomicU8::new(0);
static LABEL: AtomicU8 = AtomicU8::new(0);
static BYTE: AtomicU8 = AtomicU8::new(0);
static FAILURE: AtomicI32 = AtomicI32::new(0);

fn witness(slot: i32) -> OwnedFd {
    // SAFETY: the modeled kernel has transferred ownership of this open slot.
    unsafe { OwnedFd::from_raw_fd(slot) }
}

fn create<P: rustix::path::Arg>(label: P, flags: MemfdFlags) -> Result<OwnedFd, Errno> {
    assert!(STEP.swap(CREATED, Relaxed) == 0);
    assert!(label.as_cow_c_str().unwrap().to_bytes() == [LABEL.load(Relaxed)]);
    assert!(flags == MemfdFlags::CLOEXEC);
    Ok(witness(SOURCE))
}

fn write(file: &File, bytes: &[u8], offset: u64) -> io::Result<usize> {
    assert!(CLOSES.load(Relaxed) == 0 && file.as_raw_fd() == SOURCE);
    let byte = BYTE.load(Relaxed);
    if STEP.load(Relaxed) == CREATED {
        assert!(offset == 0 && bytes == [byte, !byte]);
        STEP.store(WROTE_PREFIX, Relaxed);
        return Ok(1);
    }
    assert!(STEP.swap(WROTE_TAIL, Relaxed) == WROTE_PREFIX);
    assert!(offset == 1 && bytes == [!byte]);
    let errno = FAILURE.load(Relaxed);
    if errno == 0 {
        Ok(1)
    } else {
        Err(io::Error::from_raw_os_error(errno))
    }
}

fn duplicate<F: AsFd>(file: F, minimum: i32) -> Result<OwnedFd, Errno> {
    assert!(STEP.swap(DUPLICATED, Relaxed) == WROTE_TAIL);
    assert!(CLOSES.load(Relaxed) == 0 && FAILURE.load(Relaxed) == 0);
    assert!(file.as_fd().as_raw_fd() == SOURCE && minimum == 3);
    Ok(witness(NEW))
}

fn close(file: &mut OwnedFd) {
    assert!(file.as_raw_fd() == SOURCE);
    assert!(CLOSES.fetch_add(1, Relaxed) == 0);
}

// Equal words are still distinct occurrences. Observe the actual Rust
// iterator and callback addresses through the first refusal, if any.
#[kani::proof]
#[kani::unwind(5)]
fn response_admission_visits_each_occurrence_once() {
    let words = [const { Vec::new() }; 3];
    let len: usize = kani::any();
    let accepted: usize = kani::any();
    kani::assume(accepted <= len && len <= words.len());
    let input = &words[..len];
    let count = std::cell::Cell::new(0);
    let result = crate::staged::accepted_image(
        input,
        |word| {
            let i = count.get();
            assert!(i < len && std::ptr::eq(word, &input[i]));
            count.set(i + 1);
            i < accepted
        },
        |frame| {
            assert!(accepted == len && count.get() == len);
            assert!(std::ptr::eq(frame, input));
            Vec::new()
        },
    );
    assert!(result.err() == (accepted < len).then_some(accepted));
    assert!(count.get() == accepted + usize::from(accepted < len));
    kani::cover!(len == 0, "an empty response still reaches its encoder");
    kani::cover!(
        len == 3 && accepted == 1,
        "the second equal word stops admission"
    );
    kani::cover!(accepted == 3, "all three equal words reach the encoder");
}

fn staged<const FAILS: bool>() -> bool {
    let encoded: u8 = kani::any();
    let word: u8 = kani::any();
    let name: u8 = kani::any();
    kani::assume(name != 0 && word != 0);
    let raw_label = [name, 0];
    let label = CStr::from_bytes_with_nul(&raw_label).unwrap();
    let prior = Arc::new(File::from(witness(PRIOR)));
    let mut inputs = InputFiles::default();
    inputs.0.push(Arc::clone(&prior));
    LABEL.store(name, Relaxed);
    BYTE.store(encoded, Relaxed);
    let errno: i32 = if FAILS { kani::any() } else { 0 };
    kani::assume(!FAILS || ((1..=4095).contains(&errno) && errno != libc::EINTR));
    FAILURE.store(errno, Relaxed);

    let words = [vec![word]];
    let result = inputs.stage_encoded(
        label,
        &words,
        |candidate| candidate == &[word],
        |frame| {
            assert!(frame.len() == 1 && frame[0] == [word]);
            vec![encoded, !encoded]
        },
    );
    assert!(Arc::ptr_eq(&inputs.0[0], &prior));
    assert!(CLOSES.load(Relaxed) == 1);
    let covered = if FAILS {
        assert!(
            matches!(result, Err(crate::staged::StageError::Store(e)) if e.operation == crate::staged::StoreOperation::Write && e.source.raw_os_error() == Some(errno))
        );
        assert!(inputs.0.len() == 1 && STEP.load(Relaxed) == WROTE_TAIL);
        errno == libc::EIO
    } else {
        let path = result.unwrap();
        assert!(path.len() == 15 && &path[..8] == b"/proc/se" && &path[8..] == b"lf/fd/5");
        assert!(inputs.0.len() == 2 && STEP.load(Relaxed) == DUPLICATED);
        let owner = Arc::into_inner(inputs.0.pop().unwrap()).unwrap();
        assert!(owner.into_raw_fd() == NEW);
        name == 255
    };
    drop(inputs);
    assert!(Arc::into_inner(prior).unwrap().into_raw_fd() == PRIOR);
    covered
}

macro_rules! check_stage {
    ($name:ident, $fails:literal, $witness:literal) => {
        #[kani::proof]
        #[kani::unwind(5)]
        #[kani::stub(create_memfd, create)]
        #[kani::stub(<File as FileExt>::write_at, write)]
        #[kani::stub(rustix::io::fcntl_dupfd_cloexec, duplicate)]
        #[kani::stub(<OwnedFd as Drop>::drop, close)]
        fn $name() {
            let covered = staged::<$fails>();
            kani::cover!(covered, $witness);
        }
    };
}

check_stage!(
    native_response_registration_keeps_its_relocated_slot,
    false,
    "response image moves above stdio with the prior owner retained"
);
check_stage!(
    native_response_write_failure_closes_its_candidate,
    true,
    "partial response write rolls back its unpublished slot"
);
