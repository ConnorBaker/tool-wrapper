//! Check the native staging entry against exact descriptor and buffer observations.
use super::{Cause, Failure, FileError, Group, InputFiles, Syntax, Walker};
use crate::staged::{StageError, StoreOperation};
use rustix::fs::{MemfdFlags, memfd_create as create_memfd};
use rustix::io::Errno;
use std::ffi::CStr;
use std::fs::File;
use std::io;
use std::ops::Drop;
use std::os::fd::{AsFd, AsRawFd, FromRawFd, OwnedFd};
use std::os::unix::fs::FileExt;
use std::sync::atomic::{AtomicI32, AtomicU8, Ordering::Relaxed};

const CREATE: u8 = 1;
const WRITE_PREFIX: u8 = 2;
const WRITE_TAIL: u8 = 3;
const DUPLICATE: u8 = 4;
const SOURCE: i32 = 1;
const NEW: i32 = 5;
const PRIOR: i32 = 6;

static STEP: AtomicU8 = AtomicU8::new(0);
static CLOSES: AtomicU8 = AtomicU8::new(0);
static LABEL: AtomicU8 = AtomicU8::new(0);
static BYTE: AtomicU8 = AtomicU8::new(0);
static FAIL_AT: AtomicU8 = AtomicU8::new(0);
static ERRNO: AtomicI32 = AtomicI32::new(0);

fn attempt(previous: u8, step: u8) -> Result<(), Errno> {
    assert_eq!(STEP.swap(step, Relaxed), previous);
    if FAIL_AT.load(Relaxed) == step {
        Err(Errno::from_raw_os_error(ERRNO.load(Relaxed)))
    } else {
        Ok(())
    }
}

fn witness(slot: i32) -> OwnedFd {
    // SAFETY: the modeled kernel has transferred ownership of this open slot.
    unsafe { OwnedFd::from_raw_fd(slot) }
}

fn create<P: rustix::path::Arg>(label: P, flags: MemfdFlags) -> Result<OwnedFd, Errno> {
    assert!(label.as_cow_c_str().unwrap().to_bytes() == [LABEL.load(Relaxed)]);
    assert!(flags == MemfdFlags::CLOEXEC);
    attempt(0, CREATE)?;
    Ok(witness(SOURCE))
}

fn write(file: &File, bytes: &[u8], offset: u64) -> io::Result<usize> {
    assert!(CLOSES.load(Relaxed) == 0 && file.as_raw_fd() == SOURCE);
    let byte = BYTE.load(Relaxed);
    if STEP.load(Relaxed) == CREATE {
        assert!(offset == 0 && bytes == [byte, !byte]);
        attempt(CREATE, WRITE_PREFIX)?;
    } else {
        assert!(offset == 1 && bytes == [!byte]);
        attempt(WRITE_PREFIX, WRITE_TAIL)?;
    }
    Ok(1)
}

fn duplicate<F: AsFd>(file: F, minimum: i32) -> Result<OwnedFd, Errno> {
    assert_eq!(CLOSES.load(Relaxed), 0);
    assert!(file.as_fd().as_raw_fd() == SOURCE && minimum == 3);
    attempt(WRITE_TAIL, DUPLICATE)?;
    Ok(witness(NEW))
}

fn close(file: &mut OwnedFd) {
    let slot = match CLOSES.fetch_add(1, Relaxed) {
        0 if STEP.load(Relaxed) == 0 || FAIL_AT.load(Relaxed) == CREATE => PRIOR,
        0 => SOURCE,
        1 => PRIOR,
        2 => NEW,
        _ => unreachable!(),
    };
    assert_eq!(file.as_raw_fd(), slot);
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

// The native fixture starts at a completed frame, after traversal and before
// admission. Invoke the walker's own grammar hooks and diagnostic mapping.
struct Encoding {
    word: u8,
    encoded: u8,
}
impl Syntax for Encoding {
    type Word<'a> = ();
    const STAGED_NAME: &'static CStr = c"fixture";
    fn next<'a>(&self, _: &'a [Vec<u8>], _: Option<&std::path::Path>) -> io::Result<Group<'a, ()>> {
        unreachable!()
    }
    fn decode(&self, _: &[u8]) -> io::Result<Vec<Vec<u8>>> {
        unreachable!()
    }
    fn can_encode(&self, candidate: &[u8]) -> bool {
        candidate == [self.word]
    }
    fn encode(&self, frame: &[Vec<u8>]) -> Vec<u8> {
        assert!(frame.len() == 1 && frame[0] == [self.word]);
        vec![self.encoded, !self.encoded]
    }
}

fn staged(failure: Option<StoreOperation>) -> bool {
    let encoded: u8 = kani::any();
    let word: u8 = kani::any();
    let name: u8 = kani::any();
    kani::assume(name != 0 && word != 0);
    let raw_label = [name, 0];
    let label = CStr::from_bytes_with_nul(&raw_label).unwrap();
    let mut inputs = InputFiles::default();
    inputs.0.push(File::from(witness(PRIOR)));
    LABEL.store(name, Relaxed);
    BYTE.store(encoded, Relaxed);
    let errno: i32 = kani::any();
    kani::assume((1..=4095).contains(&errno));
    let failed_step = match failure {
        Some(StoreOperation::Create) => CREATE,
        Some(StoreOperation::Write) => {
            kani::assume(errno != libc::EINTR);
            WRITE_TAIL
        }
        Some(StoreOperation::Duplicate) => DUPLICATE,
        None => 0,
    };
    FAIL_AT.store(failed_step, Relaxed);
    ERRNO.store(errno, Relaxed);

    let mut walker = Walker {
        syntax: Encoding { word, encoded },
        remaining: 0,
        files: inputs,
        editor: |()| unreachable!(),
    };
    let changed: bool = kani::any();
    let revised = changed.then(|| vec![vec![word]]);
    let result = walker.finish_child(vec![name], revised, label);
    let inputs = walker.files;
    assert_eq!(inputs.0[0].as_raw_fd(), PRIOR);
    kani::cover!(!changed, "reused child needs no owner");
    if !changed {
        assert!(matches!(result, Ok(None)));
        assert!(STEP.load(Relaxed) == 0 && CLOSES.load(Relaxed) == 0);
        assert!(inputs.0.len() == 1);
        drop(inputs);
        assert_eq!(CLOSES.load(Relaxed), 1);
        return false;
    }
    let candidate = u8::from(failure != Some(StoreOperation::Create));
    assert_eq!(CLOSES.load(Relaxed), candidate);
    let covered = if let Some(operation) = failure {
        let Err(Failure::Error(Cause::Stage(FileError {
            path,
            source: StageError::Store(error),
        }))) = result
        else {
            unreachable!()
        };
        assert!(path == [name]);
        assert!(error.operation == operation && error.source.raw_os_error() == Some(errno));
        assert!(inputs.0.len() == 1);
        assert_eq!(STEP.load(Relaxed), failed_step);
        errno
            == if operation == StoreOperation::Write {
                libc::EIO
            } else {
                libc::EINTR
            }
    } else {
        let Ok(Some(path)) = result else {
            unreachable!()
        };
        assert!(path.len() == 15 && &path[..8] == b"/proc/se" && &path[8..] == b"lf/fd/5");
        assert!(inputs.0.len() == 2 && STEP.load(Relaxed) == DUPLICATE);
        assert_eq!(inputs.0[1].as_raw_fd(), NEW);
        name == 255
    };
    drop(inputs);
    assert_eq!(
        CLOSES.load(Relaxed),
        candidate + 1 + u8::from(failure.is_none())
    );
    covered
}

macro_rules! check_stage {
    ($name:ident, $failure:expr, $witness:literal) => {
        #[kani::proof]
        #[kani::unwind(5)]
        #[kani::stub(create_memfd, create)]
        #[kani::stub(<File as FileExt>::write_at, write)]
        #[kani::stub(rustix::io::fcntl_dupfd_cloexec, duplicate)]
        #[kani::stub(<OwnedFd as Drop>::drop, close)]
        fn $name() {
            let covered = staged($failure);
            kani::cover!(covered, $witness);
        }
    };
}

check_stage!(
    native_response_create_failure_preserves_earlier_owners,
    Some(StoreOperation::Create),
    "interrupted creation leaves the earlier owner alone without retrying"
);
check_stage!(
    native_response_registration_keeps_its_relocated_slot,
    None,
    "response image moves above stdio with the prior owner retained"
);
check_stage!(
    native_response_write_failure_closes_its_candidate,
    Some(StoreOperation::Write),
    "partial response write rolls back its unpublished slot"
);
check_stage!(
    native_response_duplicate_failure_closes_its_candidate,
    Some(StoreOperation::Duplicate),
    "an interrupted duplication retires the filled low slot without a retry"
);
