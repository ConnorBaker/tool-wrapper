//! Check affine callback ownership at the public response walk.

use super::InputFiles;
use crate::response::{Edit, Gnu, Limits, walk};
use rustix::fs::{MemfdFlags, memfd_create as create_memfd};
use rustix::io::Errno;
use std::ffi::CStr;
use std::fs::File;
use std::io;
use std::mem;
use std::ops::ControlFlow::{Break, Continue};
use std::ops::Drop;
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
use std::os::unix::fs::FileExt;
use std::sync::atomic::{AtomicU8, Ordering::Relaxed};

const FIRST_SLOT: i32 = 4;
static CREATED: AtomicU8 = AtomicU8::new(0);
static WRITTEN: AtomicU8 = AtomicU8::new(0);
static CLOSED: AtomicU8 = AtomicU8::new(0);

fn create<P: rustix::path::Arg>(label: P, flags: MemfdFlags) -> Result<OwnedFd, Errno> {
    assert!(label.as_cow_c_str().unwrap().to_bytes() == b"r");
    assert!(flags == MemfdFlags::CLOEXEC);
    let created = CREATED.fetch_add(1, Relaxed);
    assert!(created < 2 && WRITTEN.load(Relaxed) == created);
    // SAFETY: the two modeled successful allocations transfer distinct live slots.
    Ok(unsafe { OwnedFd::from_raw_fd(FIRST_SLOT + i32::from(created)) })
}

fn write(file: &File, bytes: &[u8], offset: u64) -> io::Result<usize> {
    let written = WRITTEN.fetch_add(1, Relaxed);
    assert!(written < 2 && CREATED.load(Relaxed) == written + 1);
    assert_eq!(file.as_raw_fd(), FIRST_SLOT + i32::from(written));
    assert!(offset == 0 && bytes == [b'a' + written]);
    Ok(1)
}

fn close(file: &mut OwnedFd) {
    let slot = file.as_raw_fd();
    assert!(slot == FIRST_SLOT || slot == FIRST_SLOT + 1);
    let effect = if slot == FIRST_SLOT { 1 } else { 2 };
    // Each effect has its own two-bit digit so the log distinguishes order
    // as well as a missing or repeated retirement.
    let prior = CLOSED.load(Relaxed);
    assert!(prior == 0 || prior == 3 - effect);
    CLOSED.store((prior << 2) | effect, Relaxed);
}

const UNCHANGED: u8 = 0;
const REPLACED: u8 = 1;
const BREAK: u8 = 2;
const ERROR: u8 = 3;
const INVALID: u8 = 4;
const PAIR: u8 = 5;

fn case<const KEEP_FIRST: bool, const DECISION: u8>() -> usize {
    let keep_first = KEEP_FIRST;
    let decision = DECISION;
    let label = CStr::from_bytes_with_nul(b"r\0").unwrap();
    let mut saved = InputFiles::default();
    let mut calls = 0;
    let result = walk(
        &[vec![b'a'], vec![b'b']],
        Gnu,
        Limits { depth: 0, bytes: 0 },
        |word| {
            let mut files = InputFiles::default();
            calls += 1;
            if calls == 1 {
                assert_eq!(word, b"a");
                files.stage(label, word).unwrap();
                if decision == PAIR {
                    saved = mem::take(&mut files);
                }
                Ok(if keep_first {
                    Edit::Replace(vec![b'x'], files)
                } else {
                    Edit::Keep
                })
            } else {
                assert_eq!(calls, 2);
                assert_eq!(word, b"b");
                assert_eq!(
                    CLOSED.load(Relaxed),
                    u8::from(!keep_first && decision != PAIR)
                );
                if decision == PAIR {
                    mem::swap(&mut files, &mut saved);
                }
                files.stage(label, word).unwrap();
                match decision {
                    UNCHANGED => Ok(Edit::Keep),
                    REPLACED | PAIR => Ok(Edit::Replace(vec![b'y'], files)),
                    BREAK => Ok(Edit::Stop),
                    ERROR => Err(io::Error::from_raw_os_error(5)),
                    INVALID => Ok(Edit::Replace(vec![0], files)),
                    _ => unreachable!(),
                }
            }
        },
    );
    assert_eq!(calls, 2);
    assert!(saved.0.is_empty());
    assert_eq!(WRITTEN.load(Relaxed), 2);
    let accepted_first = keep_first || decision == PAIR;
    let accepted_second = matches!(decision, REPLACED | PAIR);
    let handed_over = match result {
        Ok(Continue(Some(prepared))) => {
            assert!(
                matches!(decision, UNCHANGED | REPLACED | PAIR) && (keep_first || accepted_second)
            );
            assert_eq!(prepared.args.len(), 2);
            assert_eq!(prepared.args[0], [if keep_first { b'x' } else { b'a' }]);
            assert_eq!(
                prepared.args[1],
                [if accepted_second { b'y' } else { b'b' }]
            );
            assert_eq!(
                prepared.inputs.0.len(),
                usize::from(accepted_first) + usize::from(accepted_second)
            );
            assert_eq!(
                CLOSED.load(Relaxed),
                u8::from(!accepted_first) | (u8::from(!accepted_second) << 1)
            );
            if accepted_first {
                assert_eq!(prepared.inputs.0[0].as_raw_fd(), FIRST_SLOT);
            }
            if accepted_second {
                assert_eq!(
                    prepared.inputs.0.last().unwrap().as_raw_fd(),
                    FIRST_SLOT + 1
                );
            }
            let count = prepared.inputs.0.len();
            drop(prepared);
            count
        }
        Ok(Break(())) => {
            assert!(decision == BREAK);
            0
        }
        Ok(Continue(None)) => {
            assert!(!keep_first && decision == UNCHANGED);
            0
        }
        Err(error) => {
            // The error has been transferred to the caller. Leave destruction of
            // the stdlib's diagnostic payload outside the owner-lifetime check.
            let e = mem::ManuallyDrop::new(error);
            assert!(matches!(decision, ERROR | INVALID));
            if decision == ERROR {
                assert!(
                    matches!(&*e, crate::response::Error::Callback(err) if err.raw_os_error() == Some(5))
                );
            } else {
                assert!(matches!(
                    &*e,
                    crate::response::Error::Grammar((None, crate::response::GrammarError::Nul))
                ));
            }
            0
        }
    };
    let second_retires_first = keep_first && matches!(decision, UNCHANGED | BREAK | ERROR);
    assert_eq!(
        CLOSED.load(Relaxed),
        if second_retires_first { 9 } else { 6 }
    );
    handed_over
}

// The traversal stub fails the proof if either ordinary argument needs a path.
macro_rules! check_owners {
    ($($name:ident: $keep:literal, $decision:ident, $count:literal; $witness:literal;)*) => {$(
        #[kani::stub(crate::response::Walker::fields, crate::response::Walker::no_includes)]
        #[kani::stub(create_memfd, create)]
        #[kani::stub(<File as FileExt>::write_at, write)]
        #[kani::stub(<OwnedFd as Drop>::drop, close)]
        #[kani::proof]
        #[kani::unwind(6)]
        fn $name() {
            let count = case::<$keep, $decision>();
            kani::cover!(count == $count, $witness);
        }
    )*};
}

check_owners! {
    public_rewrite_owners_unchanged: false, UNCHANGED, 0; "unchanged rewrite releases tentative owners";
    public_rewrite_owners_both: false, PAIR, 2; "an imported batch and the new owner reach PreparedArgs";
    public_rewrite_owners_break: true, BREAK, 0; "break releases a previously accepted owner";
    public_rewrite_owners_callback_error: true, ERROR, 0; "callback error releases a previously accepted owner";
    public_rewrite_owners_validation_error: true, INVALID, 0; "validation error releases accepted owners";
    public_rewrite_owners_first: true, UNCHANGED, 1; "only the first owner reaches PreparedArgs";
    public_rewrite_owners_second: false, REPLACED, 1; "only the second owner reaches PreparedArgs";
}
