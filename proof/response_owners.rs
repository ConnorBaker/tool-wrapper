//! The public response rewrite commits callback owners along with its returned argv.

use super::InputFiles;
use crate::response::{Gnu, Limits, rewrite_until};
use std::fs::File;
use std::io;
use std::ops::ControlFlow;
use std::os::fd::{FromRawFd, IntoRawFd};
use std::sync::Arc;

fn witness(fd: i32) -> Arc<File> {
    // SAFETY: the model supplies distinct, already-open Linux slots. This external
    // reference stays alive across the call, then returns its slot to the environment.
    Arc::new(unsafe { File::from_raw_fd(fd) })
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
    let slot = 3 + i32::from(kani::any::<u8>());
    let first = witness(slot);
    let second = witness(slot + 1);
    let mut calls = 0;
    let result = rewrite_until(
        &[vec![b'a'], vec![b'b']],
        Gnu,
        Limits { depth: 0, bytes: 0 },
        |word, files: &mut InputFiles| {
            assert!(files.0.is_empty());
            calls += 1;
            if calls == 1 {
                assert_eq!(word, b"a");
                files.0.push(Arc::clone(&first));
                Ok(ControlFlow::Continue(keep_first.then(|| vec![b'x'])))
            } else {
                assert_eq!(calls, 2);
                assert_eq!(word, b"b");
                assert_eq!(Arc::strong_count(&first), 1 + usize::from(keep_first));
                if decision == PAIR {
                    files.0.push(Arc::clone(&first));
                }
                files.0.push(Arc::clone(&second));
                match decision {
                    UNCHANGED => Ok(ControlFlow::Continue(None)),
                    REPLACED | PAIR => Ok(ControlFlow::Continue(Some(vec![b'y']))),
                    BREAK => Ok(ControlFlow::Break(())),
                    ERROR => Err(io::Error::from_raw_os_error(5)),
                    INVALID => Ok(ControlFlow::Continue(Some(vec![0]))),
                    _ => unreachable!(),
                }
            }
        },
    );
    assert_eq!(calls, 2);
    let accepted_first = keep_first || decision == PAIR;
    let accepted_second = matches!(decision, REPLACED | PAIR);
    let handed_over = match result {
        Ok(Some(prepared)) => {
            assert!(
                matches!(decision, UNCHANGED | REPLACED | PAIR) && (keep_first || accepted_second)
            );
            assert_eq!(prepared.args.len(), 2);
            assert_eq!(prepared.args[0], [if keep_first { b'x' } else { b'a' }]);
            assert_eq!(
                prepared.args[1],
                [if accepted_second { b'y' } else { b'b' }]
            );
            assert_eq!(Arc::strong_count(&first), 1 + usize::from(accepted_first));
            assert_eq!(Arc::strong_count(&second), 1 + usize::from(accepted_second));
            assert_eq!(
                prepared.inputs.0.len(),
                usize::from(accepted_first) + usize::from(accepted_second)
            );
            if accepted_first {
                assert!(Arc::ptr_eq(&prepared.inputs.0[0], &first));
            }
            if accepted_second {
                assert!(Arc::ptr_eq(prepared.inputs.0.last().unwrap(), &second));
            }
            let count = prepared.inputs.0.len();
            drop(prepared);
            count
        }
        Ok(None) => {
            assert!(decision == BREAK || (!keep_first && decision == UNCHANGED));
            0
        }
        Err(error) => {
            // The error has been transferred to the caller. Leave destruction of
            // the stdlib's diagnostic payload outside the owner-lifetime check.
            let e = std::mem::ManuallyDrop::new(error);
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
    assert_eq!(Arc::strong_count(&first), 1);
    assert_eq!(Arc::strong_count(&second), 1);
    assert_eq!(Arc::into_inner(first).unwrap().into_raw_fd(), slot);
    assert_eq!(Arc::into_inner(second).unwrap().into_raw_fd(), slot + 1);
    handed_over
}
// Separate outcomes keep CBMC from merging unrelated allocations. The
// traversal stub fails the proof if either ordinary argument needs a path.
macro_rules! check_owners {
    ($($name:ident: $keep:literal, $decision:ident, $count:literal, $witness:literal;)*) => {$(
        #[kani::stub(crate::response::paths::walk, crate::response::paths::no_includes)]
        #[kani::proof]
        #[kani::unwind(3)]
        fn $name() {
            let count = case::<$keep, $decision>();
            kani::cover!(count == $count, $witness);
        }
    )*};
}

check_owners! {
    public_rewrite_owners_unchanged: false, UNCHANGED, 0, "unchanged rewrite releases tentative owners";
    public_rewrite_owners_both: false, PAIR, 2, "both callback owners reach PreparedArgs";
    public_rewrite_owners_break: true, BREAK, 0, "break releases a previously accepted owner";
    public_rewrite_owners_callback_error: true, ERROR, 0, "callback error releases a previously accepted owner";
    public_rewrite_owners_validation_error: true, INVALID, 0, "validation error releases accepted owners";
    public_rewrite_owners_first: true, UNCHANGED, 1, "only the first owner reaches PreparedArgs";
    public_rewrite_owners_second: false, REPLACED, 1, "only the second owner reaches PreparedArgs";
}
