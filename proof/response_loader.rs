//! Relate a public visit to the data returned by its completed regular read.

use super::{
    Arguments, CStr, ControlFlow, Group, IncludeField, InputFiles, Kind, Limits, OsStrExt, Path,
    Syntax, io, visit_until,
};
use crate::read_budget::RegularFiles;
use std::sync::atomic::{AtomicU8, Ordering::Relaxed};

const PARENT: &[u8] = b"/\xff/p";
const CHILD: &[u8] = b"/\xff/r";
const OPERAND: &[u8] = b"/\xff/p,x";
static OBSERVED: AtomicU8 = AtomicU8::new(0);
static STEP: AtomicU8 = AtomicU8::new(0);

// Supply the successful read-and-debit observation of each reached file.
fn regular<I: RegularFiles>(
    _files: &mut I,
    path: &[u8],
    remaining: &mut usize,
) -> Result<Vec<u8>, crate::read_budget::ReadError<I::Error>> {
    let byte = match STEP.fetch_add(1, Relaxed) {
        2 => {
            assert!(path == PARENT && *remaining == 2);
            b'r'
        }
        7 => {
            assert!(path == CHILD && *remaining == 1);
            OBSERVED.load(Relaxed)
        }
        _ => unreachable!("only two includes precede the break"),
    };
    *remaining -= 1;
    Ok(vec![byte])
}

struct Grammar;

impl Syntax for Grammar {
    type Word<'a> = &'a [u8];
    const STAGED_NAME: &'static CStr = c"visitor";
    const FILE_RELATIVE: bool = true;

    fn next<'a>(&self, words: &'a [Vec<u8>]) -> io::Result<Group<'a, Self::Word<'a>>> {
        assert!(STEP.fetch_add(1, Relaxed) == 0 && words.len() == 1);
        Ok(Group {
            words: 1,
            prefix: b"",
            kind: Kind::Files {
                paths: &words[0],
                separator: Some(b','),
            },
        })
    }

    fn next_in<'a>(
        &self,
        words: &'a [Vec<u8>],
        source: Option<&Path>,
    ) -> io::Result<Group<'a, Self::Word<'a>>> {
        let Some(source) = source else {
            return self.next(words);
        };
        assert!(words.len() == 1);
        let kind = match STEP.fetch_add(1, Relaxed) {
            5 => {
                assert!(source.as_os_str().as_bytes() == PARENT);
                Kind::Files {
                    paths: &words[0],
                    separator: None,
                }
            }
            10 => {
                assert!(source.as_os_str().as_bytes() == CHILD);
                Kind::Word(words[0].as_slice())
            }
            _ => unreachable!("a callback is reached from the child frame"),
        };
        Ok(Group {
            words: 1,
            prefix: b"",
            kind,
        })
    }

    fn next_file(
        &self,
        input: &[u8],
        separator: Option<u8>,
        cursor: usize,
    ) -> io::Result<Option<IncludeField>> {
        assert!(cursor == 0);
        let end = match STEP.fetch_add(1, Relaxed) {
            1 => {
                assert!(input == OPERAND && separator == Some(b','));
                PARENT.len()
            }
            6 => {
                assert!(input == b"r" && separator.is_none());
                1
            }
            _ => unreachable!("break prevents any later field request"),
        };
        Ok(Some(IncludeField {
            span: 0..end,
            next: end,
            decoded: None,
        }))
    }

    fn decode(&self, bytes: &[u8]) -> io::Result<Arguments> {
        let observed = match STEP.fetch_add(1, Relaxed) {
            3 => b'r',
            8 => OBSERVED.load(Relaxed),
            _ => unreachable!("decode follows a completed read"),
        };
        assert!(bytes == [observed]);
        Ok(vec![vec![bytes[0]]])
    }

    fn prepare_file(&self, source: &Path, words: &mut [Vec<u8>]) -> io::Result<()> {
        let source = source.as_os_str().as_bytes();
        assert!(words.len() == 1);
        match STEP.fetch_add(1, Relaxed) {
            4 => {
                assert!(source == PARENT && words[0] == b"r");
            }
            9 => {
                assert!(source == CHILD && words[0] == [OBSERVED.load(Relaxed)]);
                words[0][0] = !words[0][0];
            }
            _ => unreachable!("prepare follows decode"),
        }
        Ok(())
    }

    fn encode(&self, _: &[Vec<u8>]) -> Vec<u8> {
        unreachable!()
    }
}

fn staging_during_visit<A, E>(
    _: &mut InputFiles,
    _: &CStr,
    _: &[Vec<u8>],
    _: A,
    _: E,
) -> Result<Vec<u8>, crate::staged::StageError<io::Error>> {
    unreachable!("inspection cannot stage a response file")
}

#[kani::proof]
#[kani::solver(cadical)]
#[kani::unwind(4)]
#[kani::stub(crate::read_budget::regular, regular)]
#[kani::stub(crate::staged::Owners::stage_encoded, staging_during_visit)]
fn public_visit_uses_observed_include_and_stops_before_next_field() {
    let observed = kani::any();
    OBSERVED.store(observed, Relaxed);
    let result = visit_until(
        &[OPERAND.to_vec()],
        Grammar,
        Limits { depth: 2, bytes: 2 },
        |word| {
            assert!(STEP.fetch_add(1, Relaxed) == 11);
            assert!(word == [!observed]);
            ControlFlow::Break(())
        },
    );
    assert!(matches!(result, Ok(ControlFlow::Break(()))));
    assert!(STEP.load(Relaxed) == 12);
    kani::cover!(
        observed == 0,
        "observed byte is prepared before the only reached callback"
    );
}
