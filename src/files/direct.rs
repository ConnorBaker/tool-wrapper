//! Verify direct edits and cleanup against the path and open-file observations.

use crate::file_identity::{Entry, Version, same_identity};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Why an existing entry is unsuitable for direct editing.
#[derive(Debug)]
pub enum RejectedEntry {
    /// The entry is not a regular file.
    Nonregular,
    /// The link count differs from one.
    MultipleLinks,
}

/// What cleanup observed at the output path after an editor error.
#[derive(Debug)]
pub enum DirectCleanup<E = std::io::Error> {
    /// No entry was present at the follow-up lookup.
    Absent,
    /// An unsuitable or different entry was observed and left alone.
    Skipped,
    /// Inspection failed before an unlink could be attempted.
    LookupFailed(E),
    /// Unlink of the checked pathname returned success.
    Unlinked,
    /// Unlink reported this error. Its effect on the name is uncertain.
    UnlinkFailed(E),
}

/// Why the direct edit failed, including any subsequent cleanup observation.
#[derive(Debug)]
pub enum DirectEditCause<E = std::io::Error> {
    /// Inspecting or preparing the output failed before the editor ran.
    BeforeEdit(E),
    /// An output lookup observed an unsuitable entry.
    Rejected(RejectedEntry),
    /// The producer's output was absent or matched the preflight version.
    MissingOrUnchanged,
    /// The opened entry did not match the accepted version.
    ChangedBeforeOpen,
    /// The editor failed and may have modified the opened inode.
    EditFailed {
        /// The original editor error.
        error: E,
        /// The subsequent observations about the pathname.
        cleanup: DirectCleanup<E>,
    },
    /// The editor succeeded and closing the descriptor returned this error.
    /// The output pathname was left in place.
    CloseFailed(E),
}

/// How the producing command and its direct edit completed.
#[derive(Debug)]
pub enum DirectEditOutcome<R> {
    /// The editor completed and its descriptor was released.
    Edited,
    /// The command or signal restoration prevented the edit. Retains both observations.
    ProducerReturned(R),
}

pub(super) enum Close<E> {
    Released,
    Interrupted,
    Failed(E),
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(checked), open))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == checked(entry),
        entry is None ==> r == Ok(None),
        entry matches Some(e) ==> if !e.regular { r == Err(RejectedEntry::Nonregular) }
            else if e.links != 1 { r == Err(RejectedEntry::MultipleLinks) } else { r == Ok(Some(e.version)) },
))]
pub(super) fn check(entry: Option<Entry>) -> Result<Option<Version>, RejectedEntry> {
    match entry {
        Some(e) if !e.regular => Err(RejectedEntry::Nonregular),
        Some(e) if e.links != 1 => Err(RejectedEntry::MultipleLinks),
        Some(e) => Ok(Some(e.version)),
        None => Ok(None),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(initial), open))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == initial(seen), match seen {
        Err(e) => r == Err(DirectEditCause::BeforeEdit(e)),
        Ok(entry) => match checked(entry) { Ok(v) => r == Ok(v), Err(f) => r == Err(DirectEditCause::Rejected(f)) },
    },
))]
pub(super) fn observe<E>(
    seen: Result<Option<Entry>, E>,
) -> Result<Option<Version>, DirectEditCause<E>> {
    match seen {
        Err(error) => Err(DirectEditCause::BeforeEdit(error)),
        Ok(entry) => match check(entry) {
            Ok(version) => Ok(version),
            Err(fault) => Err(DirectEditCause::Rejected(fault)),
        },
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == same_version(a,b), r == (a == b),))]
pub(super) fn same_version(a: Version, b: Version) -> bool {
    (a.identity, a.size, a.modified, a.changed) == (b.identity, b.size, b.modified, b.changed)
}

macro_rules! direct_cleanup {
    ($mode:ident $source:ident; $path:ident, $file:ident, $opened:ident, $error:ident) => {
        effect_flow! {
            $mode $source;
            take seen = lookup(@$path);
            let cleanup = match seen {
                Err(error) => Some(DirectCleanup::LookupFailed(error)),
                Ok(None) => Some(DirectCleanup::Absent),
                Ok(Some(current)) if current.regular && current.links == 1 &&
                    same_identity(current.version.identity, $opened.version.identity) => None,
                _ => Some(DirectCleanup::Skipped),
            };
            choose (cleanup) {
                Some(cleanup) => {
                    take () = abandon(=$file);
                    done Err(DirectEditCause::EditFailed { error: $error, cleanup })
                },
                None => {
                    take reply = unlink(@$path, &$file);
                    let cleanup = match reply {
                        Ok(()) => DirectCleanup::Unlinked,
                        Err(error) => DirectCleanup::UnlinkFailed(error),
                    };
                    take () = abandon(=$file);
                    done Err(DirectEditCause::EditFailed { error: $error, cleanup })
                }
            }
        }
    };
}

macro_rules! direct_edit {
    ($mode:ident $source:ident; $path:ident, $before:ident, $editor:ident) => {
        effect_flow! {
            $mode $source;
            request after = lookup(@$path) => |seen| observe(seen);
            check after = match after {
                Some(after) if !matches!($before, Some(before) if same_version(before, after)) => Ok(after),
                _ => Err(DirectEditCause::MissingOrUnchanged),
            };
            take opening = open(@$path);
            choose (opening) {
                Err(error) => { done Err(DirectEditCause::BeforeEdit(error)) },
                Ok((file, opened)) if opened.regular && opened.links == 1 && same_version(after, opened.version) =>
                    { continue direct_update($path, file, opened, $editor) },
                Ok((file, _)) => {
                    take () = abandon(=file);
                    done Err(DirectEditCause::ChangedBeforeOpen)
                }
            }
        }
    };
}

macro_rules! direct_update {
    ($mode:ident $source:ident; $path:ident, $file:ident, $opened:ident, $editor:ident) => {
        effect_flow! {
            $mode $source;
            let size = $opened.version.size;
            take reply = update(&$file, =size, =$editor);
            choose (reply) {
                Err(error) => {
                    take () = abandon(=$file);
                    done Err(DirectEditCause::BeforeEdit(error))
                },
                Ok(Err(error)) => {
                    continue direct_cleanup($path, $file, $opened, error)
                },
                Ok(Ok(())) => {
                    take closed = close(=$file);
                    choose (closed) {
                        Close::Released | Close::Interrupted => { done Ok(()) },
                        Close::Failed(error) => { done Err(DirectEditCause::CloseFailed(error)) },
                    }
                }
            }
        }
    };
}

verus! {
    pub(super) open spec fn finished<P,H,C,E>(log: Seq<Event<P,H,C,E>>, path:P, before: Option<Version>, editor:C,
        result: Result<(),DirectEditCause<E>>) -> bool {
        let trace = crate::trace::start(log,result);
        direct_edit!(trace trace; path, before, editor)
    }

    /// An editor failure retains both the primary error and the cleanup observation.
    /// A size change does not defeat cleanup of the same singly linked regular file.
    pub(super) proof fn failure_attribution<P,H,C,E>(
        log:Seq<Event<P,H,C,E>>, path:P, before:Option<Version>, editor:C, result:Result<(),DirectEditCause<E>>,
    )
        requires finished(log,path,before,editor,result),
        ensures forall|i:int| 0 <= i < log.len() ==> match #[trigger] log[i] {
            Event::Lookup(_,Err(e)) if i == 0 =>
                log.len() == 1 && result == Err(DirectEditCause::BeforeEdit(e)),
            Event::Open(_,Err(e)) => i + 1 == log.len() && result == Err(DirectEditCause::BeforeEdit(e)),
            Event::Edit(file,_,_,Err(e)) => i + 2 == log.len() && log.last() == Event::Abandon(file,())
                && result == Err(DirectEditCause::BeforeEdit(e)),
            Event::Close(_,Close::Failed(e)) =>
                i + 1 == log.len() && result == Err(DirectEditCause::CloseFailed(e)),
            Event::Edit(file,_,_,Ok(Err(primary))) => {
                &&& 0 < i && i + 3 <= log.len() <= i + 4 && log.last() == Event::Abandon(file,())
                &&& log[i - 1] matches Event::Open(name,Ok((held,opened))) && name == path && held == file &&
                    (log.len() == i + 4) == (log[i + 1] matches Event::Lookup(_,Ok(Some(current))) && current.regular &&
                        current.links == 1 && current.version.identity == opened.version.identity)
                &&& log[i + 1] matches Event::Lookup(name,_) && name == path
                &&& result matches Err(DirectEditCause::EditFailed { error, cleanup }) && error == primary && match cleanup {
                    DirectCleanup::LookupFailed(e) => log[i + 1] == Event::Lookup(path,Err(e)),
                    DirectCleanup::Absent => log[i + 1] == Event::Lookup(path,Ok(None)),
                    DirectCleanup::Skipped => log.len() == i + 3 && (log[i + 1] matches Event::Lookup(_,Ok(Some(_)))),
                    DirectCleanup::Unlinked => log.len() == i + 4 &&
                        (log[i + 2] matches Event::Unlink(name,held,Ok(_)) && name == path && held == file),
                    DirectCleanup::UnlinkFailed(e) => log.len() == i + 4 && log[i + 2] == Event::Unlink(path,file,Err(e)),
                }
            },
            _ => true,
        },
    {}
}

observed_trait! {
    trait Output<P,H,C,E> observes Event scope active {
        fn lookup(path: borrowed P) -> Result<Option<Entry>,E> => Lookup;
        fn open(path: borrowed P) -> Result<(H,Entry),E> => Open;
        fn update(file: borrowed H, size: owned u64, editor: owned C) -> Result<Result<(),E>,E> => Edit;
        fn close(file: owned H) -> Close<E> => Close;
        fn abandon(file: owned H) -> () => Abandon;
        fn unlink(path: borrowed P, open_file: borrowed H) -> Result<(),E> => Unlink;
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).active(),
    ensures final(io).active(), final(io).scope() == old(io).scope(), {
        let start = old(io).events().len();
        &&& final(io).events().len() >= start && final(io).events().take(start as int) == old(io).events()
        &&& finished(final(io).events().skip(start as int), *path, before, editor, r)
    },
))]
pub(super) fn edit<P, H, C, E, I: Output<P, H, C, E>>(
    io: &mut I,
    path: &P,
    before: Option<Version>,
    editor: C,
) -> Result<(), DirectEditCause<E>> {
    direct_edit!(run io; path, before, editor)
}

#[cfg(not(verus_keep_ghost))]
use crate::process::{completion, producer};
#[cfg(verus_keep_ghost)]
use crate::{
    child::{Outcome, WaitStatus},
    completion, producer,
};

verus! {
    pub(super) open spec fn produced<P,H,C,E,W,Cmd,S>(log: Seq<Event<P,H,C,E>>, path:P, command:Cmd,
        scratch:S, editor:C, run:Option<(Cmd,S,producer::RunResult<W>)>,
        result:Result<DirectEditOutcome<producer::RunResult<W>>,DirectEditCause<E>>) -> bool {
        &&& log.len() > 0
        &&& log[0] matches Event::Lookup(p,seen) && p == path && match initial(seen) {
            Err(e) => run is None && log.len() == 1 && result == Err(e),
            Ok(before) => run matches Some((cmd,lease,report)) && cmd == command && lease == scratch &&
                if report.result() == Ok(Outcome::Exited(WaitStatus(0))) {
                    match result {
                        Ok(DirectEditOutcome::Edited) => finished(log.skip(1),path,before,editor,Ok(())),
                        Err(e) => finished(log.skip(1),path,before,editor,Err(e)),
                        _ => false,
                    }
                } else { log.len() == 1 && result == Ok(DirectEditOutcome::ProducerReturned(report)) },
        }
    }
}

/// Snapshot the output path before running the command. A successful producer
/// returns the editor for use with that snapshot.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(fs).events().len() == 0, old(fs).active(), old(io).run() is None,
        old(resources).state() is Pending,
    ensures final(fs).active(), final(fs).scope() == old(fs).scope(),
        produced(final(fs).events(), *path, launch.0, launch.1, editor, final(io).run(), r),
        match final(io).run() {
            None => *final(resources) == *old(resources),
            Some((_,_,report)) => if report.result() == Ok(Outcome::Exited(WaitStatus(0))) {
                final(resources).state() is ScratchReleased
            } else if report.result() is Err { final(resources).state() is ReleasedOnError }
            else { final(resources).state() is Discarded },
        },
))]
pub(super) fn produce<P, H, C, F, R, G>(
    fs: &mut F,
    io: &mut R,
    resources: &mut G,
    launch: (R::Command, R::Scratch),
    path: &P,
    editor: C,
) -> Result<DirectEditOutcome<producer::RunResult<R::Error>>, DirectEditCause<R::Error>>
where
    R: producer::Runner,
    F: Output<P, H, C, R::Error>,
    G: completion::Resources<C, Error = R::Error, Scratch = R::Scratch>,
{
    let seen = fs.lookup(path);
    proof! { assert(fs.events() =~= seq![Event::Lookup(*path, seen)]); }
    let before = observe(seen)?;
    let admitted = producer::gate(io, resources, launch.0, launch.1, editor, false);
    let result = edit_admitted(fs, path, before, admitted);
    proof! {
        assert(fs.events().take(1)[0] == fs.events()[0]);
    }
    result
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(fs).active(),
    ensures final(fs).active(), final(fs).scope() == old(fs).scope(),
        final(fs).events().len() >= old(fs).events().len(),
        final(fs).events().take(old(fs).events().len() as int) == old(fs).events(),
        match admitted {
            Ok(editor) => {
                let events = final(fs).events().skip(old(fs).events().len() as int);
                match r {
                    Ok(DirectEditOutcome::Edited) => finished(events, *path, before, editor, Ok(())),
                    Err(error) => finished(events, *path, before, editor, Err(error)),
                    _ => false,
                }
            },
            Err((report, _)) => *final(fs) == *old(fs)
                && r == Ok(DirectEditOutcome::ProducerReturned(report)),
        },
))]
pub(super) fn edit_admitted<P, H, C, F, E, W, D>(
    fs: &mut F,
    path: &P,
    before: Option<Version>,
    admitted: producer::GateResult<C, W, D>,
) -> Result<DirectEditOutcome<producer::RunResult<W>>, DirectEditCause<E>>
where
    F: Output<P, H, C, E>,
{
    match admitted {
        Ok(editor) => {
            let result = edit(fs, path, before, editor);
            match result {
                Ok(()) => Ok(DirectEditOutcome::Edited),
                Err(e) => Err(e),
            }
        }
        Err((report, _)) => Ok(DirectEditOutcome::ProducerReturned(report)),
    }
}

#[cfg(test)]
mod generated_file_tests {
    use crate::files::{DirectCleanup, DirectEditCause, DirectEditError, GeneratedFile};
    use std::{error::Error, fs, io, ptr};

    #[test]
    fn generated_rewrite_accepts_arbitrary_bytes() -> Result<(), Box<dyn Error>> {
        let directory = tempfile::tempdir()?;
        let path = directory.path().join("out");
        let tracked = GeneratedFile::new(path.clone())?;
        fs::write(&path, [0xff, 0, 0xc0])?;
        tracked.rewrite_text(|bytes| {
            assert_eq!(bytes, [0xff, 0, 0xc0]);
            Ok(Some(vec![0x80, 0]))
        })?;
        assert_eq!(fs::read(path)?, [0x80, 0]);
        Ok(())
    }

    #[test]
    fn edit_source_borrows_the_primary_error_when_cleanup_fails() {
        let error = DirectEditError {
            path: "out".into(),
            cause: DirectEditCause::EditFailed {
                error: io::Error::other("primary"),
                cleanup: DirectCleanup::UnlinkFailed(io::Error::other("secondary")),
            },
        };
        let DirectEditCause::EditFailed { error: primary, .. } = &error.cause else {
            unreachable!()
        };
        assert!(ptr::eq(
            error.source().unwrap().downcast_ref::<io::Error>().unwrap(),
            primary,
        ));
        assert_eq!(
            error.to_string(),
            "\"out\": output edit failed (primary), cleanup unlink failed: secondary"
        );
    }
}
