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

verus! {
    pub(super) open spec fn unused_at<P,H,C,E>(log:Seq<Event<P,H,C,E>>, cut:int, editor:C) -> bool {
        log.len() == cut + 1 && log[cut] == Event::Discard(editor,())
    }

    // On rejection the unused editor is discarded after any acquired file.
    pub(super) open spec fn file_retirement<P,H,C,E>(log:Seq<Event<P,H,C,E>>) -> int {
        log.len() - if log.last() is Discard { 2int } else { 1int }
    }

    // The final owner retirement is always explicit. Error cleanup may first
    // inspect the name and unlink that name while still borrowing the owner.
    pub(super) open spec fn finished<P,H,C,E>(log: Seq<Event<P,H,C,E>>, path:P, before: Option<Version>, editor:C,
        result: Result<(),DirectEditCause<E>>) -> bool {
        &&& log.len() > 0
        &&& log[0] matches Event::Lookup(name,seen) && name == path && match initial(seen) {
            Err(cause) => unused_at(log,1,editor) && result == Err(cause),
            Ok(None) => unused_at(log,1,editor) && result == Err(DirectEditCause::MissingOrUnchanged),
            Ok(Some(after)) => if before == Some(after) {
                unused_at(log,1,editor) && result == Err(DirectEditCause::MissingOrUnchanged)
            } else {
                &&& log.len() > 1
                &&& log[1] matches Event::Open(name,opening) && name == path && match opening {
                    Err(error) => unused_at(log,2,editor) && result == Err(DirectEditCause::BeforeEdit(error)),
                    Ok((file,opened)) => if checked(Some(opened)) != Ok(Some(after)) {
                        unused_at(log,3,editor) && log[2] == Event::Abandon(file,())
                            && result == Err(DirectEditCause::ChangedBeforeOpen)
                    } else {
                        &&& log.len() >= 4
                        &&& log[2] matches Event::Edit(held,size,callback,reply)
                            && held == file && size == after.size && callback == editor
                            && match reply {
                                Err(error) => log.len() == 4 && log[3] == Event::Abandon(file,())
                                    && result == Err(DirectEditCause::BeforeEdit(error)),
                                Ok(Ok(())) => {
                                    &&& log.len() == 4
                                    &&& log[3] matches Event::Close(held,close) && held == file
                                        && result == match close {
                                            Ok(()) => Ok(()),
                                            Err(error) => Err(DirectEditCause::CloseFailed(error)),
                                        }
                                },
                                Ok(Err(error)) => result matches Err(DirectEditCause::EditFailed { error: primary, cleanup })
                                    && primary == error && cleaned(log,path,file,opened,cleanup),
                            }
                    },
                }
            },
        }
    }

    pub(super) open spec fn cleaned<P,H,C,E>(log:Seq<Event<P,H,C,E>>, path:P, file:H, opened:Entry, cleanup:DirectCleanup<E>) -> bool {
        &&& log.len() >= 5 && log.last() == Event::Abandon(file,())
        &&& log[3] matches Event::Lookup(name,seen) && name == path && match seen {
            Ok(Some(current)) if current.regular && current.links == 1
                && current.version.identity == opened.version.identity => {
                    &&& log.len() == 6
                    &&& log[4] matches Event::Unlink(name,held,unlinked) && name == path && held == file
                        && cleanup == match unlinked {
                            Ok(()) => DirectCleanup::Unlinked,
                            Err(error) => DirectCleanup::UnlinkFailed(error),
                        }
                },
            _ => log.len() == 5 && cleanup == match seen {
                Err(error) => DirectCleanup::LookupFailed(error),
                Ok(None) => DirectCleanup::Absent,
                Ok(Some(_)) => DirectCleanup::Skipped,
            },
        }
    }

    /// An editor failure retains both the primary error and the cleanup observation.
    /// A size change does not defeat cleanup of the same singly linked regular file.
    pub(super) proof fn failure_attribution<P,H,C,E>(
        log:Seq<Event<P,H,C,E>>, path:P, before:Option<Version>, editor:C, result:Result<(),DirectEditCause<E>>,
    )
        requires finished(log,path,before,editor,result),
        ensures forall|i:int| 0 <= i < log.len() ==> match #[trigger] log[i] {
            Event::Lookup(_,Err(e)) if i == 0 =>
                unused_at(log,1,editor) && result == Err(DirectEditCause::BeforeEdit(e)),
            Event::Open(_,Err(e)) => unused_at(log,i+1,editor) && result == Err(DirectEditCause::BeforeEdit(e)),
            Event::Open(_,Ok((file,opened))) => {
                &&& i == 1
                &&& log[0] matches Event::Lookup(_,Ok(Some(seen)))
                    && (result == Err(DirectEditCause::ChangedBeforeOpen)) ==
                        (!opened.regular || opened.links != 1 || opened.version != seen.version)
                &&& result == Err(DirectEditCause::ChangedBeforeOpen) ==>
                    unused_at(log,3,editor) && log[2] == Event::Abandon(file,())
            },
            Event::Edit(file,_,_,Err(e)) => i + 2 == log.len() && log.last() == Event::Abandon(file,())
                && result == Err(DirectEditCause::BeforeEdit(e)),
            Event::Close(_,Err(e)) =>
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
    trait Output<P,H,C,E> observes Event scope #[verifier::prophetic] active {
        fn lookup(path: borrowed P) -> Result<Option<Entry>,E> => Lookup;
        fn open(path: borrowed P) -> Result<(H,Entry),E> => Open;
        fn update(file: borrowed H, size: owned u64, editor: owned C) -> Result<Result<(),E>,E> => Edit;
        fn close(file: owned H) -> Result<(),E> => Close;
        fn abandon(file: owned H) -> () => Abandon;
        fn discard_unused(editor: owned C) -> () => Discard;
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
    let prepared: Result<(H, Entry), DirectEditCause<E>> = match observe(io.lookup(path)) {
        Ok(Some(after)) if !matches!(before, Some(before) if same_version(before, after)) => {
            match io.open(path) {
                Ok((file, opened))
                    if opened.regular
                        && opened.links == 1
                        && same_version(after, opened.version) =>
                {
                    Ok((file, opened))
                }
                Ok((file, _)) => {
                    io.abandon(file);
                    Err(DirectEditCause::ChangedBeforeOpen)
                }
                Err(error) => Err(DirectEditCause::BeforeEdit(error)),
            }
        }
        Ok(_) => Err(DirectEditCause::MissingOrUnchanged),
        Err(cause) => Err(cause),
    };
    let (file, opened) = match prepared {
        Ok(opened) => opened,
        Err(cause) => {
            io.discard_unused(editor);
            return Err(cause);
        }
    };
    match io.update(&file, opened.version.size, editor) {
        Err(error) => {
            io.abandon(file);
            Err(DirectEditCause::BeforeEdit(error))
        }
        Ok(Ok(())) => match io.close(file) {
            Ok(()) => Ok(()),
            Err(error) => Err(DirectEditCause::CloseFailed(error)),
        },
        Ok(Err(error)) => {
            let cleanup = match io.lookup(path) {
                Err(error) => DirectCleanup::LookupFailed(error),
                Ok(None) => DirectCleanup::Absent,
                Ok(Some(current))
                    if current.regular
                        && current.links == 1
                        && same_identity(current.version.identity, opened.version.identity) =>
                {
                    match io.unlink(path, &file) {
                        Ok(()) => DirectCleanup::Unlinked,
                        Err(error) => DirectCleanup::UnlinkFailed(error),
                    }
                }
                Ok(Some(_)) => DirectCleanup::Skipped,
            };
            io.abandon(file);
            Err(DirectEditCause::EditFailed { error, cleanup })
        }
    }
}

#[cfg(not(verus_keep_ghost))]
use crate::process::producer;
#[cfg(verus_keep_ghost)]
use crate::producer;

verus! {
    // After the producer returns, the only allowed effect on refusal is
    // retiring the original editor. Admission uses the original snapshot.
    pub(super) open spec fn after_producer<P,H,C,E,W>(events:Seq<Event<P,H,C,E>>, path:P,
        before:Option<Version>, editor:C, report:producer::Report<W>,
        result:Result<DirectEditOutcome<producer::Report<W>>,DirectEditCause<E>>) -> bool {
        if report.authorized() {
            match result {
                Ok(DirectEditOutcome::Edited) => finished(events,path,before,editor,Ok(())),
                Err(e) => finished(events,path,before,editor,Err(e)),
                _ => false,
            }
        } else {
            unused_at(events,0,editor) && result == Ok(DirectEditOutcome::ProducerReturned(report))
        }
    }

    pub(super) open spec fn produced<P,H,C,E,W>(log: Seq<Event<P,H,C,E>>, path:P,
        editor:C, run:Option<producer::Report<W>>,
        result:Result<DirectEditOutcome<producer::Report<W>>,DirectEditCause<E>>) -> bool {
        &&& log.len() > 0
        &&& log[0] matches Event::Lookup(p,seen) && p == path && match initial(seen) {
            Err(e) => run is None && log.len() == 1 && result == Err(e),
            Ok(before) => run matches Some(report)
                && after_producer(log.skip(1),path,before,editor,report,result),
        }
    }
}

/// Snapshot the output path before running the command. Keep the editor
/// until the returned report authorizes the edit or requires its release.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(fs).events().len() == 0, old(fs).active(), run.requires((command,None)),
    ensures final(fs).active(), final(fs).scope() == old(fs).scope(),
        exists|reply:Option<producer::Report<E>>| #[trigger] produced(final(fs).events(),*path,editor,reply,r)
            && (reply matches Some(report) ==> run.ensures((command,None),report)),
))]
pub(super) fn produce<P, H, C, F, Cmd, Lease, E>(
    fs: &mut F,
    run: impl FnOnce(Cmd, Option<&Lease>) -> producer::Report<E> + Copy,
    command: Cmd,
    path: &P,
    editor: C,
) -> Result<DirectEditOutcome<producer::Report<E>>, DirectEditCause<E>>
where
    F: Output<P, H, C, E>,
{
    let seen = fs.lookup(path);
    proof! { assert(fs.events() =~= seq![Event::Lookup(*path, seen)]); }
    proof! { if initial(seen) is Err {
        assert(produced::<P,H,C,E,E>(fs.events(),*path,editor,None,Err(initial(seen).unwrap_err())));
    } }
    let before = observe(seen)?;
    let report = run(command, None);
    let result = edit_produced(fs, path, before, report, editor);
    proof! {
        assert(fs.events().take(1)[0] == fs.events()[0]);
        assert(produced(fs.events(),*path,editor,Some(report),result));
    }
    result
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(fs).active(),
    ensures final(fs).active(), final(fs).scope() == old(fs).scope(),
        final(fs).events().len() >= old(fs).events().len(),
        final(fs).events().take(old(fs).events().len() as int) == old(fs).events(),
        after_producer(final(fs).events().skip(old(fs).events().len() as int),*path,before,editor,report,r),
))]
pub(super) fn edit_produced<P, H, C, F, E, W>(
    fs: &mut F,
    path: &P,
    before: Option<Version>,
    report: producer::Report<W>,
    editor: C,
) -> Result<DirectEditOutcome<producer::Report<W>>, DirectEditCause<E>>
where
    F: Output<P, H, C, E>,
{
    if !report.authorizes_edit() {
        fs.discard_unused(editor);
        return Ok(DirectEditOutcome::ProducerReturned(report));
    }
    drop(report);
    edit(fs, path, before, editor)?;
    Ok(DirectEditOutcome::Edited)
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
