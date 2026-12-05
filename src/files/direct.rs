//! Verify direct edits and cleanup against the path and open-file observations.

use crate::file_identity::{FileIdentity, same_identity};
#[cfg(verus_keep_ghost)]
use {
    crate::trace::{Trace, consume, end, event, start, then},
    vstd::prelude::*,
};

#[derive(Clone, Copy)]
pub(super) struct Version {
    pub(super) identity: FileIdentity,
    pub(super) size: u64,
    pub(super) modified: (i64, i64),
    pub(super) changed: (i64, i64),
}

#[derive(Clone, Copy)]
pub(super) struct Entry {
    pub(super) version: Version,
    pub(super) regular: bool,
    pub(super) links: u64,
}

/// Why an existing entry is unsuitable for direct editing.
#[derive(Debug)]
pub enum RejectedEntry {
    /// The entry is not a regular file.
    Nonregular,
    /// The link count differs from one.
    MultipleLinks,
}

/// What cleanup observed at the output path after an editor or close error.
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

/// Which operation failed after the opened artifact was passed to the editor.
#[derive(Clone, Copy, Debug)]
pub enum EditOperation {
    /// The editor may have modified the inode before returning its error.
    Edit,
    /// The editor returned success and closing the descriptor reported an error.
    Close,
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
    /// An error occurred after the editor gained access to the opened inode.
    AfterEdit {
        /// The operation that first failed.
        operation: EditOperation,
        /// The original editor or close error.
        error: E,
        /// The subsequent observations about the pathname.
        cleanup: DirectCleanup<E>,
    },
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

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (a == b),))]
fn same_version(a: Version, b: Version) -> bool {
    (a.identity, a.size, a.modified, a.changed) == (b.identity, b.size, b.modified, b.changed)
}

verus! {
    pub(super) enum Event<P,H,C,E> {
        Lookup(P,Result<Option<Entry>, E>),
        Open(P,Result<(H, Entry),E>),
        PrepareFailed(H,u64,E),
        Edit(H,u64,C,Result<(),E>),
        Close(H,Close<E>),
        Unlink(P,Result<(),E>),
    }

    pub(super) open spec fn cleanup<P,H,C,E>(t: Trace<Event<P,H,C,E>,DirectEditCause<E>>, path:P, opened: Version,
        op:EditOperation, e:E) -> bool {
        event(t) matches Event::Lookup(p,observation) && p == path && consume(t, |t| {
            let report = |cleanup| Err(DirectEditCause::AfterEdit {operation:op,error:e,cleanup});
            match observation {
                Err(error) => end(t,report(DirectCleanup::LookupFailed(error))),
                Ok(None) => end(t,report(DirectCleanup::Absent)),
                Ok(Some(entry)) if entry.regular && entry.links == 1 && entry.version.identity == opened.identity =>
                    event(t) matches Event::Unlink(p,reply) && p == path && consume(t, |tail| end(tail, report(match reply {
                        Ok(()) => DirectCleanup::Unlinked, Err(error) => DirectCleanup::UnlinkFailed(error),
                    }))),
                _ => end(t,report(DirectCleanup::Skipped)),
            }
        })
    }

    pub(super) open spec fn edit_file<P,H,C,E>(t: Trace<Event<P,H,C,E>,DirectEditCause<E>>, path:P, file:H, opened: Entry, editor:C) -> bool {
        if let Event::PrepareFailed(h,n,e) = event(t) {
            h == file && n == opened.version.size && consume(t, |tail| end(tail,Err(DirectEditCause::BeforeEdit(e))))
        } else {
            event(t) matches Event::Edit(h,n,c,r) && h == file && n == opened.version.size && c == editor &&
            consume(t, |t| match r {
                Err(e) => cleanup(t,path,opened.version,EditOperation::Edit,e),
                Ok(()) => event(t) matches Event::Close(h,closed) && h == file && consume(t, |t| match closed {
                    Close::Released | Close::Interrupted => end(t,Ok(())),
                    Close::Failed(e) => cleanup(t,path,opened.version,EditOperation::Close,e),
                }),
            })
        }
    }

    pub(super) open spec fn finished<P,H,C,E>(log: Seq<Event<P,H,C,E>>, path:P, before: Option<Version>, editor:C,
        result: Result<(),DirectEditCause<E>>) -> bool {
        let t = start(log,result);
        event(t) matches Event::Lookup(p,first) && p == path && then(t, match initial(first) {
            Err(e) => Err(e),
            Ok(Some(v)) if Some(v) != before => Ok(v),
            _ => Err(DirectEditCause::MissingOrUnchanged),
        }, |t,after| event(t) matches Event::Open(p,r) && p == path && then(t, match r {
            Err(e) => Err(DirectEditCause::BeforeEdit(e)),
            Ok((_,opened)) if checked(Some(opened)) != Ok(Some(after)) => Err(DirectEditCause::ChangedBeforeOpen),
            Ok(pair) => Ok(pair),
        }, |t,pair: (H,Entry)| edit_file(t,path,pair.0,pair.1,editor)))
    }
}

proof_trait! {
    trait Output<C> {
        spec { spec fn events(&self) -> Seq<Event<Self::Path,Self::File,C,Self::Error>>; }
        type Path;
        type File;
        type Error;

        fn lookup(&mut self, path: &Self::Path) -> (r: Result<Option<Entry>,Self::Error>) {
            ensures final(self).events() == old(self).events().push(Event::Lookup(*path,r)),
        }
        fn open(&mut self, path: &Self::Path) -> (r: Result<(Self::File,Entry),Self::Error>) {
            ensures final(self).events() == old(self).events().push(Event::Open(*path,r)),
        }
        fn update(&mut self, file: &Self::File, size:u64, editor:C) -> (r: Result<Result<(),Self::Error>,Self::Error>) {
            ensures final(self).events() == old(self).events().push(match r {
                Err(e) => Event::PrepareFailed(*file,size,e), Ok(result) => Event::Edit(*file,size,editor,result),
            }),
        }
        fn close(&mut self, file: Self::File) -> (r: Close<Self::Error>) {
            ensures final(self).events() == old(self).events().push(Event::Close(file,r)),
        }
        fn unlink(&mut self, path: &Self::Path) -> (r: Result<(),Self::Error>) {
            ensures final(self).events() == old(self).events().push(Event::Unlink(*path,r)),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures {
        let start = old(io).events().len();
        &&& final(io).events().len() >= start && final(io).events().take(start as int) == old(io).events()
        &&& finished(final(io).events().skip(start as int), *path, before, editor, r)
    },
))]
pub(super) fn edit<C, I: Output<C>>(
    io: &mut I,
    path: &I::Path,
    before: Option<Version>,
    editor: C,
) -> Result<(), DirectEditCause<I::Error>> {
    let Some(after) = observe(io.lookup(path))? else {
        return Err(DirectEditCause::MissingOrUnchanged);
    };
    if matches!(before, Some(original) if same_version(original,after)) {
        return Err(DirectEditCause::MissingOrUnchanged);
    }
    // Both error paths release the opened file before the cleanup lookup.
    let (identity, operation, error) = {
        let (file, opened) = match io.open(path) {
            Ok(pair) => pair,
            Err(e) => return Err(DirectEditCause::BeforeEdit(e)),
        };
        if !opened.regular || opened.links != 1 || !same_version(after, opened.version) {
            return Err(DirectEditCause::ChangedBeforeOpen);
        }
        let (operation, error) = match io.update(&file, opened.version.size, editor) {
            Err(e) => return Err(DirectEditCause::BeforeEdit(e)),
            Ok(Err(e)) => (EditOperation::Edit, e),
            Ok(Ok(())) => match io.close(file) {
                Close::Released | Close::Interrupted => return Ok(()),
                Close::Failed(e) => (EditOperation::Close, e),
            },
        };
        (opened.version.identity, operation, error)
    };
    let cleanup = match io.lookup(path) {
        Err(e) => DirectCleanup::LookupFailed(e),
        Ok(None) => DirectCleanup::Absent,
        Ok(Some(current))
            if current.regular
                && current.links == 1
                && same_identity(identity, current.version.identity) =>
        {
            match io.unlink(path) {
                Ok(()) => DirectCleanup::Unlinked,
                Err(e) => DirectCleanup::UnlinkFailed(e),
            }
        }
        Ok(Some(_)) => DirectCleanup::Skipped,
    };
    Err(DirectEditCause::AfterEdit {
        operation,
        error,
        cleanup,
    })
}

#[cfg(not(verus_keep_ghost))]
use crate::process::{completion, producer};
#[cfg(verus_keep_ghost)]
use crate::{
    child::{Outcome, WaitStatus},
    completion, producer,
};

verus! {
    pub(super) open spec fn produced<P,H,C,E,Cmd,S>(log: Seq<Event<P,H,C,E>>, path:P, command:Cmd,
        scratch:S, editor:C, run:Option<(Cmd,S,producer::RunResult<E>)>,
        result:Result<DirectEditOutcome<producer::RunResult<E>>,DirectEditCause<E>>) -> bool {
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

/// Snapshot the actual output path before running the command. Only a successful
/// producer returns its original snapshot and editor to the direct edit protocol.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(fs).events().len() == 0, old(io).run() is None,
        old(resources).state() is Pending,
    ensures produced(final(fs).events(), *path, launch.0, launch.1, editor, final(io).run(), r),
        match final(io).run() {
            None => *final(resources) == *old(resources),
            Some((_,_,report)) => if report.result() == Ok(Outcome::Exited(WaitStatus(0))) {
                final(resources).state() is ScratchReleased
            } else { final(resources).state() == if report.result() is Err { completion::CompletionState::ReleasedOnError } else { completion::CompletionState::Discarded } },
        },
))]
pub(super) fn produce<'a, C, F, R, G>(
    fs: &mut F,
    io: &mut R,
    resources: &mut G,
    launch: (R::Command, R::Scratch),
    path: &'a F::Path,
    editor: C,
) -> Result<DirectEditOutcome<producer::RunResult<R::Error>>, DirectEditCause<R::Error>>
where
    R: producer::Runner,
    F: Output<C, Error = R::Error>,
    G: completion::Resources<
            (&'a F::Path, Option<Version>, C),
            Error = R::Error,
            Scratch = R::Scratch,
        >,
{
    let seen = fs.lookup(path);
    proof! { assert(fs.events() =~= seq![Event::Lookup(*path, seen)]); }
    let before = observe(seen)?;
    match producer::gate(
        io,
        resources,
        launch.0,
        launch.1,
        (path, before, editor),
        false,
    ) {
        Ok((path, before, editor)) => {
            let result = edit(fs, path, before, editor);
            proof! { assert(fs.events().take(1)[0] == fs.events()[0]); }
            match result {
                Ok(()) => Ok(DirectEditOutcome::Edited),
                Err(e) => Err(e),
            }
        }
        Err(report) => Ok(DirectEditOutcome::ProducerReturned(report)),
    }
}
