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

pub(super) enum Fault {
    Nonregular,
    MultipleLinks,
}

pub(super) enum Failure<E> {
    Io(E),
    Rejected(Fault),
    MissingOrUnchanged,
    ChangedBeforeOpen,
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
        entry matches Some(e) ==> if !e.regular { r == Err(Fault::Nonregular) }
            else if e.links != 1 { r == Err(Fault::MultipleLinks) } else { r == Ok(Some(e.version)) },
))]
pub(super) fn check(entry: Option<Entry>) -> Result<Option<Version>, Fault> {
    match entry {
        Some(e) if !e.regular => Err(Fault::Nonregular),
        Some(e) if e.links != 1 => Err(Fault::MultipleLinks),
        Some(e) => Ok(Some(e.version)),
        None => Ok(None),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(initial), open))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == initial(seen), match seen {
        Err(e) => r == Err(Failure::Io(e)),
        Ok(entry) => match checked(entry) { Ok(v) => r == Ok(v), Err(f) => r == Err(Failure::Rejected(f)) },
    },
))]
pub(super) fn observe<E>(seen: Result<Option<Entry>, E>) -> Result<Option<Version>, Failure<E>> {
    match seen {
        Err(error) => Err(Failure::Io(error)),
        Ok(entry) => match check(entry) {
            Ok(version) => Ok(version),
            Err(fault) => Err(Failure::Rejected(fault)),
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

    pub(super) open spec fn cleanup<P,H,C,E>(t: Trace<Event<P,H,C,E>,Failure<E>>, path:P, opened: Version, e:E) -> bool {
        event(t) matches Event::Lookup(p,observation) && p == path && consume(t, |t|
            if observation matches Ok(Some(entry)) && entry.regular && entry.links == 1 &&
                entry.version.identity == opened.identity {
                event(t) matches Event::Unlink(p,_) && p == path && consume(t, |tail| end(tail,Err(Failure::Io(e))))
            } else { end(t,Err(Failure::Io(e))) })
    }

    pub(super) open spec fn edit_file<P,H,C,E>(t: Trace<Event<P,H,C,E>,Failure<E>>, path:P, file:H, opened: Entry, editor:C) -> bool {
        if let Event::PrepareFailed(h,n,e) = event(t) {
            h == file && n == opened.version.size && consume(t, |tail| end(tail,Err(Failure::Io(e))))
        } else {
            event(t) matches Event::Edit(h,n,c,r) && h == file && n == opened.version.size && c == editor &&
            consume(t, |t| match r {
                Err(e) => cleanup(t,path,opened.version,e),
                Ok(()) => event(t) matches Event::Close(h,closed) && h == file && consume(t, |t| match closed {
                    Close::Released | Close::Interrupted => end(t,Ok(())),
                    Close::Failed(e) => cleanup(t,path,opened.version,e),
                }),
            })
        }
    }

    pub(super) open spec fn finished<P,H,C,E>(log: Seq<Event<P,H,C,E>>, path:P, before: Option<Version>, editor:C,
        result: Result<(),Failure<E>>) -> bool {
        let t = start(log,result);
        event(t) matches Event::Lookup(p,first) && p == path && then(t, match initial(first) {
            Err(e) => Err(e),
            Ok(Some(v)) if Some(v) != before => Ok(v),
            _ => Err(Failure::MissingOrUnchanged),
        }, |t,after| event(t) matches Event::Open(p,r) && p == path && then(t, match r {
            Err(e) => Err(Failure::Io(e)),
            Ok((_,opened)) if checked(Some(opened)) != Ok(Some(after)) => Err(Failure::ChangedBeforeOpen),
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
) -> Result<(), Failure<I::Error>> {
    let Some(after) = observe(io.lookup(path))? else {
        return Err(Failure::MissingOrUnchanged);
    };
    if matches!(before, Some(original) if same_version(original,after)) {
        return Err(Failure::MissingOrUnchanged);
    }
    // Both error paths release the opened file before the cleanup lookup.
    let (identity, error) = {
        let (file, opened) = match io.open(path) {
            Ok(pair) => pair,
            Err(e) => return Err(Failure::Io(e)),
        };
        if !opened.regular || opened.links != 1 || !same_version(after, opened.version) {
            return Err(Failure::ChangedBeforeOpen);
        }
        let error = match io.update(&file, opened.version.size, editor) {
            Err(e) => return Err(Failure::Io(e)),
            Ok(Err(e)) => e,
            Ok(Ok(())) => match io.close(file) {
                Close::Released | Close::Interrupted => return Ok(()),
                Close::Failed(e) => e,
            },
        };
        (opened.version.identity, error)
    };
    if matches!(io.lookup(path), Ok(Some(current)) if current.regular && current.links == 1
        && same_identity(identity,current.version.identity))
    {
        let _ = io.unlink(path);
    }
    Err(Failure::Io(error))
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
        result:Result<i32,producer::Error<E,Failure<E>>>) -> bool {
        &&& log.len() > 0
        &&& log[0] matches Event::Lookup(p,seen) && p == path && match initial(seen) {
            Err(e) => run is None && log.len() == 1 && result == Err(producer::Error::Output(e)),
            Ok(before) => run matches Some((cmd,lease,outcome)) && cmd == command && lease == scratch &&
                match outcome {
                    Ok(Outcome::Exited(WaitStatus(0))) => match result {
                        Ok(0) => finished(log.skip(1),path,before,editor,Ok(())),
                        Err(producer::Error::Output(e)) => finished(log.skip(1),path,before,editor,Err(e)),
                        _ => false,
                    },
                    Ok(Outcome::Exited(s)) => log.len() == 1 && result == Ok(completion::returning_code(s)),
                    Ok(Outcome::LaunchFailed(_)) => log.len() == 1 && result == Ok(127),
                    Err(e) => log.len() == 1 && result == Err(producer::Error::Run(e)),
                },
        }
    }
}

/// Snapshot the actual output path before running the command. Only a successful
/// producer returns its original snapshot and editor to the direct edit protocol.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(fs).events().len() == 0, old(io).run() is None,
        old(resources).state() is Pending, old(exit).phase() is Ready,
    ensures produced(final(fs).events(), *path, launch.0, launch.1, editor, final(io).run(), r),
        match final(io).run() {
            None => *final(resources) == *old(resources) && *final(exit) == *old(exit),
            Some((_,_,outcome)) => if outcome == Ok(Outcome::Exited(WaitStatus(0))) {
                final(resources).state() is ScratchReleased && final(exit).phase() is Ready
            } else {
                match r {
                    Ok(code) => completion::completed(outcome,final(resources).state(),final(exit).phase(),Ok(code)),
                    Err(producer::Error::Run(e)) => completion::completed(outcome,final(resources).state(),final(exit).phase(),Err(e)),
                    Err(producer::Error::Output(_)) => false,
                }
            },
        },
))]
pub(super) fn produce<'a, C, F, R, G, I>(
    fs: &mut F,
    io: &mut R,
    resources: &mut G,
    exit: &mut I,
    launch: (R::Command, R::Scratch),
    path: &'a F::Path,
    editor: C,
) -> Result<i32, producer::Error<R::Error, Failure<R::Error>>>
where
    R: producer::Runner,
    F: Output<C, Error = R::Error>,
    G: completion::Resources<
            (&'a F::Path, Option<Version>, C),
            Error = R::Error,
            Scratch = R::Scratch,
        >,
    I: completion::ExitIo,
{
    use producer::Error::{Output, Run};
    let seen = fs.lookup(path);
    proof! { assert(fs.events() =~= seq![Event::Lookup(*path, seen)]); }
    let before = match observe(seen) {
        Ok(version) => version,
        Err(error) => return Err(Output(error)),
    };
    match producer::gate(
        io,
        resources,
        exit,
        launch.0,
        launch.1,
        (path, before, editor),
    ) {
        Ok(completion::Step::Ready((path, before, editor))) => {
            let result = edit(fs, path, before, editor);
            proof! { assert(fs.events().take(1)[0] == fs.events()[0]); }
            match result {
                Ok(()) => Ok(0),
                Err(e) => Err(Output(e)),
            }
        }
        Ok(completion::Step::Returned(code)) => Ok(code),
        Err(e) => Err(Run(e)),
    }
}
