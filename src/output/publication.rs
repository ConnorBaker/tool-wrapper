//! Publish the opened staged file only after its editor, sync and both pathname checks.

use crate::file_identity::FileIdentity;
#[cfg(verus_keep_ghost)]
use {
    crate::trace::{Trace, consume, end, event, start, then},
    vstd::prelude::*,
};

#[derive(Clone, Copy)]
pub(super) struct Entry {
    pub identity: FileIdentity,
    pub regular: bool,
    pub links: u64,
    pub size: u64,
}

pub(super) enum Lookup<T, E> {
    Present(T),
    Missing(E),
    Failed(E),
}

#[derive(Clone, Copy)]
pub(super) enum RenameMode {
    Create,
    Replace,
}

/// Why the operation ended before installing the staged artifact.
#[derive(Debug)]
pub enum UnpublishedCause<E> {
    /// The producer or filesystem returned this error.
    Io(E),
    /// The destination has no valid output basename.
    InvalidPath,
    /// The staged output is not a singly linked regular file.
    InvalidStaged,
    /// The name of the staged output no longer identifies the edited inode.
    ChangedStaged,
    /// An existing destination is not a regular file.
    InvalidDestination,
    /// A create-only reservation observed an occupied destination before rename.
    DestinationExists,
}

/// What this invocation established about the artifact when publication failed.
#[derive(Debug)]
pub enum PublicationError<E> {
    /// This invocation did not install its artifact.
    NotPublished(UnpublishedCause<E>),
    /// Rename reported failure and installation could not be ruled out.
    PublicationUnknown(E),
    /// Rename succeeded and syncing the destination directory then failed.
    PublishedDurabilityUnknown(E),
}

/// A returning producer either published durably or returned a status without publishing.
#[derive(Clone, Copy, Debug)]
#[cfg_attr(not(verus_keep_ghost), derive(Eq, PartialEq))]
pub enum PublishOutcome<Report> {
    /// The edited file was installed and the destination directory sync succeeded.
    PublishedDurably,
    /// Supervision returned without authorizing publication. The report retains the child and restoration observations.
    ProducerReturned(Report),
}

use PublicationError::{NotPublished, PublicationUnknown, PublishedDurabilityUnknown};
use UnpublishedCause::*;

// The commit point has two independent observations: installation and durability.
// An error reply alone cannot establish whether a remote rename took effect.
pub(super) enum CommitEvidence<E> {
    Installed(Result<(), E>),
    RenameError(E),
}
use CommitEvidence::{Installed, RenameError};

impl<E> CommitEvidence<E> {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(meaning), open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.meaning(),))]
    pub(super) fn report(self) -> Result<(), PublicationError<E>> {
        match self {
            Installed(Ok(())) => Ok(()),
            Installed(Err(e)) => Err(PublishedDurabilityUnknown(e)),
            RenameError(e) => Err(PublicationUnknown(e)),
        }
    }
}

verus! {
    pub(super) enum Event<P,H,C,E> {
        Open(P,Result<H,E>),
        Stat(H,Result<Entry,E>),
        PrepareFailed(H,u64,E),
        Edit(H,u64,C,Result<(),E>),
        Sync(H,Result<(),E>),
        Lookup(P,Lookup<Entry,E>),
        Destination(H,P,Lookup<bool,E>),
        Parent(P,Result<H,E>),
        Rename(P,P,H,RenameMode,Result<(),E>),
    }

    pub(super) open spec fn authorize<P,H,C,E>(t: Trace<Event<P,H,C,E>,PublicationError<E>>, staged:P, dest:P, entry:Entry, mode:RenameMode) -> bool {
        event(t) matches Event::Lookup(p,seen) && p == staged && then(t, staged_ok(entry,seen), |t,_|
            event(t) matches Event::Parent(p,r) && p == dest && then(t, io_result(r), |t,parent|
                event(t) matches Event::Destination(dir,p,seen) && dir == parent && p == dest && then(t, authorized(mode,seen), |t,_|
                    event(t) matches Event::Rename(from,to,dir,m,r) && from == staged && to == dest && dir == parent && m == mode &&
                    consume(t, |tail| match r {
                        Ok(()) => event(tail) matches Event::Sync(h,reply) && h == dir &&
                            consume(tail, |end_| end(end_, Installed(reply).meaning())),
                        Err(e) => end(tail,RenameError(e).meaning()),
                    }))))
    }

    pub(super) open spec fn finished<P,H,C,E>(log: Seq<Event<P,H,C,E>>, staged:P, dest:P, mode:RenameMode, editor:C,
        result:Result<(),PublicationError<E>>) -> bool {
        let t = start(log,result);
        event(t) matches Event::Open(path,r) && path == staged && then(t, io_result(r), |t,file|
            event(t) matches Event::Stat(h,r) && h == file && then(t, io_result(r), |t,entry: Entry|
                if !entry.regular || entry.links != 1 { end(t,Err(NotPublished(InvalidStaged))) }
                else if let Event::PrepareFailed(h,n,e) = event(t) {
                    h == file && n == entry.size && consume(t, |tail| end(tail,Err(NotPublished(Io(e)))))
                } else {
                    event(t) matches Event::Edit(h,n,c,r) && h == file && n == entry.size && c == editor &&
                    then(t, io_result(r), |t,_| event(t) matches Event::Sync(h,r) && h == file &&
                        then(t, io_result(r), |t,_| authorize(t,staged,dest,entry,mode)))
                }))
    }
}

verus! {
    /// Possible outcomes for this invocation, allowing the filesystem to do more than it acknowledged.
    pub(super) enum ArtifactState { Uninstalled, Visible, Durable }

    pub(super) open spec fn permits<E>(result: Result<(),PublicationError<E>>, world: ArtifactState) -> bool {
        match result {
            Ok(()) => world is Durable,
            Err(NotPublished(_)) => world is Uninstalled,
            Err(PublicationUnknown(_)) => true,
            Err(PublishedDurabilityUnknown(_)) => !(world is Uninstalled),
        }
    }

    pub(super) open spec fn observations<P,H,C,E>(log: Seq<Event<P,H,C,E>>, world: ArtifactState) -> bool {
        if log.len() > 0 && log.last() matches Event::Rename(_,_,_,_,Err(_)) { true }
        else if log.len() >= 2 && log[log.len()-2] matches Event::Rename(_,_,_,_,Ok(())) {
            !(world is Uninstalled) && (log.last() matches Event::Sync(_,Ok(())) ==> world is Durable)
        } else { world is Uninstalled }
    }

    /// Interpret the acknowledged commit effects independently of the returned report.
    pub(super) proof fn publication_knowledge<P,H,C,E>(log: Seq<Event<P,H,C,E>>, staged:P, dest:P,
        mode:RenameMode, editor:C, result:Result<(),PublicationError<E>>, world:ArtifactState)
        requires finished(log,staged,dest,mode,editor,result),
        ensures permits(result,world) == observations(log,world),
    { }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(destination_ok), open))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == destination_ok(seen),
        match seen { Lookup::Present(false) => r == Err(NotPublished(InvalidDestination)),
            Lookup::Present(_) => r == Ok(RenameMode::Replace), Lookup::Missing(_) => r == Ok(RenameMode::Create),
            Lookup::Failed(e) => r == Err(NotPublished(Io(e))) },
))]
pub(super) fn check_destination<E>(
    seen: Lookup<bool, E>,
) -> Result<RenameMode, PublicationError<E>> {
    match seen {
        Lookup::Present(false) => Err(NotPublished(InvalidDestination)),
        Lookup::Failed(e) => Err(NotPublished(Io(e))),
        Lookup::Present(_) => Ok(RenameMode::Replace),
        Lookup::Missing(_) => Ok(RenameMode::Create),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(authorized), open))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == authorized(mode,seen),
        match destination_ok(seen) {
            Err(e) => r == Err(e),
            Ok(current) => if mode is Create && current is Replace {
                r == Err(NotPublished(DestinationExists))
            } else { r is Ok },
        },
))]
pub(super) fn authorize_destination<E>(
    mode: RenameMode,
    seen: Lookup<bool, E>,
) -> Result<(), PublicationError<E>> {
    match (mode, check_destination(seen)) {
        (_, Err(e)) => Err(e),
        (RenameMode::Create, Ok(RenameMode::Replace)) => Err(NotPublished(DestinationExists)),
        (_, Ok(_)) => Ok(()),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(staged_ok), open))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == staged_ok(before,seen),
        match seen { Lookup::Missing(e) | Lookup::Failed(e) => r == Err(NotPublished(Io(e))),
            Lookup::Present(e) => if e.regular && e.links == 1 && e.identity == before.identity {
                r is Ok } else { r == Err(NotPublished(ChangedStaged)) } },
))]
pub(super) fn check_staged<E>(
    before: Entry,
    seen: Lookup<Entry, E>,
) -> Result<(), PublicationError<E>> {
    match seen {
        Lookup::Missing(e) | Lookup::Failed(e) => Err(NotPublished(Io(e))),
        Lookup::Present(entry)
            if entry.regular && entry.links == 1 && before.identity == entry.identity =>
        {
            Ok(())
        }
        _ => Err(NotPublished(ChangedStaged)),
    }
}

proof_trait! {
    trait Publication<Editor> {
        spec { spec fn events(&self) -> Seq<Event<Self::Path,Self::File,Editor,Self::Error>>; }
        type Path;
        type File;
        type Error;
        fn open(&mut self, path:&Self::Path) -> (r: Result<Self::File,Self::Error>) {
            ensures final(self).events() == old(self).events().push(Event::Open(*path,r)),
        }
        fn stat(&mut self, file:&Self::File) -> (r: Result<Entry,Self::Error>) {
            ensures final(self).events() == old(self).events().push(Event::Stat(*file,r)),
        }
        fn edit(&mut self, file:&Self::File, size:u64, editor:Editor) -> (r: Result<Result<(),Self::Error>,Self::Error>) {
            ensures final(self).events() == old(self).events().push(match r {
                Err(e) => Event::PrepareFailed(*file,size,e), Ok(result) => Event::Edit(*file,size,editor,result),
            }),
        }
        fn sync(&mut self, file:&Self::File) -> (r: Result<(),Self::Error>) {
            ensures final(self).events() == old(self).events().push(Event::Sync(*file,r)),
        }
        fn lookup(&mut self, path:&Self::Path) -> (r: Lookup<Entry,Self::Error>) {
            ensures final(self).events() == old(self).events().push(Event::Lookup(*path,r)),
        }
        fn parent(&mut self, path:&Self::Path) -> (r: Result<Self::File,Self::Error>) {
            ensures final(self).events() == old(self).events().push(Event::Parent(*path,r)),
        }
        fn destination(&mut self, parent:&Self::File, path:&Self::Path) -> (r: Lookup<bool,Self::Error>) {
            ensures final(self).events() == old(self).events().push(Event::Destination(*parent,*path,r)),
        }
        fn rename(&mut self, from:&Self::Path, to:&Self::Path, parent:&Self::File, mode:RenameMode) -> (r: Result<(),Self::Error>) {
            ensures final(self).events() == old(self).events().push(Event::Rename(*from,*to,*parent,mode,r)),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(io_result), open))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == io_result(observation), match observation { Ok(x) => r == Ok(x), Err(e) => r == Err(NotPublished(Io(e))) },
))]
pub(super) fn io<T, E>(observation: Result<T, E>) -> Result<T, PublicationError<E>> {
    match observation {
        Ok(x) => Ok(x),
        Err(e) => Err(NotPublished(Io(e))),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(fs).events().len() == 0,
    ensures finished(final(fs).events(),*staged,*destination,mode,editor,r),
))]
pub(super) fn publish<C, P: Publication<C>>(
    fs: &mut P,
    staged: &P::Path,
    destination: &P::Path,
    mode: RenameMode,
    editor: C,
) -> Result<(), PublicationError<P::Error>> {
    let file = io(fs.open(staged))?;
    let entry = io(fs.stat(&file))?;
    if !entry.regular || entry.links != 1 {
        return Err(NotPublished(InvalidStaged));
    }
    io(io(fs.edit(&file, entry.size, editor))?)?;
    io(fs.sync(&file))?;
    check_staged(entry, fs.lookup(staged))?;
    let parent = io(fs.parent(destination))?;
    authorize_destination(mode, fs.destination(&parent, destination))?;
    match fs.rename(staged, destination, &parent, mode) {
        Ok(()) => Installed(fs.sync(&parent)),
        Err(e) => RenameError(e),
    }
    .report()
}
