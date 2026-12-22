//! Publish the opened staged file only after its editor, sync and both pathname checks.

use crate::file_identity::Entry;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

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

/// The operation that failed before the rename was attempted.
#[derive(Clone, Copy, Debug)]
#[cfg_attr(not(verus_keep_ghost), derive(Eq, PartialEq))]
pub enum PublicationOperation {
    /// Resolve the requested destination against the current directory.
    ResolveDestination,
    /// Inspect the destination when selecting the rename policy.
    InspectDestination,
    /// Reserve a private sibling directory for the producer.
    CreateStagingDirectory,
    /// Build the command with the reserved output pathname.
    BuildProducerCommand,
    /// Open the produced file at the staged pathname.
    OpenStagedFile,
    /// Read metadata from that open file.
    InspectStagedFile,
    /// Prepare the artifact on the open file before calling the editor.
    PrepareArtifact,
    /// Run the caller's editor on the prepared artifact.
    EditArtifact,
    /// Sync the edited file before rename.
    SyncStagedFile,
    /// Inspect the staged pathname again to confirm its binding.
    RecheckStagedFile,
    /// Open the directory that will receive the rename.
    OpenDestinationDirectory,
    /// Inspect the destination basename relative to the open directory.
    RecheckDestination,
}

/// Why the operation ended before installing the staged artifact.
#[derive(Debug)]
pub enum UnpublishedCause<E> {
    /// The original error and the operation that produced it.
    Io(PublicationOperation, E),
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

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match result { Ok(()) => Ok(PublishOutcome::PublishedDurably), Err(error) => Err(error) },
))]
pub(super) fn reported<Report, E>(
    result: Result<(), PublicationError<E>>,
) -> Result<PublishOutcome<Report>, PublicationError<E>> {
    match result {
        Ok(()) => Ok(PublishOutcome::PublishedDurably),
        Err(error) => Err(error),
    }
}

/// What happened when the operation closed its private staging directory.
#[derive(Debug)]
pub enum StagingCleanup<E> {
    /// Reservation returned without giving the operation a directory owner.
    NoOwner,
    /// The result of removing the retained staging directory. Failure can leave a partial tree.
    Attempted(Result<(), E>),
}

/// Publication and staging cleanup report separate observations.
#[derive(Debug)]
pub struct PublicationReport<T, E> {
    /// The producer or publication result, including what is known about installation.
    pub outcome: Result<T, PublicationError<E>>,
    /// The cleanup result for this operation's staging directory.
    pub cleanup: StagingCleanup<E>,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.outcome == Err(error), r.cleanup == StagingCleanup::NoOwner,
))]
pub(super) fn unreserved<T, E>(error: PublicationError<E>) -> PublicationReport<T, E> {
    PublicationReport {
        outcome: Err(error),
        cleanup: StagingCleanup::NoOwner,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.outcome == outcome, r.cleanup == StagingCleanup::Attempted(cleanup),
))]
pub(super) fn remove_attempt<T, E>(
    outcome: Result<T, PublicationError<E>>,
    cleanup: Result<(), E>,
) -> PublicationReport<T, E> {
    PublicationReport {
        outcome,
        cleanup: StagingCleanup::Attempted(cleanup),
    }
}

use PublicationError::{NotPublished, PublicationUnknown, PublishedDurabilityUnknown};
use PublicationOperation::*;
use UnpublishedCause::*;

/// The producer path also contains the exact destination directory and basename.
pub(super) struct Staged<P: PublicationPath> {
    path: P,
    parent_end: usize,
    name_start: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<P: PublicationPath> Staged<P> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires parent_end <= name_start < path.bytes().len(),
            component(path.bytes().skip(name_start as int)),
        ensures *r.path_value() == path,
            r.destination() == (path.bytes().take(parent_end as int), path.bytes().skip(name_start as int)),
    ))]
    pub(super) fn new(path: P, parent_end: usize, name_start: usize) -> Self {
        Self {
            path,
            parent_end,
            name_start,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.path_value(),))]
    pub(super) fn path(&self) -> &P {
        &self.path
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures self.destination() == (r.0@,r.1@), component(r.1@),
    ))]
    fn parts(&self) -> (&[u8], &[u8]) {
        proof! { use_type_invariant(self); }
        let path = self.path.as_bytes();
        (&path[..self.parent_end], &path[self.name_start..])
    }
}

verus! {
    pub(super) type Destination = (Seq<u8>, Seq<u8>);

    impl<P: PublicationPath> Staged<P> {
        #[verifier::type_invariant]
        pub(super) closed spec fn valid(&self) -> bool {
            self.parent_end <= self.name_start < self.path.bytes().len()
                && component(self.path.bytes().skip(self.name_start as int))
        }

        pub(super) closed spec fn path_value(&self) -> &P { &self.path }

        pub(super) closed spec fn destination(&self) -> Destination {
            (self.path.bytes().take(self.parent_end as int), self.path.bytes().skip(self.name_start as int))
        }

        pub(super) proof fn admitted_coordinates(&self)
            requires self.valid(), !self.path_value().bytes().contains(0u8),
            ensures !self.destination().0.contains(0u8), !self.destination().1.contains(0u8),
        {
            let path = self.path.bytes();
            vstd::seq_lib::lemma_seq_subrange_elements(path,0,self.parent_end as int,0u8);
            vstd::seq_lib::lemma_seq_subrange_elements(path,self.name_start as int,path.len() as int,0u8);
        }
    }

    pub(super) open spec fn component(name: Seq<u8>) -> bool {
        name.len() > 0 && !name.contains(b'/') && name != (b".")@ && name != (b"..")@
    }
}

proof_trait! {
    trait PublicationPath {
        spec {
            spec fn bytes(&self) -> Seq<u8>;
            spec fn parts(bytes: Seq<u8>) -> Option<(Seq<u8>,Seq<u8>)>;
        }
        fn as_bytes(&self) -> (r: &[u8]) { ensures r@ == self.bytes(), }
        fn split(&self) -> (r: Option<(&[u8], &[u8])>) {
            ensures match r {
                None => Self::parts(self.bytes()) is None,
                Some((parent,name)) => Self::parts(self.bytes()) == Some((parent@,name@)) && component(name@)
                    && (self.bytes().len() > 0 && self.bytes()[0] == b'/' ==> parent.len() > 0 && parent@[0] == b'/'),
            },
        }
    }
}

verus! {
    pub(super) open spec fn reject<T,E>(reply:Result<T,PublicationError<E>>) -> Option<Result<(),PublicationError<E>>> {
        match reply { Ok(_) => None, Err(error) => Some(Err(error)) }
    }

    // A publication ends at its first rejecting observation or at the
    // directory sync after acknowledged rename.
    pub(super) open spec fn terminal<P,H,C,E>(event:Event<P,H,C,E>,entry:Entry,i:int,mode:RenameMode)
        -> Option<Result<(),PublicationError<E>>>
    {
        match event {
            Event::Open(_,r) => reject(io_result(OpenStagedFile,r)),
            Event::Stat(_,Ok(entry)) if !entry.regular || entry.links != 1 => Some(Err(NotPublished(InvalidStaged))),
            Event::Stat(_,r) => reject(io_result(InspectStagedFile,r)),
            Event::Edit(_,_,_,Err(e)) => Some(Err(NotPublished(Io(PrepareArtifact,e)))),
            Event::Edit(_,_,_,Ok(r)) => reject(io_result(EditArtifact,r)),
            Event::Sync(_,r) if i == 8 => Some(match r {
                Ok(()) => Ok(()), Err(e) => Err(PublishedDurabilityUnknown(e)),
            }),
            Event::Sync(_,r) => reject(io_result(SyncStagedFile,r)),
            Event::Lookup(_,seen) => reject(staged_ok(entry,seen)),
            Event::Parent(_,r) => reject(io_result(OpenDestinationDirectory,r)),
            Event::Destination(_,_,seen) => reject(authorized(mode,seen)),
            Event::Rename(_,_,_,_,r) => match r { Ok(()) => None, Err(e) => Some(Err(PublicationUnknown(e))) },
        }
    }

    pub(super) open spec fn finished<P,H,C,E>(log:Seq<Event<P,H,C,E>>,staged:P,dest:Destination,mode:RenameMode,editor:C,
        result:Result<(),PublicationError<E>>) -> bool {
        &&& log.len() > 0
        &&& owner_operands(log) && commit_coordinates(log,staged,dest,mode)
        &&& log.len() > 2 ==> (log[1] matches Event::Stat(_,Ok(entry))
            && log[2] matches Event::Edit(_,size,callback,_) && size == entry.version.size && callback == editor)
        &&& forall|i:int| 0 <= i < log.len() ==> {
            terminal(#[trigger] log[i],log[1]->Stat_1->Ok_0,i,mode)
                == if i + 1 == log.len() { Some(result) } else { None }
        }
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
        &&& (forall|i:int| 0 <= i < log.len() ==> !((#[trigger] log[i]) is Rename)) ==> world is Uninstalled
        &&& forall|i:int| 0 <= i < log.len() ==> ((#[trigger] log[i]) matches Event::Rename(_,parent,_,_,Ok(())) ==> {
            &&& !(world is Uninstalled)
            &&& forall|j:int| i < j < log.len() ==> ((#[trigger] log[j]) matches Event::Sync(dir,Ok(())) && dir == parent) ==> world is Durable
        })
    }

    pub(super) open spec fn released<P,H,C,E>(log:Seq<Event<P,H,C,E>>) -> Seq<H> {
        match (log.len() > 0,log[0]) {
            (true,Event::Open(_,Ok(file))) => match (log.len() > 5,log[5]) {
                (true,Event::Parent(_,Ok(dir))) => seq![dir,file],
                _ => seq![file],
            },
            _ => Seq::empty(),
        }
    }

    // The staged and parent owners are acquired in different phases. An
    // error may end either phase, leaving only its successful acquisitions.
    pub(super) open spec fn owner_operands<P,H,C,E>(log:Seq<Event<P,H,C,E>>) -> bool {
        &&& log.len() <= 9
        &&& forall|i:int| 0 <= i < log.len() ==> match i as u8 {
            0 => (#[trigger] log[i]) is Open,
            1 => log[0] matches Event::Open(_,Ok(file)) && log[i] matches Event::Stat(f,_) && f == file,
            2 => log[0] matches Event::Open(_,Ok(file)) && log[i] matches Event::Edit(f,_,_,_) && f == file,
            3 => log[0] matches Event::Open(_,Ok(file)) && log[i] matches Event::Sync(f,_) && f == file,
            4 => log[i] is Lookup,
            5 => log[i] is Parent,
            6 => log[5] matches Event::Parent(_,Ok(dir)) && log[i] matches Event::Destination(f,_,_) && f == dir,
            7 => log[5] matches Event::Parent(_,Ok(dir)) && log[i] matches Event::Rename(_,f,_,_,_) && f == dir,
            _ => log[5] matches Event::Parent(_,Ok(dir)) && log[i] matches Event::Sync(f,_) && f == dir,
        }
    }

    pub(super) proof fn owner_operand_prefix<P,H,C,E>(log:Seq<Event<P,H,C,E>>, prefix:Seq<Event<P,H,C,E>>)
        requires owner_operands(log), prefix.len() <= log.len(),
            forall|i:int| 0 <= i < prefix.len() ==> #[trigger] prefix[i] == log[i],
        ensures owner_operands(prefix),
    {}

    // Project the reserved coordinates and mode independently of acquired owners.
    pub(super) open spec fn commit_coordinates<P,H,C,E>(log:Seq<Event<P,H,C,E>>,
        staged:P, dest:Destination, mode:RenameMode,
    ) -> bool {
        let (directory,name) = dest;
        &&& log.len() > 0 ==> log[0]->Open_0 == staged
        &&& log.len() > 4 ==> log[4]->Lookup_0 == staged
        &&& log.len() > 5 ==> component(name) && log[5]->Parent_0 == directory
        &&& log.len() > 6 ==> log[6]->Destination_1 == name
        &&& log.len() > 7 ==> log[7]->Rename_0 == staged && log[7]->Rename_2 == name
            && log[7]->Rename_3 == (mode is Create)
    }

    /// Interpret the acknowledged commit effects independently of the returned report.
    pub(super) proof fn publication_knowledge<P,H,C,E>(log: Seq<Event<P,H,C,E>>, staged:P, dest:Destination,
        mode:RenameMode, editor:C, result:Result<(),PublicationError<E>>, world:ArtifactState)
        requires finished(log,staged,dest,mode,editor,result),
        ensures permits(result,world) == observations(log,world),
    {
        let rename = log.len() - if log.len() > 0 && log.last() is Rename { 1int } else { 2int };
        assert(forall|i:int| 0 <= i < log.len() && (#[trigger] log[i]) is Rename ==> i == rename);
        if rename >= 0 && log[rename] is Rename {
            if let Event::Rename(_,parent,_,_,Ok(())) = log[rename] {
                assert((log.last() matches Event::Sync(dir,Ok(())) && dir == parent) == (result is Ok));
            }
        } else {
            assert(forall|i:int| 0 <= i < log.len() ==> !((#[trigger] log[i]) is Rename));
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(destination_ok), open))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == destination_ok(operation,seen),
        match seen { Lookup::Present(false) => r == Err(NotPublished(InvalidDestination)),
            Lookup::Present(_) => r == Ok(RenameMode::Replace), Lookup::Missing(_) => r == Ok(RenameMode::Create),
            Lookup::Failed(e) => r == Err(NotPublished(Io(operation,e))) },
))]
pub(super) fn check_destination<E>(
    operation: PublicationOperation,
    seen: Lookup<bool, E>,
) -> Result<RenameMode, PublicationError<E>> {
    match seen {
        Lookup::Present(false) => Err(NotPublished(InvalidDestination)),
        Lookup::Failed(e) => Err(NotPublished(Io(operation, e))),
        Lookup::Present(_) => Ok(RenameMode::Replace),
        Lookup::Missing(_) => Ok(RenameMode::Create),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(authorized), open))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == authorized(mode,seen),
        match destination_ok(RecheckDestination,seen) {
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
    match (mode, check_destination(RecheckDestination, seen)) {
        (_, Err(e)) => Err(e),
        (RenameMode::Create, Ok(RenameMode::Replace)) => Err(NotPublished(DestinationExists)),
        (_, Ok(_)) => Ok(()),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(staged_ok), open))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == staged_ok(before,seen),
        match seen { Lookup::Missing(e) | Lookup::Failed(e) => r == Err(NotPublished(Io(RecheckStagedFile,e))),
            Lookup::Present(e) => if e.regular && e.links == 1 && e.version.identity == before.version.identity {
                r is Ok } else { r == Err(NotPublished(ChangedStaged)) } },
))]
pub(super) fn check_staged<E>(
    before: Entry,
    seen: Lookup<Entry, E>,
) -> Result<(), PublicationError<E>> {
    match seen {
        Lookup::Missing(e) | Lookup::Failed(e) => Err(NotPublished(Io(RecheckStagedFile, e))),
        Lookup::Present(entry)
            if entry.regular
                && entry.links == 1
                && before.version.identity == entry.version.identity =>
        {
            Ok(())
        }
        _ => Err(NotPublished(ChangedStaged)),
    }
}

observed_trait! {
    trait Publication<P,H,C,E> observes Event scope #[verifier::prophetic] active retired seal (H) {
        fn open(path: borrowed P) -> Result<H,E> => Open;
        fn stat(file: borrowed H) -> Result<Entry,E> => Stat;
        fn edit(file: borrowed H, size: owned u64, editor: owned C) -> Result<Result<(),E>,E> => Edit;
        fn sync(file: borrowed H) -> Result<(),E> => Sync;
        fn lookup(path: borrowed P) -> Lookup<Entry,E> => Lookup;
        fn parent(path: bytes [u8]) -> Result<H,E> => Parent;
        fn destination(parent: borrowed H, name: bytes [u8]) -> Lookup<bool,E> => Destination;
        fn rename(from: borrowed P, parent: borrowed H, name: bytes [u8], exclusive: owned bool) -> Result<(),E> => Rename;
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(io_result), open))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == io_result(operation,observation),
))]
pub(super) fn io<T, E>(
    operation: PublicationOperation,
    observation: Result<T, E>,
) -> Result<T, PublicationError<E>> {
    match observation {
        Ok(x) => Ok(x),
        Err(e) => Err(NotPublished(Io(operation, e))),
    }
}

verus! {
    pub(super) open spec fn unused_editor<P,H,C,E>(log:Seq<Event<P,H,C,E>>, editor:C) -> Option<C> {
        if log.len() < 3 { Some(editor) } else { None }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(fs).active(), old(fs).events().len() == 0,
    ensures finished(final(fs).events(),*stage.path_value(),stage.destination(),mode,editor,r.0),
        r.1 == unused_editor(final(fs).events(),editor),
        owner_operands(final(fs).events()),
        final(fs).retired(), final(fs).scope() == old(fs).scope(),
        final(fs).releases() == released(final(fs).events()).map_values(|owner:H| I::owner_key(&owner)),
))]
pub(super) fn publish<P: PublicationPath, H, C, E, I: Publication<P, H, C, E>>(
    fs: &mut I,
    stage: &Staged<P>,
    mode: RenameMode,
    editor: C,
) -> (Result<(), PublicationError<E>>, Option<C>) {
    let staged = stage.path();
    let (directory, name) = stage.parts();
    let report = 'open: {
        let file = match io(OpenStagedFile, fs.open(staged)) {
            Ok(file) => file,
            Err(error) => break 'open (Err(error), Some(editor)),
        };
        let report = 'staged: {
            let entry = match io(InspectStagedFile, fs.stat(&file)) {
                Ok(entry) if entry.regular && entry.links == 1 => entry,
                Ok(_) => break 'staged (Err(NotPublished(InvalidStaged)), Some(editor)),
                Err(error) => break 'staged (Err(error), Some(editor)),
            };
            let outcome = 'edited: {
                match fs.edit(&file, entry.version.size, editor) {
                    Err(error) => break 'edited Err(NotPublished(Io(PrepareArtifact, error))),
                    Ok(Err(error)) => break 'edited Err(NotPublished(Io(EditArtifact, error))),
                    Ok(Ok(())) => (),
                }
                if let Err(error) = io(SyncStagedFile, fs.sync(&file)) {
                    break 'edited Err(error);
                }
                if let Err(error) = check_staged(entry, fs.lookup(staged)) {
                    break 'edited Err(error);
                }
                let parent = match io(OpenDestinationDirectory, fs.parent(directory)) {
                    Ok(parent) => parent,
                    Err(error) => break 'edited Err(error),
                };
                let report = 'commit: {
                    if let Err(error) = authorize_destination(mode, fs.destination(&parent, name)) {
                        break 'commit Err(error);
                    }
                    if let Err(error) =
                        fs.rename(staged, &parent, name, matches!(mode, RenameMode::Create))
                    {
                        break 'commit Err(PublicationUnknown(error));
                    }
                    match fs.sync(&parent) {
                        Ok(()) => Ok(()),
                        Err(error) => Err(PublishedDurabilityUnknown(error)),
                    }
                };
                fs.retire(parent);
                report
            };
            (outcome, None)
        };
        fs.retire(file);
        report
    };
    #[cfg(verus_keep_ghost)]
    fs.seal();
    report
}
