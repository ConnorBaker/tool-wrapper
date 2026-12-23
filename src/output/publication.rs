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
        {}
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

use crate::installed_open::{OPEN_DIRECTORY, OPEN_GENERATED};
#[cfg(verus_keep_ghost)]
use crate::{
    installed_open::{description, slot},
    native_artifact::Error,
    native_commit::{Observations, borrowed, current_slots, retain, retains},
    native_direct_output::PathIo,
    native_publication_io::{
        self as lending, Editor, checked_edit as edit_checked,
        installed_files::{open_installed as open_bytes, retire_installed as retire_file},
    },
    native_task::HOST,
    publication_commit::*,
};
use std::fs::File;
#[cfg(not(verus_keep_ghost))]
use {
    super::{
        check_name, inspect_file, open_bytes, recheck_stage, rename_file, retire_file, sync_file,
    },
    crate::artifact::{Editor, edit_checked},
    std::io::Error,
};

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures retains(old(actor),final(actor)),
        published(old(actor),final(actor),stage.path_value().bytes(),stage.destination(),mode,editor,r.0),
        r.1 == unused(editor,r.0), crate::public_publication::edited(final(actor),editor,crate::public_publication::editor_result(r.0)),
))]
pub(super) fn publish<P: PublicationPath, C: Editor>(
    #[cfg(verus_keep_ghost)] actor: &mut C::Io,
    stage: &Staged<P>,
    mode: RenameMode,
    editor: C,
) -> (Result<(), PublicationError<Error>>, Option<C>) {
    proof! { reveal(published); }
    let path = stage.path().as_bytes();
    let (directory, name) = stage.parts();
    let answer = with_actor!(actor, open_bytes(path, OPEN_GENERATED));
    proof_decl! { let ghost opened = *actor; }
    proof! { assert(acquired(old(actor),actor,path@,false,answer)); }
    let file = match answer {
        Err(e) => return (Err(NotPublished(Io(OpenStagedFile, e))), Some(editor)),
        Ok(file) => file,
    };
    proof! { use_type_invariant(stage); stage.admitted_coordinates(); }
    let read = with_actor!(actor, inspect_file(&file));
    proof_decl! { let ghost at = *actor; }
    let result = match read {
        Err(e) => (Err(NotPublished(Io(InspectStagedFile, e))), Some(editor)),
        Ok(entry) if !entry.regular || entry.links != 1 => {
            (Err(NotPublished(InvalidStaged)), Some(editor))
        }
        Ok(entry) => {
            let reply = with_actor!(
                (actor, HOST),
                edit_checked(&file, entry.version.size, editor)
            );
            proof_decl! { let ghost edited = *actor; }
            let result = match reply {
                Err(e) => Err(NotPublished(Io(PrepareArtifact, e))),
                Ok(Err(e)) => Err(NotPublished(Io(EditArtifact, e))),
                Ok(Ok(())) => {
                    with_actor!(actor, prepare(path, directory, name, mode, &file, entry))
                }
            };
            proof! {
                retain(&at,&edited,actor);
                if let Ok(r) = reply {
                    if let Ok(value) = r { assert(value == ()); }
                    lending::report_invocation(HOST,at.history(),current_slots(&at),&edited,actor,editor,lending::key(&file),entry.version,r);
                }
                lending::retain_loan(&at,&edited,actor,slot(&file));
            }
            (result, None)
        }
    };
    proof_decl! { let ghost done = *actor; }
    with_actor!(actor, retire_file(file));
    proof! {
        archive(&done,actor,editor,crate::public_publication::editor_result(result.0));
        retain(&opened,&at,&done);
        retain(&opened,&done,actor);
        retain(old(actor),&opened,actor);
        lending::retain_loan(&opened,&at,&done,slot(&file));
        assert(file_scope(&opened,&done,path@,(directory@,name@),mode,file,editor,result.0,result.1));
    }
    result
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires !path@.contains(0u8), !name@.contains(0u8),
        borrowed(current_slots(old(actor)),slot(file),description(file)),
    ensures prepared(old(actor),final(actor),path@,(directory@,name@),mode,*file,entry,r),
))]
fn prepare<#[cfg(verus_keep_ghost)] K: PathIo>(
    #[cfg(verus_keep_ghost)] actor: &mut K,
    path: &[u8],
    directory: &[u8],
    name: &[u8],
    mode: RenameMode,
    file: &File,
    entry: Entry,
) -> Result<(), PublicationError<Error>> {
    proof! { reveal(parent_scope); }
    io(SyncStagedFile, with_actor!(actor, sync_file(file)))?;
    proof_decl! { let ghost wrote = *actor; }
    let seen = with_actor!(actor, recheck_stage(path));
    proof_decl! { let ghost checked = *actor; }
    proof! { stable_chain(old(actor),&wrote,actor); }
    check_staged(entry, seen)?;
    let answer = with_actor!(actor, open_bytes(directory, OPEN_DIRECTORY));
    proof_decl! { let ghost opened = *actor; }
    proof! {
        assert(acquired(&checked,&opened,directory@,true,answer));
        directory_loan(&checked,&opened,directory@,file,answer);
    }
    let result = match answer {
        Err(e) => Err(NotPublished(Io(OpenDestinationDirectory, e))),
        Ok(parent) => {
            let report = with_actor!(actor, install(path, &parent, name, mode));
            proof_decl! { let ghost done = *actor; }
            with_actor!(actor, retire_file(parent));
            proof! {
                retire_parent(&checked,&opened,&done,actor,file,&parent,path@,(directory@,name@),mode,report);
            }
            report
        }
    };
    proof! {
        retain(old(actor),&checked,actor);
        lending::retain_loan(old(actor),&checked,actor,slot(file));
    }
    result
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires !path@.contains(0u8), !name@.contains(0u8),
    ensures installed_at(old(actor),final(actor),path@,*parent,name@,mode,r),
))]
fn install<#[cfg(verus_keep_ghost)] K: PathIo>(
    #[cfg(verus_keep_ghost)] actor: &mut K,
    path: &[u8],
    parent: &File,
    name: &[u8],
    mode: RenameMode,
) -> Result<(), PublicationError<Error>> {
    let seen = with_actor!(actor, check_name(parent, name));
    proof_decl! { let ghost checked = *actor; }
    authorize_destination(mode, seen)?;
    let rename = with_actor!(
        actor,
        rename_file(path, parent, name, matches!(mode, RenameMode::Create))
    );
    proof_decl! { let ghost moved = *actor; }
    proof! {
        stable_chain(old(actor),&checked,actor);
        assert(renamed(&checked,&moved,path@,*parent,name@,mode,rename));
    }
    if let Err(error) = rename {
        return Err(PublicationUnknown(error));
    }
    let sync = with_actor!(actor, sync_file(parent));
    proof! { stable_chain(old(actor),&moved,actor); }
    match sync {
        Ok(()) => Ok(()),
        Err(error) => Err(PublishedDurabilityUnknown(error)),
    }
}
