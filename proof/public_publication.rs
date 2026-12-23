//! The public result and retained owner use the reservation and publication laws.

use crate::native_artifact::Error;
use crate::publication::{
    PublicationError, PublicationOperation, PublicationReport, PublishOutcome, StagingCleanup,
    UnpublishedCause,
};
use crate::std_path::spelling;
use crate::{
    command_drop,
    inheritance::captured_bindings,
    installed_tempdir::{Retired, cleanup_enabled, close_stage, owner_path},
    native_child,
    native_commit::{self, Call as NativeCall, Reply as NativeReply},
    native_direct_output::PathIo,
    native_directory::{Physical, descriptors},
    native_path_status::History as StatusHistory,
    native_pipes::Command,
    native_pipes::native_parent::{ForkTimeline, ParentRelease},
    native_reservation::{
        CleanupScope, Create, NativeCleanup, TempDir, cleaned, cleanup_result, cleanup_retains,
        reserved,
    },
    native_signals::LinuxSignalIo as Signals,
    native_wait::Error as WaitError,
    producer,
    public_files::{Cwd, CwdKernel},
    reservation::Reserved,
    scratch_lease::CoordinateScope,
};
use crate::{native_fcntl::Target, native_publication_io::Editor, publication_commit::published};
use std::path::Path;
use vstd::{prelude::*, std_specs::option::OptionAdditionalFns};

verus! {

pub(super) type RunResult<E,W=E> = PublicationReport<PublishOutcome<producer::Report<W>>,E>;

// Interpret the one returning removal observation in the installed timeline.
// Its local namespace is selected after any preceding caller effects.
pub(super) trait CleanupView: CleanupScope {
    fn observe_cleanup(&mut self,target:crate::native_fcntl::Target,retired:Tracked<Retired>)
        -> (r:Ghost<NativeCleanup<Self>>)
        ensures r@.removal == retired@.observation(),
            cleaned(old(self),final(self),target,r@.removal.path,r@);
}

pub(super) fn close<I:CleanupView>(
    actor:&mut I,target:Target,evidence:&mut Ghost<NativeCleanup<I>>,directory:TempDir,
) -> (r:Result<(),Error>)
    requires !owner_path(&directory).contains(0u8),
    ensures cleaned(old(actor),final(actor),target,owner_path(&directory),final(evidence)@),
        native_commit::retains(old(actor),final(actor)), final(actor).slots() == old(actor).slots(),
        r == cleanup_result(final(evidence)@),
{
    let mut retired = Tracked(None);
    let reply = close_stage(directory,&mut retired);
    let tracked removal = retired.get().tracked_unwrap();
    *evidence = actor.observe_cleanup(target,Tracked(removal));
    proof { cleanup_retains(old(actor),actor,target,removal.observation().path,evidence@); }
    match reply { Ok(()) => Ok(()), Err(error) => Err(Error::Cleanup(Ghost(error))) }
}

// Once publication starts, the caller can recover whether the editor
// returned, including when a later rename or sync was not acknowledged.
pub(super) open spec fn editor_result<E>(outcome:Result<(),PublicationError<E>>)
    -> Option<Result<(),E>> {
    match outcome {
        Err(PublicationError::NotPublished(UnpublishedCause::InvalidStaged)) => None,
        Err(PublicationError::NotPublished(UnpublishedCause::Io(stage,e))) => match stage {
            PublicationOperation::ResolveDestination | PublicationOperation::InspectDestination
                | PublicationOperation::CreateStagingDirectory | PublicationOperation::BuildProducerCommand
                | PublicationOperation::OpenStagedFile | PublicationOperation::InspectStagedFile
                | PublicationOperation::PrepareArtifact => None,
            PublicationOperation::EditArtifact => Some(Err(e)),
            _ => Some(Ok(())),
        },
        _ => Some(Ok(())),
    }
}

// NoOwner distinguishes a preflight rejection from a similar recheck
// failure after editing. The success of cleanup is immaterial.
pub(super) open spec fn reported_edit<E,W>(report:RunResult<E,W>)->Option<Result<(),E>> {
    if report.cleanup is NoOwner { None } else { match report.outcome {
        Ok(PublishOutcome::ProducerReturned(_)) => None,
        Ok(PublishOutcome::PublishedDurably) => Some(Ok(())),
        Err(e) => editor_result(Err(e)),
    }}
}

#[verifier::prophetic]
pub(super) open spec fn edited<C:Editor>(end:&C::Io,editor:C,reply:Option<Result<(),Error>>) -> bool {
    reply matches Some(r) ==> exists|file:native_commit::File,v:crate::file_identity::Version|
        #[trigger] crate::native_publication_io::invocation(end,editor,file,v,r)
}

pub(super) type CompletedStage<I,C> = (I,Option<C>,I,NativeCleanup<I>);

#[verifier::prophetic]
pub(super) open spec fn attempted<I:PathIo+CleanupScope,C:Editor<Io=I>>(
    start:&I,end:&I,target:Target,reserved:Reserved,editor:C,out:Result<(),PublicationError<Error>>,
    evidence:CompletedStage<I,C>,
) -> bool {
    let (closed,unused,at,removal)=evidence;
    &&& published(start,&closed,reserved.staged.path_bytes(),reserved.staged.destination(),reserved.mode,editor,out)
    &&& unused == crate::publication_commit::unused(editor,out)
    &&& match unused { Some(edit) => edit.retired(&closed,&at,None), None => at==closed }
    &&& native_commit::retains(&closed,&at) && native_commit::retains(&at,end) && native_commit::retains(&closed,end)
    &&& cleaned(&at,end,target,owner_path(&reserved.directory),removal)
    &&& end.slots()==at.slots()
}

pub(super) open spec fn builder_returned<M:Create+StatusHistory>(before:&M,after:&M,staged:Seq<u8>,built:bool) -> bool {
    &&& after.history() == before.history().push((
        NativeCall::BuilderReturned(staged,built),NativeReply::Done))
    &&& native_commit::retains(before,after)
    &&& before.mkdirs().is_prefix_of(after.mkdirs())
    &&& before.status_history().is_prefix_of(after.status_history())
    &&& after.native_target() == before.native_target()
}

pub(super) trait BuilderWorld: Create + StatusHistory {
    // Observe this process at the actual caller invocation's return.
    fn observe_builder_return(&mut self,staged:&[u8],reply:&Result<Command,Error>)
        ensures builder_returned(old(self),final(self),staged@,*reply is Ok),
            *reply matches Ok(command) ==> command_bindings(final(self),&command);

    // The compiler check fixes the place of this caller destructor.
    fn drop_unused_builder<B>(&mut self,builder:B)
        ensures unused_builder_dropped(old(self),final(self));
}

pub(super) open spec fn unused_builder_dropped<M:native_commit::Observations + ?Sized>(
    before:&M,after:&M,
) -> bool {
    &&& after.history() == before.history().push((NativeCall::UnusedBuilderDropped,NativeReply::Done))
    &&& native_commit::retains(before,after)
}

pub(super) open spec fn command_bindings<M:native_commit::Observations + ?Sized>(at_return:&M,command:&Command) -> bool {
    captured_bindings(command.captures(),descriptors(native_commit::current_slots(at_return)))
}

#[verifier::prophetic]
pub(super) open spec fn builder_domain<K,S,M,B>(
    input:Seq<u8>,target:crate::native_fcntl::Target,command:B,
) -> bool
    where K:CwdKernel, S:PathIo, M:BuilderWorld,
        B:FnOnce(&Path)->Result<Command,Error>,
{
    forall|c:Cwd<K>,s:S,before:M,owner:Reserved,path:&Path|
        #[trigger] reserved(input,target,c.observations(),s.history(),before.mkdirs(),Ok(owner))
        && #[trigger] spelling(path) == owner.staged.path_bytes() ==> command.requires((path,))
}

pub(super) trait StagedEditor: Editor<Io:CleanupView> {}
impl<I: PathIo+CleanupView,C:Editor<Io=I>> StagedEditor for C {}

pub(super) trait ProducerEditor: Editor<Io:CleanupView+ForkTimeline+command_drop::Runtime+BuilderWorld<MkdirScope=CoordinateScope>> {}
impl<I:PathIo+CleanupView+ForkTimeline+command_drop::Runtime+BuilderWorld<MkdirScope=CoordinateScope>,C:Editor<Io=I>> ProducerEditor for C {}

pub(super) type Caller<C,const MUSL:bool> = Signals<<<C as Editor>::Io as ForkTimeline>::Child,MUSL>;

// The intervals end at the reserve reply, the builder reply, command retirement
// and final cleanup. There is no builder or command on an earlier refusal.
pub(super) enum Attempt<I,S,C> {
    Unreserved(I,I),
    Unbuilt(I,Reserved,I,Error,I,NativeCleanup<I>),
    Ran(I,Reserved,I,Command,producer::Report<WaitError>,ParentRelease<S,I>,I,CompletedStage<I,C>),
}

#[verifier::prophetic]
pub(super) open spec fn built<D:CwdKernel,F:PathIo,K:BuilderWorld,B:FnOnce(&Path)->Result<Command,Error>>(
    input:Seq<u8>,target:Target,cwd:&Cwd<D>,stat:&F,build:B,prior:&K,ready:&K,owner:Reserved,returned:&K,reply:Result<Command,Error>,
) -> bool {
    &&& reserved(input,target,cwd.observations(),stat.history(),ready.mkdirs(),Ok(owner))
    &&& native_commit::unchanged_history(prior,ready)
    &&& exists|p:&Path| #[trigger] spelling(p) == owner.staged.path_bytes() && build.ensures((p,),reply)
    &&& builder_returned(ready,returned,owner.staged.path_bytes(),reply is Ok)
    &&& native_commit::retains(prior,returned)
}

#[verifier::prophetic]
#[verifier::opaque]
pub(super) open spec fn produced<K,D,F,S,B,C,const MUSL:bool>(
    input:Seq<u8>,target:Target,cwd:&Cwd<D>,stat:&F,build:B,editor:C,prior:&K,
    caller:&Signals<S,MUSL>,signals:&Signals<S,MUSL>,result:RunResult<Error,WaitError>,
    receipt:(K,Attempt<K,Signals<S,MUSL>,C>),
) -> bool
    where K:ForkTimeline<Child=S>+command_drop::Runtime+PathIo+CleanupView+BuilderWorld<MkdirScope=CoordinateScope>,
        D:CwdKernel,F:PathIo,S:native_child::Kernel,C:Editor<Io=K>,B:FnOnce(&Path)->Result<Command,Error>,
{
    let (after,attempt) = receipt;
    &&& native_commit::retains(prior,&after)
    &&& edited(&after,editor,reported_edit(result))
    &&& match attempt {
        Attempt::Unreserved(ready,discarded) => {
            &&& *signals == *caller && result.cleanup == StagingCleanup::NoOwner
            &&& result.outcome matches Err(e) && reserved(input,target,cwd.observations(),stat.history(),ready.mkdirs(),Err(e))
            &&& native_commit::unchanged_history(prior,&ready)
            &&& editor.retired(&ready,&discarded,None) && native_commit::retains(&ready,&discarded)
            &&& unused_builder_dropped(&discarded,&after)
            &&& native_commit::retains(&ready,&after)
        },
        Attempt::Unbuilt(ready,owner,returned,error,removed,cleanup) => {
            &&& built(input,target,cwd,stat,build,prior,&ready,owner,&returned,Err(error))
            &&& *signals == *caller
            &&& result.outcome == Err(PublicationError::NotPublished(UnpublishedCause::Io(
                PublicationOperation::BuildProducerCommand,error)))
            &&& cleaned(&returned,&removed,target,owner_path(&owner.directory),cleanup)
            &&& result.cleanup == StagingCleanup::Attempted(cleanup_result(cleanup))
            &&& editor.retired(&removed,&after,None) && native_commit::retains(&removed,&after)
            &&& native_commit::retains(prior,&removed)
        },
        Attempt::Ran(ready,owner,returned,command,report,release,scope,finished) => {
            let (closed,unused,between,cleanup) = finished;
            &&& built(input,target,cwd,stat,build,prior,&ready,owner,&returned,Ok(command))
            &&& command_bindings(&returned,&command)
            &&& release.returned(&returned,&command,None,caller,report,&scope)
            &&& *signals == release.restored && release.diagnostic is None && release.supervised == release.retiring
            &&& !(release.stage is LeaseFailed)
            &&& scope.table() == descriptors(native_commit::current_slots(&scope))
            &&& native_commit::retains(&returned,&after) && native_commit::retains(&scope,&after)
            &&& native_commit::retains(&release.retiring,&after)
            &&& result.cleanup == StagingCleanup::Attempted(cleanup_result(cleanup))
            &&& if report.authorized() {
                &&& crate::reaped_status(release.stage,&release.restored,report,crate::child::WaitStatus(0))
                &&& report.result() == Ok(crate::child::Outcome::Exited(crate::child::WaitStatus(0)))
                &&& !(result.outcome matches Ok(PublishOutcome::ProducerReturned(_)))
                &&& attempted(&scope,&after,target,owner,editor,match result.outcome {Err(e)=>Err(e), _=>Ok(())},finished)
            } else {
                &&& scope == closed && unused == Some(editor)
                &&& result.outcome == Ok(PublishOutcome::ProducerReturned(report))
                &&& cleaned(&scope,&between,target,owner_path(&owner.directory),cleanup)
                &&& editor.retired(&between,&after,None)
            }
        },
    }
}

}
