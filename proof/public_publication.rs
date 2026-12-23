//! The public result and retained owner use the reservation and publication laws.

use crate::native_artifact::Error;
use crate::publication::{
    PublicationError, PublicationOperation, PublicationPath, PublicationReport, PublishOutcome,
    StagingCleanup, UnpublishedCause,
};
use crate::{
    inheritance::{HookTarget, captured_bindings},
    installed_tempdir::{Retired, cleanup_enabled, close_stage, owner_path},
    native_commit::{self, Call as NativeCall, Reply as NativeReply},
    native_direct_output::PathIo,
    native_directory::{Physical, descriptors},
    native_mkdir,
    native_path_status::History as StatusHistory,
    native_pipes::Command,
    native_reservation::{
        self, CleanupScope, Create, NativeCleanup, TempDir, cleaned, cleanup_result,
        cleanup_retains, reserve_native, reserved, reserved_owner,
    },
    producer,
    public_files::{Cwd, CwdKernel, cwd_effect},
    publication, reservation,
    scratch_lease::CoordinateScope,
};
use crate::{native_fcntl::Target, native_publication_io::Editor, publication_commit::published};
use vstd::{prelude::*, std_specs::option::OptionAdditionalFns};

verus! {

type Reserved<P> = reservation::Reserved<P,TempDir>;

pub(super) type RunResult<E,W=E> = PublicationReport<PublishOutcome<producer::Report<W>>,E>;

type Retirement<I> = (I,Result<(),Error>,Ghost<NativeCleanup<I>>);

// Interpret the one returning removal observation in the installed timeline.
// Its local namespace is selected after any preceding caller effects.
pub(super) trait CleanupView: CleanupScope {
    fn observe_cleanup(&mut self,target:crate::native_fcntl::Target,retired:Tracked<Retired>)
        -> (r:Ghost<NativeCleanup<Self>>)
        ensures r@.removal == retired@.observation(),
            cleaned(old(self),final(self),target,r@.removal.path,r@);
}

fn close_native<I:CleanupView>(
    directory:TempDir, mut actor:I, target:crate::native_fcntl::Target,
) -> (r:Retirement<I>)
    requires !owner_path(&directory).contains(0u8),
    ensures cleaned(&actor,&r.0,target,owner_path(&directory),r.2@),
        native_commit::retains(&actor,&r.0), r.0.slots() == actor.slots(),
        r.1 == cleanup_result(r.2@),
{
    let ghost before = actor;
    let mut retired = Tracked(None);
    let reply = close_stage(directory,&mut retired);
    let tracked removal = retired.get().tracked_unwrap();
    let receipt = actor.observe_cleanup(target,Tracked(removal));
    proof { cleanup_retains(&before,&actor,target,removal.observation().path,receipt@); }
    let reply = match reply { Ok(()) => Ok(()), Err(error) => Err(Error::Cleanup(Ghost(error))) };
    (actor,reply,receipt)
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

pub(super) type EnteredStage<I,P,C> = (Reserved<P>,C,I,Target);
pub(super) type CompletedStage<I,C> = (I,Option<C>,I,NativeCleanup<I>);

#[verifier::prophetic]
spec fn attempted<I:PathIo+CleanupScope,P:PublicationPath,C:Editor<Io=I>>(
    start:&I,end:&I,target:Target,reserved:Reserved<P>,editor:C,out:Result<(),PublicationError<Error>>,
    evidence:CompletedStage<I,C>,
) -> bool {
    let (closed,unused,at,removal)=evidence;
    &&& published(start,&closed,reserved.staged.path_value().bytes(),reserved.staged.destination(),reserved.mode,editor,out)
    &&& unused == crate::publication_commit::unused(editor,out)
    &&& match unused { Some(edit) => edit.retired(&closed,&at,None), None => at==closed }
    &&& native_commit::retains(&closed,&at) && native_commit::retains(&at,end) && native_commit::retains(&closed,end)
    &&& cleaned(&at,end,target,owner_path(&reserved._directory),removal)
    &&& end.slots()==at.slots()
}

impl<P:PublicationPath> reservation::Reserved<P,TempDir> {
    fn publish_native<I:PathIo+CleanupView,C:Editor<Io=I>>(
        self, mut actor:I, target:Target, edit:C,
    ) -> (r:(PublicationReport<(),Error>,I,Ghost<CompletedStage<I,C>>))
        requires cleanup_enabled(&self._directory), !owner_path(&self._directory).contains(0u8),
            target.abi()==crate::installed_open::abi(),
        ensures attempted(&actor,&r.1,target,self,edit,r.0.outcome,r.2@),
            r.0.cleanup==StagingCleanup::Attempted(cleanup_result(r.2@.3)),
            native_commit::retains(&actor,&r.1),
            edited(&r.1,edit,editor_result(r.0.outcome)),
    {
        let ghost start = actor;
        let (outcome,unused) = publication::publish(&mut actor,&self.staged,self.mode,edit);
        let ghost closed = actor;
        if let Some(unused) = unused {
            unused.discard(&mut actor,None);
        }
        let ghost at = actor;
        let (actor,reply,receipt) = close_native(self._directory,actor,target);
        proof {
            native_commit::retain(&closed,&at,&actor);
            native_commit::retain(&start,&closed,&actor);
            crate::publication_commit::archive(&closed,&actor,edit,editor_result(outcome));
        }
        (publication::remove_attempt(outcome,reply),actor,Ghost((closed,unused,at,receipt@)))
    }
}

#[verifier::prophetic]
pub(super) closed spec fn staged_completion<I:PathIo+CleanupScope,P:PublicationPath,C:Editor<Io=I>,W>(
    report:producer::Report<W>,stage:&EnteredStage<I,P,C>,
    result:RunResult<Error,W>,after:&I,evidence:CompletedStage<I,C>,
) -> bool {
    let (reserved,edit,actor,target) = *stage;
    let (closed,unused,between,removal) = evidence;
    &&& native_commit::retains(&actor,after)
    &&& result.cleanup==StagingCleanup::Attempted(cleanup_result(removal))
    &&& reservation::after_supervision(reserved,edit,report,&actor,&closed,result.outcome)
    &&& if report.authorized() {
        attempted(&actor,after,target,reserved,edit,match result.outcome {Err(e)=>Err(e), _=>Ok(())},evidence)
    } else {
        &&& unused==Some(edit)
        &&& cleaned(&actor,&between,target,owner_path(&reserved._directory),removal)
        &&& edit.retired(&between,after,None)
    }
}

pub(super) fn finish_observed_stage<I:PathIo+CleanupView,P:PublicationPath,C:Editor<Io=I>,W>(
    report:producer::Report<W>, stage:EnteredStage<I,P,C>,
) -> (r:(RunResult<Error,W>,I,Ghost<CompletedStage<I,C>>))
    requires stage.3.abi()==crate::installed_open::abi(),
        cleanup_enabled(&stage.0._directory), !owner_path(&stage.0._directory).contains(0u8),
    ensures staged_completion(report,&stage,r.0,&r.1,r.2@),
        edited(&r.1,stage.1,reported_edit(r.0)), native_commit::retains(&stage.2,&r.1),
{
    let (reserved,edit,actor,target) = stage;
    if report.authorizes_edit() {
        drop(report);
        let (written,actor,receipt) = reserved.publish_native(actor,target,edit);
        let PublicationReport { outcome:published, cleanup } = written;
        proof { if let Ok(value) = published { assert(value == ()); } }
        let result = PublicationReport { outcome: publication::reported(published), cleanup };
        (result,actor,receipt)
    } else {
        let (mut actor,reply,removal) = close_native(reserved._directory,actor,target);
        let ghost removed = actor;
        edit.discard(&mut actor,None);
        proof { native_commit::retain(&stage.2,&removed,&actor); }
        let result = publication::remove_attempt(Ok(PublishOutcome::ProducerReturned(report)),reply);
        (result,actor,Ghost((stage.2,Some(edit),removed,removal@)))
    }
}

spec fn rejected_builder<I:CleanupScope,W>(
    before:&I,after:&I,target:crate::native_fcntl::Target,path:Seq<u8>,error:Error,
    report:RunResult<Error,W>,receipt:NativeCleanup<I>,
) -> bool {
    &&& report.outcome == Err(PublicationError::NotPublished(UnpublishedCause::Io(
        PublicationOperation::BuildProducerCommand,error)))
    &&& cleaned(before,after,target,path,receipt)
    &&& report.cleanup == StagingCleanup::Attempted(cleanup_result(receipt))
}

fn reject_builder<I:CleanupView,P:PublicationPath,W>(
    actor:I, target:crate::native_fcntl::Target, pending:Reserved<P>, e:Error,
) -> (r:(RunResult<Error,W>,I,Ghost<NativeCleanup<I>>))
    requires cleanup_enabled(&pending._directory), !owner_path(&pending._directory).contains(0u8),
    ensures rejected_builder(&actor,&r.1,target,owner_path(&pending._directory),e,r.0,r.2@),
{
    use crate::publication::PublicationOperation::BuildProducerCommand;
    let (actor,reply,receipt) = close_native(pending._directory,actor,target);
    let result = publication::remove_attempt(publication::io(BuildProducerCommand,Err(e)),reply);
    (result,actor,receipt)
}

pub(super) closed spec fn builder_returned<M:Create+StatusHistory>(before:&M,after:&M,staged:Seq<u8>,built:bool) -> bool {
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

fn build<M:BuilderWorld,B:FnOnce(&Vec<u8>)->Result<Command,Error>>(
    actor:&mut M,command:B,staged:&Vec<u8>,
) -> (r:Result<Command,Error>)
    requires command.requires((staged,)),
    ensures command.ensures((staged,),r),
        builder_returned(old(actor),final(actor),staged@,r is Ok),
        r matches Ok(command) ==> command_bindings(final(actor),&command),
{
    let reply = command(staged);
    actor.observe_builder_return(staged.as_slice(),&reply);
    reply
}

pub(super) enum Rejected<M,B> {
    Reservation(B),
    Builder(Ghost<NativeCleanup<M>>),
}

pub(super) type Built<M,B,W> = Result<(reservation::Reserved<Vec<u8>,TempDir>,Command),
    (RunResult<Error,W>,Rejected<M,B>)>;

pub(super) closed spec fn staged_for<K:CwdKernel,S:PathIo,M:BuilderWorld>(
    input:Seq<u8>,target:crate::native_fcntl::Target,cwd:&Cwd<K>,stat:&S,actor:&M,
    view:reservation::Reserved<Vec<u8>,TempDir>,
) -> bool {
    exists|origin:Seq<native_mkdir::Observation>|
        #[trigger] reserved(input,target,cwd.observations(),stat.history(),origin,Ok(view))
        && origin.is_prefix_of(actor.mkdirs())
}

spec fn after_builder<M:CleanupScope,B,W>(
    owner:reservation::Reserved<Vec<u8>,TempDir>, target:crate::native_fcntl::Target,
    at_return:&M, after:&M, reply:Result<Command,Error>, result:Built<M,B,W>,
) -> bool {
    &&& native_commit::retains(at_return,after)
    &&& match reply {
        Ok(command) => result matches Ok((view,built)) &&
            built == command && command_bindings(at_return,&built)
                && owner == view && *after == *at_return,
        Err(error) => result matches Err((report,Rejected::Builder(receipt))) &&
            rejected_builder(at_return,after,target,owner_path(&owner._directory),error,report,receipt@),
    }
}

#[verifier::prophetic]
spec fn prepared_builder<K,S,M,B,W>(
    input:Seq<u8>,target:crate::native_fcntl::Target,cwd:&Cwd<K>,stat:&S,command:B,
    prior:&M,actor:&M,result:Built<M,B,W>,
) -> bool
    where K:CwdKernel, S:PathIo, M:BuilderWorld<MkdirScope=CoordinateScope>+CleanupScope,
        B:FnOnce(&Vec<u8>)->Result<Command,Error>,
{
    exists|before:M,returned:M,owner:reservation::Reserved<Vec<u8>,TempDir>,reply:Result<Command,Error>|
        #![trigger after_builder(owner,target,&returned,actor,reply,result),
            builder_returned(&before,&returned,owner.staged.path_value()@,reply is Ok)]
        reserved(input,target,cwd.observations(),stat.history(),before.mkdirs(),Ok(owner))
            && native_commit::unchanged_history(prior,&before)
            && builder_returned(&before,&returned,owner.staged.path_value()@,reply is Ok)
            && command.ensures((owner.staged.path_value(),),reply)
            && after_builder(owner,target,&returned,actor,reply,result)
}

#[verifier::prophetic]
pub(super) closed spec fn builder_domain<K,S,M,B>(
    input:Seq<u8>,target:crate::native_fcntl::Target,command:B,
) -> bool
    where K:CwdKernel, S:PathIo, M:BuilderWorld,
        B:FnOnce(&Vec<u8>)->Result<Command,Error>,
{
    forall|c:Cwd<K>,s:S,before:M,owner:reservation::Reserved<Vec<u8>,TempDir>|
        #[trigger] reserved(input,target,c.observations(),s.history(),before.mkdirs(),Ok(owner))
        ==> command.requires((owner.staged.path_value(),))
}

#[verifier::prophetic]
pub(super) closed spec fn preparation_returned<K,S,M,B,W>(
    input:Seq<u8>,target:crate::native_fcntl::Target,cwd:&Cwd<K>,stat:&S,command:B,
    prior:&M,actor:&M,result:Built<M,B,W>,
) -> bool
    where K:CwdKernel, S:PathIo, M:BuilderWorld<MkdirScope=CoordinateScope>+CleanupScope,
        B:FnOnce(&Vec<u8>)->Result<Command,Error>,
{
    match result {
        Err((report,Rejected::Reservation(unused))) => {
            &&& native_commit::unchanged_history(prior,actor)
            &&& unused == command && report.cleanup == StagingCleanup::NoOwner
            &&& report.outcome matches Err(error) && reserved(input,target,
                cwd.observations(),stat.history(),actor.mkdirs(),Err(error))
        },
        _ => prepared_builder(input,target,cwd,stat,command,prior,actor,result),
    }
}

pub(super) fn reserve_and_build<K,S,M,B,W>(
    cwd:Cwd<K>, stat:S, actor:M, target:crate::native_fcntl::Target, input:&[u8], command:B,
) -> (r:(M,Built<M,B,W>,Cwd<K>,S))
    where K:CwdKernel, S:PathIo, M:BuilderWorld<MkdirScope=CoordinateScope>+CleanupView,
        B:FnOnce(&Vec<u8>)->Result<Command,Error>,
    requires cwd.unused(), cwd.observations().len() == 0, stat.history().len() == 0, actor.mkdirs().len() == 0,
        target == K::libc(), target == actor.native_target(), target.abi() == crate::installed_open::abi(),
        builder_domain::<K,S,M,B>(input@,target,command),
    ensures preparation_returned(input@,target,&r.2,&r.3,command,&actor,&r.0,r.1),
        r.1 matches Err((report,_)) ==> reported_edit(report) is None,
        native_commit::retains(&actor,&r.0),
        r.1 matches Ok((view,built)) ==> command_bindings(&r.0,&built)
            && cleanup_enabled(&view._directory) && !owner_path(&view._directory).contains(0u8)
            && staged_for(input@,target,&r.2,&r.3,&r.0,view),
        cwd_effect(cwd,r.2), r.2.first_capture(),
{
    use crate::native_reservation as native;
    let abi = target.architecture();
    let ghost prior = actor;
    let ghost previous_cwd = cwd;
    let (cwd,stat,mut actor,sampled) = reserve_native(cwd,stat,actor,abi,input);
    let mkdir = &mut actor;
    proof { Cwd::<K>::first_effect(previous_cwd,cwd); }
    let (actor,result) = match sampled {
        Ok(reserved) => {
            let ghost before = *mkdir;
            let reply = build(mkdir,command,reserved.staged.path());
            let ghost returned = *mkdir;
            let ghost owner = reserved;
            let ghost answer = reply;
            proof { reserved_owner(input@,target,cwd.observations(),stat.history(),before.mkdirs(),owner); }
            let (actor,result) = match reply {
                Ok(command) => (actor,Ok((reserved,command))),
                Err(error) => {
                    let (report,actor,receipt) = reject_builder(actor,target,reserved,error);
                    proof { cleanup_retains(&returned,&actor,target,owner_path(&owner._directory),receipt@); }
                    (actor,Err((report,Rejected::Builder(receipt))))
                },
            };
            let ghost provenance = result;
            proof {
                assert(native::reserved(input@,target,cwd.observations(),stat.history(),before.mkdirs(),Ok(owner)));
                assert(builder_returned(&before,&returned,owner.staged.path_value()@,answer is Ok));
                assert(command.ensures((owner.staged.path_value(),),answer));
                assert(after_builder(owner,target,&returned,&actor,answer,result));
                assert(prepared_builder(input@,target,&cwd,&stat,command,&prior,&actor,result));
                native_commit::retain(&prior,&before,&returned);
                native_commit::retain(&prior,&returned,&actor);
                if let Ok((view,_)) = provenance {
                    assert(staged_for(input@,target,&cwd,&stat,&actor,view));
                }
            }
            (actor,result)
        },
        Err(e) => {
            let report = publication::unreserved(e);
            (actor,Err((report,Rejected::Reservation(command))))
        },
    };
    (actor,result,cwd,stat)
}

}
