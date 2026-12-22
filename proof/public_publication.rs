//! The public result and retained owner use the reservation and publication laws.

use crate::native_artifact::Error;
use crate::native_publication_io::{Editor, Native};
use crate::publication::{
    Publication, PublicationError, PublicationOperation, PublicationPath, PublicationReport,
    PublishOutcome, StagingCleanup, UnpublishedCause,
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
pub(super) open spec fn edited<P:PublicationPath,C:Editor>(
    archive:&C::Io,log:Seq<publication::Event<P,std::fs::File,C,Error>>,editor:C,answer:Option<Result<(),Error>>,
)->bool {
    &&& answer matches Some(value) ==> log.len()>2 &&
        (log[2] matches publication::Event::Edit(file,size,c,Ok(r)) && c==editor && r==value &&
            (log[1] matches publication::Event::Stat(f,Ok(entry)) && f==file && entry.version.size==size &&
                crate::native_publication_io::invocation(archive,c,crate::native_publication_io::key(&file),entry.version,r)))
    &&& forall|i:int| 0<=i<log.len() ==>
        (#[trigger] log[i] matches publication::Event::Edit(_,_,c,Ok(r)) ==> i==2 && c==editor && answer==Some(r))
}

#[verifier::spinoff_prover]
proof fn stage_edit<I:PathIo,P:PublicationPath,C:Editor<Io=I>>(
    archive:&I,fs:&Native<I,P,C>,pending:Reserved<P>,editor:C,result:Result<(),PublicationError<Error>>,
)
    requires fs.retired(), publication::owner_operands(fs.events()),
        native_commit::retains(&fs.actor(),archive), publication::finished(fs.events(),*pending.staged.path_value(),pending.staged.destination(),pending.mode,editor,result),
    ensures edited(archive,fs.events(),editor,editor_result(result)),
{
    let log=fs.events();
    let last=log.len()-1;
    let entry=log[1]->Stat_1->Ok_0;
    let mode=pending.mode;
    assert(publication::terminal(log[last],entry,last,mode)==Some(result));
    if log.len()>2 {
        assert(publication::terminal(log[2],entry,2,mode)==if last==2 { Some(result) } else { None });
        fs.editor_at(archive);
        if let publication::Event::Edit(_,_,_,Ok(Ok(value)))=log[2] { assert(value==()); }
    }
}

spec fn dropped_stage_editor<I:PathIo,P:PublicationPath,C:Editor<Io=I>>(
    closed:&Native<I,P,C>, editor:C, after:&I,
) -> bool {
    match publication::unused_editor(closed.events(),editor) {
        Some(unused) => unused.retired(&closed.actor(),after,None),
        None => *after == closed.actor(),
    }
}

impl<P:PublicationPath> reservation::Reserved<P,TempDir> {
    fn publish_native<I:PathIo+CleanupView,C:Editor<Io=I>>(
        self, mut native:Native<I,P,C>, edit:C,
    ) -> (r:(PublicationReport<(),Error>,I,Ghost<CompletedStage<I,P,C>>))
        requires native.events().len() == 0, native.active(), cleanup_enabled(&self._directory),
            !owner_path(&self._directory).contains(0u8),
            native.scope() == Native::<I,P,C>::start_scope(&native.actor(),native.libc_target()),
        ensures ({
            let (closed, before_cleanup, cleanup) = r.2@;
            &&& publication::finished(closed.events(),*self.staged.path_value(),self.staged.destination(),self.mode,edit,r.0.outcome)
            &&& edited(&r.1,closed.events(),edit,editor_result(r.0.outcome))
            &&& publication::owner_operands(closed.events()) && closed.retired()
            &&& closed.publication_descriptors() && closed.native_receipts()
            &&& closed.native_commit(*self.staged.path_value(),self.staged.destination(),self.mode)
            &&& dropped_stage_editor(&closed,edit,&before_cleanup)
            &&& cleaned(&before_cleanup,&r.1,closed.libc_target(),owner_path(&self._directory),cleanup)
            &&& r.1.slots() == before_cleanup.slots()
            &&& closed.archived_on(&r.1)
            &&& native_commit::retains(&native.actor(),&r.1)
            &&& closed.scope() == native.scope() && closed.libc_target() == native.libc_target()
            &&& r.0.cleanup == StagingCleanup::Attempted(cleanup_result(cleanup))
        }),
    {
        let ghost started = native;
        let fs = &mut native;
        let (outcome,unused) = self.publish(fs,edit);
        proof {
            fs.prove_native_receipts();
            use_type_invariant(&self.staged);
            fs.prove_native_commit(&self.staged,self.mode);
            fs.prove_publication_descriptors();
        }
        let ghost closed = native;
        let (mut before_cleanup,target) = native.into_actor();
        if let Some(unused) = unused {
            unused.discard(&mut before_cleanup,None);
        }
        let ghost after_editor = before_cleanup;
        let (actor,reply,receipt) = close_native(self._directory,before_cleanup,target);
        let r = (publication::remove_attempt(outcome,reply),actor,Ghost((closed,after_editor,receipt@)));
        proof {
            native_commit::retain(&closed.actor(),&after_editor,&r.1);
            stage_edit(&r.1,&closed,self,edit,outcome);
            closed.archive(&r.1);
            closed.scope_target();
            started.scope_target();
            closed.retains_start(&started.actor(),target);
            native_commit::retain(&started.actor(),&closed.actor(),&r.1);
        }
        r
    }
}

pub(super) type EnteredStage<I,P,C> = (reservation::Reserved<P,TempDir>,C,Native<I,P,C>);
pub(super) type CompletedStage<I,P,C> = (Native<I,P,C>,I,NativeCleanup<I>);

#[verifier::prophetic]
pub(super) closed spec fn staged_completion<I:PathIo+CleanupScope,P:PublicationPath,C:Editor<Io=I>,W>(
    report:producer::Report<W>, stage:&EnteredStage<I,P,C>,
    result:RunResult<Error,W>, after:&I, evidence:CompletedStage<I,P,C>,
) -> bool {
    let (reserved,edit,native) = *stage;
    let (closed, between, removal) = evidence;
    let path = owner_path(&reserved._directory);
    &&& closed.scope() == native.scope()
    &&& native_commit::retains(&native.actor(),after)
    &&& reservation::after_supervision(reserved,edit,report,closed.events(),result.outcome)
    &&& result.cleanup == StagingCleanup::Attempted(cleanup_result(removal))
    &&& if result.outcome matches Ok(PublishOutcome::ProducerReturned(_)) {
        &&& closed == native
        &&& cleaned(&closed.actor(),&between,native.libc_target(),path,removal)
        &&& edit.retired(&between,after,None)
    } else {
        &&& dropped_stage_editor(&closed,edit,&between)
        &&& cleaned(&between,after,native.libc_target(),path,removal)
        &&& closed.archived_on(after)
        &&& closed.retired() && closed.native_receipts()
        &&& publication::owner_operands(closed.events())
        &&& closed.native_commit(*reserved.staged.path_value(),reserved.staged.destination(),reserved.mode)
    }
}

pub(super) fn finish_observed_stage<I:PathIo+CleanupView,P:PublicationPath,C:Editor<Io=I>,W>(
    report:producer::Report<W>, stage:EnteredStage<I,P,C>,
) -> (r:(RunResult<Error,W>,I,Ghost<CompletedStage<I,P,C>>))
    requires stage.2.active(), stage.2.events().len() == 0,
        stage.2.scope() == Native::<I,P,C>::start_scope(&stage.2.actor(),stage.2.libc_target()),
        cleanup_enabled(&stage.0._directory), !owner_path(&stage.0._directory).contains(0u8),
    ensures staged_completion(report,&stage,r.0,&r.1,r.2@),
        edited(&r.1,r.2@.0.events(),stage.1,reported_edit(r.0)),
        native_commit::retains(&stage.2.actor(),&r.1),
{
    let (reserved,edit,native) = stage;
    if report.authorizes_edit() {
        drop(report);
        let (written,actor,receipt) = reserved.publish_native(native,edit);
        let PublicationReport { outcome:published, cleanup } = written;
        let result = PublicationReport { outcome: publication::reported(published), cleanup };
        (result,actor,receipt)
    } else {
        let (actor,target) = native.into_actor();
        let (mut actor,reply,removal) = close_native(reserved._directory,actor,target);
        let ghost removed = actor;
        edit.discard(&mut actor,None);
        proof { native_commit::retain(&stage.2.actor(),&removed,&actor); }
        let result = publication::remove_attempt(Ok(PublishOutcome::ProducerReturned(report)),reply);
        (result,actor,Ghost((stage.2,removed,removal@)))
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
