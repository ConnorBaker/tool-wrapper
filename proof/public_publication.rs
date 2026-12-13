//! The public result and retained owner use the reservation and publication laws.

use crate::native_artifact::Error;
use crate::native_publication_io::{
    Editor, Native, NativeIo, NativePath, OutputPath, output_paths, same_output_paths,
};
use crate::publication::{
    Publication, PublicationError, PublicationOperation, PublicationPath, PublicationReport,
    PublishOutcome, StagingCleanup, UnpublishedCause,
};
use crate::{
    completion,
    inheritance::{HookTarget, captured_bindings},
    native_commit::{self, Abi, Call as NativeCall, Reply as NativeReply},
    native_direct_output::PathIo,
    native_directory::{Physical, descriptors},
    native_mkdir,
    native_named_entry::CurrentRoot,
    native_path_status::History as StatusHistory,
    native_pipes::Command,
    native_reservation::{
        self, Create, NativeCleanup, TempDir, cleanup_result, reserve_native, reserved,
        reserved_binding, reserved_paths,
    },
    path_coordinates::{WorkingDirectory, cwd_effect},
    producer,
    public_files::{Cwd, CwdKernel},
    publication, reservation,
    scratch_lease::{
        Branch, CoordinateScope, admit_named_root, named_admitted,
        named_cleanup::{NamedRemoval, ready, retired},
        traversal_scope,
    },
};
use vstd::prelude::*;

macro_rules! pinned {
    ($name:literal) => {
        include!(concat!(env!("PUBLIC_PUBLICATION"), "/", $name))
    };
}

verus! {

struct Pending<P>(reservation::Reserved<P,TempDir>);

pub(super) type RunResult<E,W=E> = PublicationReport<PublishOutcome<producer::RunResult<W>>,E>;

type Retirement<I> = (I,Result<(),Error>,Ghost<NativeCleanup<I>>);

// The producer, the builder and the editor can each change the directory.
// Select a stable local view only at the attempt to remove this owner. The
// view is an observation, preserving the physical namespace and history.
pub(super) trait CleanupView: CurrentRoot {
    fn select_cleanup(&mut self,owner:&TempDir)
        requires !owner.disable_cleanup, !owner.path@.contains(0u8),
        ensures cleanup_scope(old(self),final(self),owner.path@);
}

pub(super) open spec fn cleanup_scope<I:CurrentRoot>(prior:&I,view:&I,path:Seq<u8>) -> bool {
    &&& view.represents_root(path)
    &&& native_commit::unchanged_history(prior,view)
    &&& view.status_history()==prior.status_history() && view.linked()==prior.linked()
    &&& view.metadata()==prior.metadata() && view.context().events==prior.context().events
    &&& view.events()==prior.events()
    &&& view.allocations()==prior.allocations()
    &&& view.frame().entries==prior.frame().entries && view.frame().unlinks==prior.frame().unlinks
    &&& view.frame().listing==prior.frame().listing
}

spec fn cleaned<I:CurrentRoot>(before:&I,after:&I,target:crate::native_fcntl::Target,
    path:Seq<u8>,attempt:NativeCleanup<I>) -> bool {
    exists|view:I| cleanup_scope(before,&view,path)
        && #[trigger] native_reservation::cleaned(&view,after,target,path,attempt)
}

proof fn cleanup_retains<I:CurrentRoot>(
    before:&I,after:&I,target:crate::native_fcntl::Target,path:Seq<u8>,attempt:NativeCleanup<I>,
)
    requires cleaned(before,after,target,path,attempt),
    ensures native_commit::retains(before,after),
{
    let view = choose|view:I| cleanup_scope(before,&view,path)
        && #[trigger] native_reservation::cleaned(&view,after,target,path,attempt);
    native_reservation::cleanup_retains(&view,after,target,path,attempt);
    native_commit::retain(before,&view,after);
}

fn close_native<I:CleanupView>(
    directory:TempDir, mut actor:I, target:crate::native_fcntl::Target,
) -> (r:Retirement<I>)
    requires !directory.disable_cleanup, !directory.path@.contains(0u8),
    ensures cleaned(&actor,&r.0,target,directory.path@,r.2@), r.0.slots() == actor.slots(),
        r.1 == cleanup_result(directory.path@,r.2@),
{
    proof { actor.slots_at_current_cut(); }
    actor.select_cleanup(&directory);
    proof { actor.slots_at_current_cut(); }
    pinned!("close.rs")
}

fn retire_native<I:CleanupView>(
    directory:TempDir, actor:I, target:crate::native_fcntl::Target,
) -> (r:Retirement<I>)
    requires !directory.disable_cleanup, !directory.path@.contains(0u8),
    ensures cleaned(&actor,&r.0,target,directory.path@,r.2@), r.0.slots() == actor.slots(),
        r.1 == cleanup_result(directory.path@,r.2@),
{
    pinned!("retire.rs")
}

fn new<K:CwdKernel,S:PathIo,M:Create<MkdirScope=CoordinateScope>+Branch>(
    cwd:&mut Cwd<K>,stat:&mut S,mkdir:&mut M,abi:Abi,destination:&[u8],
) -> (r:Result<Pending<Vec<u8>>,PublicationError<Error>>)
    requires old(cwd).unused(), old(cwd).observations().len() == 0, old(stat).history().len() == 0,
        old(mkdir).mkdirs().len() == 0,
        K::libc() == old(mkdir).native_target(), abi == old(mkdir).native_target().abi(),
    ensures reserved(destination@,old(mkdir).native_target(),final(cwd).observations(),
        final(stat).history(),final(mkdir).mkdirs(),match r {
        Ok(pending) => Ok(pending.0), Err(e) => Err(e),
    }),
        cwd_effect(*old(cwd),*final(cwd)), final(cwd).first_capture(),
        r is Ok ==> native_mkdir::at_latest(final(mkdir)),
        r matches Ok(pending) ==> (
            final(mkdir).mkdirs().last().local && traversal_scope(final(mkdir))
                ==> named_admitted(final(mkdir),pending.0._directory.path@)),
{
    let r = pinned!("new.rs");
    proof {
        Cwd::<K>::first_effect(*old(cwd),*cwd);
        if let Ok(pending) = &r {
            if mkdir.mkdirs().last().local && traversal_scope(mkdir) {
                reserved_binding(destination@,old(mkdir).native_target(),cwd.observations(),
                    stat.history(),mkdir,pending.0);
                let binding = mkdir.mkdirs().last().selected.unwrap();
                admit_named_root(mkdir,pending.0._directory.path@,binding);
            }
        }
    }
    r
}

impl<P> Pending<P> {
    fn path(&self) -> (r:&P)
        ensures *r == self.0.staged,
    {
        pinned!("path.rs")
    }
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

pub(super) open spec fn edited<P:NativePath,C:Editor>(
    archive:&C::Io,log:Seq<publication::Event<P,native_commit::File,C,Error>>,editor:C,answer:Option<Result<(),Error>>,
)->bool {
    &&& answer matches Some(value) ==> log.len()>2 &&
        (log[2] matches publication::Event::Edit(file,size,c,Ok(r)) && c==editor && r==value &&
            (log[1] matches publication::Event::Stat(f,Ok(entry)) && f==file && entry.version.size==size &&
                crate::native_publication_io::invocation(archive,c,file,entry.version,r)))
    &&& forall|i:int| 0<=i<log.len() ==>
        (#[trigger] log[i] matches publication::Event::Edit(_,_,c,Ok(r)) ==> i==2 && c==editor && answer==Some(r))
}

#[verifier::spinoff_prover]
proof fn stage_edit<I:NativeIo,P:NativePath,C:Editor<Io=I>>(
    archive:&I,fs:&Native<I,P,C>,pending:Pending<P>,editor:C,result:Result<(),PublicationError<Error>>,
)
    requires fs.native_receipts(), fs.publication_descriptors(), publication::owner_operands(fs.events()),
        native_commit::retains(&fs.actor(),archive), publication::finished(fs.events(),pending.0.staged,pending.0.destination,pending.0.mode,editor,result),
    ensures edited(archive,fs.events(),editor,editor_result(result)),
{
    let log=fs.events();
    if log.len()>2 {
        fs.editor_at(archive);
        if let publication::Event::Edit(_,_,_,Ok(Ok(value)))=log[2] { assert(value==()); }
    }
}

impl<P:NativePath> Pending<P> {
    fn publish_native<I:NativeIo+CleanupView,C:Editor<Io=I>>(
        self, mut native:Native<I,P,C>, edit:C,
    ) -> (r:(PublicationReport<(),Error>,I,Ghost<(Native<I,P,C>,NativeCleanup<I>)>))
        requires native.events().len() == 0, native.active(), !self.0._directory.disable_cleanup,
            !self.0._directory.path@.contains(0u8),
            native.scope() == Native::<I,P,C>::start_scope(&native.actor(),native.libc_target()),
        ensures ({
            let (closed, cleanup) = r.2@;
            &&& publication::finished(closed.events(),self.0.staged,self.0.destination,self.0.mode,edit,r.0.outcome)
            &&& edited(&r.1,closed.events(),edit,editor_result(r.0.outcome))
            &&& publication::commit_operands(closed.events(),self.0.staged,self.0.destination,self.0.mode)
            &&& publication::owner_operands(closed.events()) && closed.retired()
            &&& closed.publication_descriptors() && closed.native_receipts()
            &&& closed.native_commit(self.0.staged,self.0.destination,self.0.mode)
            &&& cleaned(&closed.actor(),&r.1,closed.libc_target(),self.0._directory.path@,cleanup)
            &&& r.1.slots() == closed.slot_at_retirement()
            &&& closed.archived_on(&r.1)
            &&& native_commit::retains(&native.actor(),&r.1)
            &&& closed.scope() == native.scope() && closed.libc_target() == native.libc_target()
            &&& r.0.cleanup == StagingCleanup::Attempted(cleanup_result(self.0._directory.path@,cleanup))
        }),
    {
        let ghost started = native;
        let fs = &mut native;
        let outcome = pinned!("publish.rs");
        proof {
            fs.prove_native_receipts();
            fs.prove_native_commit(self.0.staged,self.0.destination,self.0.mode);
            fs.prove_publication_descriptors();
            fs.retirement_slots();
        }
        let ghost closed = native;
        let (actor,target) = native.into_actor();
        let r = pinned!("publish-close.rs");
        proof {
            cleanup_retains(&closed.actor(),&r.1,target,self.0._directory.path@,r.2@.1);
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

fn drop_pending<P,L:NamedRemoval>(pending:Pending<P>,cleanup:&mut L)
    requires !pending.0._directory.disable_cleanup, ready(old(cleanup),pending.0._directory.path@),
    ensures retired(old(cleanup),final(cleanup),pending.0._directory.path@),
{
    pending.0._directory.drop(cleanup);
}

fn drop_pending_native<P,K:CleanupView>(pending:Pending<P>,mut actor:K,target:crate::native_fcntl::Target)
    -> (r:(K,Ghost<Option<NativeCleanup<K>>>))
    requires !pending.0._directory.disable_cleanup, !pending.0._directory.path@.contains(0u8),
    ensures r.1@ matches Some(attempt) && cleaned(&actor,&r.0,target,pending.0._directory.path@,attempt),
{
    actor.select_cleanup(&pending.0._directory);
    pending.0._directory.drop_native(actor,target)
}

// Rust calls the captured closure's own destructor when the callback was
// never used. Its effects belong to the caller.
pub(super) trait DiscardEditor: Editor {
    spec fn discarded(self,before:&Self::Io,after:&Self::Io) -> bool;
    fn drop_unused(self,io:Self::Io) -> (r:Self::Io)
        ensures self.discarded(&io,&r), native_commit::retains(&io,&r);
}

#[verifier::reject_recursive_types(I)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(C)]
struct Captured<I:NativeIo+CleanupView,P:NativePath,C:DiscardEditor<Io=I>> {
    pending: Pending<P>,
    edit: C,
    native: Native<I,P,C>,
}

impl<I:NativeIo+CleanupView,P:NativePath,C:DiscardEditor<Io=I>> Captured<I,P,C> {
    #[verifier::type_invariant]
    spec fn admitted(&self) -> bool {
        let owner = self.pending.0._directory;
        !owner.disable_cleanup && !owner.path@.contains(0u8)
    }
}

#[verifier::reject_recursive_types(I)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(C)]
struct StageRetirement<I:NativeIo+CleanupView,P:NativePath,C:DiscardEditor<Io=I>> {
    before: Ghost<Captured<I,P,C>>,
    stage: Ghost<(I,NativeCleanup<I>)>,
    reply: Result<(),Error>,
    after: I,
}

impl<I:NativeIo+CleanupView,P:NativePath,C:DiscardEditor<Io=I>> StageRetirement<I,P,C> {
    spec fn finished(&self) -> bool {
        let capture = self.before@;
        &&& cleaned(&capture.native.actor(),&self.stage@.0,capture.native.libc_target(),
            capture.pending.0._directory.path@,self.stage@.1)
        &&& self.reply == cleanup_result(capture.pending.0._directory.path@,self.stage@.1)
        &&& capture.edit.discarded(&self.stage@.0,&self.after)
        &&& native_commit::retains(&capture.native.actor(),&self.after)
    }

    #[verifier::type_invariant]
    spec fn exact(&self) -> bool { self.finished() }
}

fn retire_capture<I:NativeIo+CleanupView,P:NativePath,C:DiscardEditor<Io=I>>(
    callback:Captured<I,P,C>,
) -> (r:StageRetirement<I,P,C>)
    ensures r.before@ == callback, r.finished(),
{
    proof { use_type_invariant(&callback); }
    let ghost before = callback;
    let (actor,target) = callback.native.into_actor();
    pinned!("discard-stage.rs")
}

#[verifier::reject_recursive_types(I)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(W)]
struct StageEffects<I:NativeIo+CleanupView,P:NativePath,C:DiscardEditor<Io=I>,S,W> {
    stage: Ghost<completion::CompletionState<Captured<I,P,C>,W>>,
    scratch: core::marker::PhantomData<S>,
}

impl<I:NativeIo+CleanupView,P:NativePath,C:DiscardEditor<Io=I>,S,W>
    completion::Resources<Captured<I,P,C>> for StageEffects<I,P,C,S,W>
{
    type Scratch = Option<S>;
    type Error = W;
    type Discarded = StageRetirement<I,P,C>;
    type Origin = ();

    closed spec fn origin(&self) -> Self::Origin { () }

    closed spec fn state(&self) -> completion::CompletionState<Captured<I,P,C>,W> {
        self.stage@
    }

    closed spec fn discarded(callback:Captured<I,P,C>, result:Self::Discarded) -> bool {
        result.before@ == callback && result.finished()
    }

    fn release_scratch(&mut self, _scratch:Self::Scratch) {
        use completion::CompletionState as State;
        self.stage = Ghost(match self.stage@ {
            State::CallbackDroppedOnError(callback) => State::ReleasedOnError(callback),
            _ => State::ScratchReleased,
        });
    }

    fn discard(&mut self, callback:Captured<I,P,C>) -> Self::Discarded {
        use completion::CompletionState as State;
        let retired = retire_capture(callback);
        self.stage = Ghost(if self.stage@ is Pending {
            State::CallbackDroppedOnError(retired.before@)
        } else { State::Discarded(retired.before@) });
        retired
    }
}

fn finish_stage<I,P,C,S,W>(
    report:producer::RunResult<W>, captured:Captured<I,P,C>,
) -> (r:Result<Captured<I,P,C>,(producer::RunResult<W>,StageRetirement<I,P,C>)>)
    where I:NativeIo+CleanupView, P:NativePath, C:DiscardEditor<Io=I>,
    ensures if report.result() == Ok(crate::child::Outcome::Exited(crate::child::WaitStatus(0))) {
        r == Ok(captured)
    } else {
        r matches Err((actual,retired)) && actual == report && retired.before@ == captured && retired.finished()
    },
{
    let mut effects = StageEffects { stage:Ghost(completion::CompletionState::Pending), scratch:core::marker::PhantomData };
    producer::finish_gate(&mut effects,report,None::<S>,captured)
}

pub(super) type EnteredStage<I,P,C> = (reservation::Reserved<P,TempDir>,C,Native<I,P,C>);
pub(super) type CompletedStage<I,P,C> = (Native<I,P,C>,I,NativeCleanup<I>);

pub(super) closed spec fn staged_completion<I:NativeIo+CurrentRoot,P:NativePath,C:DiscardEditor<Io=I>,W>(
    report:producer::RunResult<W>, stage:&EnteredStage<I,P,C>,
    result:RunResult<Error,W>, after:&I, evidence:CompletedStage<I,P,C>,
) -> bool {
    let (reserved,edit,native) = *stage;
    let (closed, cleaned_actor, removal) = evidence;
    let path = reserved._directory.path@;
    &&& closed.scope() == native.scope()
    &&& native_commit::retains(&native.actor(),after)
    &&& reservation::after_supervision(reserved,edit,report,closed.events(),result.outcome)
    &&& cleaned(&closed.actor(),&cleaned_actor,native.libc_target(),path,removal)
    &&& result.cleanup == StagingCleanup::Attempted(cleanup_result(path,removal))
    &&& if report.result() == Ok(crate::child::Outcome::Exited(crate::child::WaitStatus(0))) {
        &&& cleaned_actor == *after && closed.archived_on(after)
        &&& closed.native_commit(reserved.staged,reserved.destination,reserved.mode)
    } else {
        &&& closed == native
        &&& edit.discarded(&cleaned_actor,after)
    }
}

pub(super) fn finish_observed_stage<I:NativeIo+CleanupView,P:NativePath,C:DiscardEditor<Io=I>,W>(
    report:producer::RunResult<W>, stage:EnteredStage<I,P,C>,
) -> (r:(RunResult<Error,W>,I,Ghost<CompletedStage<I,P,C>>))
    requires stage.2.active(), stage.2.events().len() == 0,
        stage.2.scope() == Native::<I,P,C>::start_scope(&stage.2.actor(),stage.2.libc_target()),
        !stage.0._directory.disable_cleanup, !stage.0._directory.path@.contains(0u8),
    ensures staged_completion(report,&stage,r.0,&r.1,r.2@),
        edited(&r.1,r.2@.0.events(),stage.1,reported_edit(r.0)),
        native_commit::retains(&stage.2.actor(),&r.1),
{
    let (reserved,edit,native) = stage;
    let callback = Captured { pending:Pending(reserved), edit, native };
    let (outcome,cleanup,actor,evidence) = match finish_stage::<I,P,C,(),W>(report,callback) {
        Err((denial,retired)) => {
            let reply = retired.reply;
            let (outcome,cleanup) = { let report = denial; pinned!("producer-rejected.rs") };
            (outcome,cleanup,retired.after,Ghost((stage.2,retired.stage@.0,retired.stage@.1)))
        },
        Ok(Captured { pending, edit, native }) => {
            let (written,actor,receipt) = pending.publish_native(native,edit);
            let PublicationReport { outcome:published, cleanup } = written;
            let (outcome,cleanup) = pinned!("producer-authorized.rs");
            (outcome,cleanup,actor,Ghost((receipt@.0,actor,receipt@.1)))
        },
    };
    let result = pinned!("producer-report.rs");
    (result,actor,evidence)
}

spec fn rejected_builder<I:CurrentRoot,W>(
    before:&I,after:&I,target:crate::native_fcntl::Target,path:Seq<u8>,error:Error,
    report:RunResult<Error,W>,receipt:NativeCleanup<I>,
) -> bool {
    &&& report.outcome == Err(PublicationError::NotPublished(UnpublishedCause::Io(
        PublicationOperation::BuildProducerCommand,error)))
    &&& cleaned(before,after,target,path,receipt)
    &&& report.cleanup == StagingCleanup::Attempted(cleanup_result(path,receipt))
}

fn reject_builder<I:CleanupView,P,W>(
    actor:I, target:crate::native_fcntl::Target, pending:Pending<P>, e:Error,
) -> (r:(RunResult<Error,W>,I,Ghost<NativeCleanup<I>>))
    requires !pending.0._directory.disable_cleanup, !pending.0._directory.path@.contains(0u8),
    ensures rejected_builder(&actor,&r.1,target,pending.0._directory.path@,e,r.0,r.2@),
{
    use crate::publication::PublicationOperation::BuildProducerCommand;
    let (actor,reply,receipt) = retire_native(pending.0._directory,actor,target);
    let (outcome,cleanup) = pinned!("builder-rejected.rs");
    let result = pinned!("producer-report.rs");
    (result,actor,receipt)
}

pub(super) closed spec fn builder_returned<M:Create+StatusHistory>(before:&M,after:&M,staged:Seq<u8>,built:bool) -> bool {
    &&& after.history() == before.history().push((
        NativeCall::BuilderReturned(staged,built),NativeReply::Done))
    &&& native_commit::retains(before,after)
    &&& before.mkdirs().is_prefix_of(after.mkdirs())
    &&& before.status_history().is_prefix_of(after.status_history())
    &&& before.frame().unlinks.is_prefix_of(after.frame().unlinks)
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
    let reply = pinned!("build.rs");
    actor.observe_builder_return(staged.as_slice(),&reply);
    reply
}

pub(super) enum Rejected<M,B> {
    Reservation(B),
    Builder(Ghost<NativeCleanup<M>>),
}

pub(super) type Built<M,B,W> = Result<(reservation::Reserved<OutputPath,TempDir>,Command),
    (RunResult<Error,W>,Rejected<M,B>)>;

pub(super) closed spec fn staged_for<K:CwdKernel,S:PathIo,M:BuilderWorld>(
    input:Seq<u8>,target:crate::native_fcntl::Target,cwd:&Cwd<K>,stat:&S,actor:&M,
    view:reservation::Reserved<OutputPath,TempDir>,
) -> bool {
    exists|origin:Seq<native_mkdir::Observation>, owner:reservation::Reserved<Vec<u8>,TempDir>|
        #[trigger] reserved(input,target,cwd.observations(),stat.history(),origin,Ok(owner))
        && origin.is_prefix_of(actor.mkdirs()) && same_output_paths(owner,view)
}

spec fn after_builder<M:CurrentRoot,B,W>(
    owner:reservation::Reserved<Vec<u8>,TempDir>, target:crate::native_fcntl::Target,
    at_return:&M, after:&M, reply:Result<Command,Error>, result:Built<M,B,W>,
) -> bool {
    &&& native_commit::retains(at_return,after)
    &&& match reply {
        Ok(command) => result matches Ok((view,built)) &&
            built == command && command_bindings(at_return,&built)
                && same_output_paths(owner,view) && *after == *at_return,
        Err(error) => result matches Err((report,Rejected::Builder(receipt))) &&
            rejected_builder(at_return,after,target,owner._directory.path@,error,report,receipt@),
    }
}

#[verifier::prophetic]
spec fn prepared_builder<K,S,M,B,W>(
    input:Seq<u8>,target:crate::native_fcntl::Target,cwd:&Cwd<K>,stat:&S,command:B,
    prior:&M,actor:&M,result:Built<M,B,W>,
) -> bool
    where K:CwdKernel, S:PathIo, M:BuilderWorld<MkdirScope=CoordinateScope>+CurrentRoot,
        B:FnOnce(&Vec<u8>)->Result<Command,Error>,
{
    exists|before:M,returned:M,owner:reservation::Reserved<Vec<u8>,TempDir>,reply:Result<Command,Error>|
        #![trigger after_builder(owner,target,&returned,actor,reply,result),
            builder_returned(&before,&returned,owner.staged@,reply is Ok)]
        reserved(input,target,cwd.observations(),stat.history(),before.mkdirs(),Ok(owner))
            && native_commit::unchanged_history(prior,&before)
            && builder_returned(&before,&returned,owner.staged@,reply is Ok)
            && command.ensures((&owner.staged,),reply)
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
        ==> command.requires((&owner.staged,))
}

#[verifier::prophetic]
pub(super) closed spec fn preparation_returned<K,S,M,B,W>(
    input:Seq<u8>,target:crate::native_fcntl::Target,cwd:&Cwd<K>,stat:&S,command:B,
    prior:&M,actor:&M,result:Built<M,B,W>,
) -> bool
    where K:CwdKernel, S:PathIo, M:BuilderWorld<MkdirScope=CoordinateScope>+CurrentRoot,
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
    cwd:&mut Cwd<K>, stat:&mut S, mut actor:M, target:crate::native_fcntl::Target, input:&[u8], command:B,
) -> (r:(M,Built<M,B,W>))
    where K:CwdKernel, S:PathIo, M:BuilderWorld<MkdirScope=CoordinateScope>+CleanupView,
        B:FnOnce(&Vec<u8>)->Result<Command,Error>,
    requires old(cwd).unused(), old(cwd).observations().len() == 0, old(stat).history().len() == 0, actor.mkdirs().len() == 0,
        target == K::libc(), target == actor.native_target(),
        builder_domain::<K,S,M,B>(input@,target,command),
    ensures preparation_returned(input@,target,final(cwd),final(stat),command,&actor,&r.0,r.1),
        r.1 matches Err((report,_)) ==> reported_edit(report) is None,
        native_commit::retains(&actor,&r.0),
        r.1 matches Ok((view,built)) ==> command_bindings(&r.0,&built)
            && !view._directory.disable_cleanup && !view._directory.path@.contains(0u8)
            && staged_for(input@,target,final(cwd),final(stat),&r.0,view),
        cwd_effect(*old(cwd),*final(cwd)), final(cwd).first_capture(),
{
    use crate::native_reservation as native;
    let abi = target.architecture();
    let ghost prior = actor;
    let mkdir = &mut actor;
    let sampled = pinned!("producer-reserve.rs");
    proof { Cwd::<K>::first_effect(*old(cwd),*cwd); }
    match sampled {
        Ok(reserved) => {
            let ghost before = *mkdir;
            let reply = pinned!("producer-build.rs");
            let ghost returned = *mkdir;
            let ghost owner = reserved;
            let ghost answer = reply;
            proof { reserved_paths(input@,target,cwd.observations(),stat.history(),before.mkdirs(),owner); }
            let (actor,result) = match reply {
                Ok(command) => (actor,Ok((output_paths(reserved),command))),
                Err(error) => {
                    let (report,actor,receipt) = reject_builder(actor,target,Pending(reserved),error);
                    proof { cleanup_retains(&returned,&actor,target,owner._directory.path@,receipt@); }
                    (actor,Err((report,Rejected::Builder(receipt))))
                },
            };
            let ghost provenance = result;
            proof {
                assert(native::reserved(input@,target,cwd.observations(),stat.history(),before.mkdirs(),Ok(owner)));
                assert(builder_returned(&before,&returned,owner.staged@,answer is Ok));
                assert(command.ensures((&owner.staged,),answer));
                assert(after_builder(owner,target,&returned,&actor,answer,result));
                assert(prepared_builder(input@,target,cwd,stat,command,&prior,&actor,result));
                native_commit::retain(&prior,&before,&returned);
                native_commit::retain(&prior,&returned,&actor);
                if let Ok((view,_)) = provenance {
                    assert(staged_for(input@,target,cwd,stat,&actor,view));
                }
            }
            (actor,result)
        },
        Err(e) => {
            let (outcome,cleanup) = pinned!("reservation-rejected.rs");
            let report = pinned!("producer-report.rs");
            (actor,Err((report,Rejected::Reservation(command))))
        },
    }
}

#[verifier::inline]
spec fn produced<A,P,R,G,B,C,H,S>(
    reservation:&A, fs:&P, tool:&R, resources:&G, destination:Seq<u8>, command:B, edit:C,
    result:RunResult<A::Error>,
) -> bool
    where A:reservation::Reservation<Directory=TempDir>,
        P:Publication<A::Path,H,C,A::Error>,
        R:producer::Runner<Error=A::Error,Scratch=Option<S>>,
        G:reservation::Retire<A::Path,TempDir,C,A::Error,Scratch=Option<S>>,
        B:producer::Builder<A::Path,Command=R::Command,Error=A::Error>,
{
    exists|target:reservation::ReservationResult<A::Path,TempDir,A::Error>|
        reservation::finished::<A>(reservation.events(),destination,target)
        && #[trigger] reservation::performed(target,command,None::<S>,edit,tool.run(),resources.state(),fs.events(),result.outcome)
        && reservation::reports_cleanup::<A::Path,TempDir,C,A::Error,G>(target,result.cleanup)
}

fn produce<A,P,R,G,B,C,H,S>(
    reservation:&mut A, fs:&mut P, tool:&mut R, resources:&mut G, destination:&[u8], command:B, edit:C,
) -> (r:RunResult<A::Error>)
    where A:reservation::Reservation<Directory=TempDir>,
        P:Publication<A::Path,H,C,A::Error>,
        R:producer::Runner<Error=A::Error,Scratch=Option<S>>,
        G:reservation::Retire<A::Path,TempDir,C,A::Error,Scratch=Option<S>>,
        B:producer::Builder<A::Path,Command=R::Command,Error=A::Error>,
    requires old(reservation).events().len() == 0, old(fs).events().len() == 0, old(fs).active(),
        old(tool).run() is None, old(resources).state() is Pending,
    ensures produced(final(reservation),final(fs),final(tool),final(resources),destination@,command,edit,r),
        publication::owner_operands(final(fs).events()),
        final(fs).events().len() > 0 ==> final(fs).retired(),
{
    pinned!("produce.rs")
}

fn tool_publish<A,P,R,G,B,C,H,S>(
    reservation:&mut A, fs:&mut P, tool:&mut R, resources:&mut G, destination:&[u8], command:B, edit:C,
) -> (r:RunResult<A::Error>)
    where A:reservation::Reservation<Directory=TempDir>,
        P:Publication<A::Path,H,C,A::Error>,
        R:producer::Runner<Error=A::Error,Scratch=Option<S>>,
        G:reservation::Retire<A::Path,TempDir,C,A::Error,Scratch=Option<S>>,
        B:producer::Builder<A::Path,Command=R::Command,Error=A::Error>,
    requires old(reservation).events().len() == 0, old(fs).events().len() == 0, old(fs).active(),
        old(tool).run() is None, old(resources).state() is Pending,
    ensures produced(final(reservation),final(fs),final(tool),final(resources),destination@,command,edit,r),
        publication::owner_operands(final(fs).events()),
        final(fs).events().len() > 0 ==> final(fs).retired(),
{
    pinned!("tool.rs")
}

fn tool_publish_native<A,P,I,C,R,G,B,S>(
    reservation:&mut A, fs:&mut Native<I,P,C>, tool:&mut R, resources:&mut G,
    destination:&[u8], command:B, edit:C,
) -> (r:RunResult<Error>)
    where A:reservation::Reservation<Path=P,Directory=TempDir,Error=Error>,
        P:NativePath, I:NativeIo, C:Editor<Io=I>,
        R:producer::Runner<Error=Error,Scratch=Option<S>>,
        G:reservation::Retire<P,TempDir,C,Error,Scratch=Option<S>>,
        B:producer::Builder<P,Command=R::Command,Error=Error>,
    requires old(reservation).events().len() == 0, old(fs).events().len() == 0, old(fs).active(),
        old(tool).run() is None, old(resources).state() is Pending,
    ensures produced(final(reservation),final(fs),final(tool),final(resources),destination@,command,edit,r),
        publication::owner_operands(final(fs).events()),
        final(fs).events().len() > 0 ==> final(fs).retired(),
        final(fs).events().len() > 0 ==> final(fs).native_receipts() && final(fs).publication_descriptors(),
{
    let report = tool_publish(reservation,fs,tool,resources,destination,command,edit);
    proof {
        if fs.events().len() > 0 {
            fs.prove_native_receipts();
            fs.prove_publication_descriptors();
        }
    }
    report
}

enum Fragment<E> { Text(Seq<char>), Cause(E) }

trait Formatter<E> {
    spec fn writes(&self) -> Seq<(Fragment<E>,Result<(),u8>)>;
    fn write_str(&mut self,text:&str) -> (r:Result<(),u8>)
        ensures final(self).writes() == old(self).writes().push((Fragment::Text(text@),r));
    fn os(&mut self,cause:&E) -> (r:Result<(),u8>)
        ensures final(self).writes() == old(self).writes().push((Fragment::Cause(*cause),r));
}

spec fn projected<E>(before:Seq<(Fragment<E>,Result<(),u8>)>, after:Seq<(Fragment<E>,Result<(),u8>)>,
    wanted:Seq<Fragment<E>>, returned:Result<(),u8>) -> bool
{
    let begin = before.len() as int;
    &&& before.is_prefix_of(after)
    &&& begin < after.len() <= begin + wanted.len()
    &&& forall|i:int| begin <= i < after.len() ==> (#[trigger] after[i]).0 == wanted[i-begin]
    &&& forall|i:int| begin <= i < after.len()-1 ==> (#[trigger] after[i]).1 is Ok
    &&& after.last().1 == returned
    &&& returned is Ok ==> after.len() == begin + wanted.len()
}

spec fn label(operation:PublicationOperation) -> Seq<char> {
    use PublicationOperation::*;
    match operation {
        ResolveDestination => "resolve destination"@,
        InspectDestination => "inspect destination"@,
        CreateStagingDirectory => "create staging directory"@,
        BuildProducerCommand => "build producer command"@,
        OpenStagedFile => "open staged file"@,
        InspectStagedFile => "inspect staged file"@,
        PrepareArtifact => "prepare staged artifact"@,
        EditArtifact => "edit staged artifact"@,
        SyncStagedFile => "sync staged file"@,
        RecheckStagedFile => "recheck staged file"@,
        OpenDestinationDirectory => "open destination directory"@,
        RecheckDestination => "recheck destination"@,
    }
}

fn operation_label(operation:PublicationOperation) -> (r:&'static str)
    ensures r@ == label(operation),
{
    use PublicationOperation::*;
    pinned!("operation.rs")
}

spec fn details<E>(operation:Option<PublicationOperation>, text:Seq<char>, cause:E) -> Seq<Fragment<E>> {
    let message = seq![Fragment::Text(text),Fragment::Cause(cause)];
    match operation {
        Some(op) => seq![Fragment::Text(label(op))] + message,
        None => message,
    }
}

fn formatted<E,W:Formatter<E>>(f:&mut W,operation:Option<PublicationOperation>, text:&str,cause:&E)
    -> (r:Result<(),u8>)
    ensures projected(old(f).writes(),final(f).writes(),details(operation,text@,*cause),r),
{
    if let Some(operation) = operation { f.write_str(operation_label(operation))?; }
    f.write_str(text)?;
    f.os(cause)
}

spec fn reason<E>(cause:UnpublishedCause<E>) -> Seq<Fragment<E>> {
    match cause {
        UnpublishedCause::Io(op,e) => details(Some(op),": "@,e),
        UnpublishedCause::InvalidPath => seq![Fragment::Text("invalid output path"@)],
        UnpublishedCause::InvalidStaged => seq![Fragment::Text("expected a new regular output file"@)],
        UnpublishedCause::ChangedStaged => seq![Fragment::Text("staged output changed before publication"@)],
        UnpublishedCause::InvalidDestination => seq![Fragment::Text("output path must name a regular file"@)],
        UnpublishedCause::DestinationExists => seq![Fragment::Text("destination already exists"@)],
    }
}

spec fn display_trace<E>(before:Seq<(Fragment<E>,Result<(),u8>)>,after:Seq<(Fragment<E>,Result<(),u8>)>,
    error:PublicationError<E>,r:Result<(),u8>) -> bool
{
    match error {
        PublicationError::NotPublished(cause) => {
            let first = Fragment::Text("output not published: "@);
            (r is Err && after == before.push((first,r)))
            || projected(before.push((first,Ok(()))),after,reason(cause),r)
        },
        PublicationError::PublicationUnknown(e) => projected(
            before,after,details(None,"output publication unknown: "@,e),r),
        PublicationError::PublishedDurabilityUnknown(e) => projected(
            before,after,details(None,"output published, durability unknown: "@,e),r),
    }
}

spec fn original<E>(error:PublicationError<E>) -> Option<E> {
    match error {
        PublicationError::NotPublished(UnpublishedCause::Io(_,e))
        | PublicationError::PublicationUnknown(e)
        | PublicationError::PublishedDurabilityUnknown(e) => Some(e),
        _ => None,
    }
}

fn source<E>(error:&PublicationError<E>) -> (r:Option<&E>)
    ensures (match r {Some(cause) => Some(*cause), None => None}) == original(*error),
{
    let this = error;
    pinned!("source.rs")
}

fn display<E,W:Formatter<E>>(error:&PublicationError<E>,f:&mut W) -> (r:Result<(),u8>)
    ensures display_trace(old(f).writes(),final(f).writes(),*error,r),
{
    use UnpublishedCause::*;
    let this = error;
    pinned!("display.rs")
}

}
