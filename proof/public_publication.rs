//! The public result and retained owner use the reservation and publication laws.

use crate::native_artifact::Error;
use crate::native_publication_io::{Editor, Native, NativeIo, NativePath};
use crate::publication::{
    Publication, PublicationError, PublicationOperation, PublicationPath, PublishOutcome,
    UnpublishedCause,
};
use crate::{
    completion,
    native_directory::Physical,
    native_path_status::Kernel as PathStatus,
    native_reservation::{NativeCleanup, TempDir, admits_cleanup, cleaned},
    producer, publication, reservation,
    scratch_lease::{
        Branch,
        named_cleanup::{NamedRemoval, ready, retired},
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

type Returned<E> = Result<(),PublicationError<E>>;
type RunResult<E> = Result<PublishOutcome<producer::RunResult<E>>,PublicationError<E>>;

fn new<A:reservation::Reservation<Directory=TempDir>>(fs:&mut A,destination:&[u8])
    -> (r:Result<Pending<A::Path>,PublicationError<A::Error>>)
    requires old(fs).events().len() == 0,
    ensures reservation::finished::<A>(final(fs).events(),destination@,match r {
        Ok(pending) => Ok(pending.0), Err(e) => Err(e),
    }),
{
    pinned!("new.rs")
}

impl<P> Pending<P> {
    fn path(&self) -> (r:&P)
        ensures *r == self.0.staged,
    {
        pinned!("path.rs")
    }
}

impl<P:PublicationPath> Pending<P> {
    fn publish<H,C,E,F:Publication<P,H,C,E>,L:NamedRemoval>(
        self,fs:&mut F,cleanup:&mut L,edit:C,
    ) -> (r:Returned<E>)
        requires old(fs).events().len() == 0, old(fs).active(), !self.0._directory.disable_cleanup, ready(old(cleanup),self.0._directory.path@),
        ensures publication::finished(final(fs).events(),self.0.staged,self.0.destination,self.0.mode,edit,r),
            publication::commit_operands(final(fs).events(),self.0.staged,self.0.destination,self.0.mode),
            publication::owner_operands(final(fs).events()), final(fs).retired(),
            retired(old(cleanup),final(cleanup),self.0._directory.path@),
    {
        let result = pinned!("publish.rs");
        // Rust drops the by-value receiver after evaluating the tail call.
        self.0._directory.drop(cleanup);
        result
    }
}

impl<P:NativePath> Pending<P> {
    fn publish_native<I:NativeIo+Branch+PathStatus,C:Editor<Io=I>>(
        self, mut native:Native<I,P,C>, edit:C,
    ) -> (r:(Returned<Error>,I,Ghost<(Native<I,P,C>,NativeCleanup<I>)>))
        requires native.events().len() == 0, native.active(), !self.0._directory.disable_cleanup,
            !self.0._directory.path@.contains(0u8),
            forall|closed:Native<I,P,C>,report:Returned<Error>|
                closed.retired() &&
                #[trigger] publication::finished(closed.events(),self.0.staged,self.0.destination,self.0.mode,edit,report)
                ==> (closed.slot_at_retirement() == closed.actor().slots() &&
                    admits_cleanup(&closed.actor(),closed.libc_target(),self.0._directory.path@)),
        ensures ({
            let (closed, cleanup) = r.2@;
            &&& publication::finished(closed.events(),self.0.staged,self.0.destination,self.0.mode,edit,r.0)
            &&& publication::commit_operands(closed.events(),self.0.staged,self.0.destination,self.0.mode)
            &&& publication::owner_operands(closed.events()) && closed.retired()
            &&& closed.publication_descriptors() && closed.native_receipts()
            &&& closed.native_commit(self.0.staged,self.0.destination,self.0.mode)
            &&& cleaned(&closed.actor(),&r.1,closed.libc_target(),self.0._directory.path@,cleanup)
            &&& r.1.slots() == closed.slot_at_retirement()
        }),
    {
        let fs = &mut native;
        let report = pinned!("publish.rs");
        proof {
            fs.prove_native_receipts();
            fs.prove_native_commit(self.0.staged,self.0.destination,self.0.mode);
            fs.prove_publication_descriptors();
        }
        let ghost closed = native;
        let (actor,target) = native.into_actor();
        // The tail call's returned value has been selected before Rust drops the receiver.
        let (actor,cleanup) = self.0._directory.drop_native(actor,target);
        (report,actor,Ghost((closed,cleanup@.unwrap())))
    }
}

fn drop_pending<P,L:NamedRemoval>(pending:Pending<P>,cleanup:&mut L)
    requires !pending.0._directory.disable_cleanup, ready(old(cleanup),pending.0._directory.path@),
    ensures retired(old(cleanup),final(cleanup),pending.0._directory.path@),
{
    pending.0._directory.drop(cleanup);
}

fn drop_pending_native<P,K:Branch+PathStatus>(pending:Pending<P>,actor:K,target:crate::native_fcntl::Target)
    -> (r:(K,Ghost<Option<NativeCleanup<K>>>))
    requires !pending.0._directory.disable_cleanup, !pending.0._directory.path@.contains(0u8),
        admits_cleanup(&actor,target,pending.0._directory.path@),
    ensures r.1@ matches Some(attempt) && cleaned(&actor,&r.0,target,pending.0._directory.path@,attempt),
{
    pending.0._directory.drop_native(actor,target)
}

// Rust calls the captured closure's own destructor when the callback was
// never used. Its effects belong to the caller.
trait DiscardEditor: Editor {
    spec fn discarded(self,before:&Self::Io,after:&Self::Io) -> bool;
    fn drop_unused(self,io:Self::Io) -> (r:Self::Io)
        ensures self.discarded(&io,&r);
}

#[verifier::reject_recursive_types(I)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(C)]
struct Captured<I:NativeIo+Branch+PathStatus,P:NativePath,C:DiscardEditor<Io=I>> {
    pending: Pending<P>,
    edit: C,
    native: Native<I,P,C>,
}

impl<I:NativeIo+Branch+PathStatus,P:NativePath,C:DiscardEditor<Io=I>> Captured<I,P,C> {
    #[verifier::type_invariant]
    spec fn admitted(&self) -> bool {
        let owner = self.pending.0._directory;
        !owner.disable_cleanup && !owner.path@.contains(0u8)
            && admits_cleanup(&self.native.actor(),self.native.libc_target(),owner.path@)
    }
}

#[verifier::reject_recursive_types(I)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(C)]
struct StageRetirement<I:NativeIo+Branch+PathStatus,P:NativePath,C:DiscardEditor<Io=I>> {
    before: Ghost<Captured<I,P,C>>,
    stage: Ghost<(I,NativeCleanup<I>)>,
    after: I,
}

impl<I:NativeIo+Branch+PathStatus,P:NativePath,C:DiscardEditor<Io=I>> StageRetirement<I,P,C> {
    spec fn finished(&self) -> bool {
        let capture = self.before@;
        &&& cleaned(&capture.native.actor(),&self.stage@.0,capture.native.libc_target(),
            capture.pending.0._directory.path@,self.stage@.1)
        &&& capture.edit.discarded(&self.stage@.0,&self.after)
    }

    #[verifier::type_invariant]
    spec fn exact(&self) -> bool { self.finished() }
}

fn retire_capture<I:NativeIo+Branch+PathStatus,P:NativePath,C:DiscardEditor<Io=I>>(
    callback:Captured<I,P,C>,
) -> (r:StageRetirement<I,P,C>)
    ensures r.before@ == callback, r.finished(),
{
    proof { use_type_invariant(&callback); }
    let ghost before = callback;
    let (actor,target) = callback.native.into_actor();
    let (actor,stage) = drop_pending_native(callback.pending,actor,target);
    let ghost retired = (actor,stage@.unwrap());
    let actor = callback.edit.drop_unused(actor);
    StageRetirement { before:Ghost(before), stage:Ghost(retired), after:actor }
}

enum DiscardOrder { BeforeRelease, ReleasedAfterDiscard, AfterRelease }

enum StageEffect<T> {
    Pending,
    ScratchReleased,
    Retired { order:DiscardOrder, receipt:T },
}

#[verifier::reject_recursive_types(I)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(C)]
struct StageEffects<I:NativeIo+Branch+PathStatus,P:NativePath,C:DiscardEditor<Io=I>,S> {
    stage: StageEffect<StageRetirement<I,P,C>>,
    scratch: core::marker::PhantomData<S>,
}

impl<I:NativeIo+Branch+PathStatus,P:NativePath,C:DiscardEditor<Io=I>,S>
    completion::Resources<Captured<I,P,C>> for StageEffects<I,P,C,S>
{
    type Scratch = Option<S>;
    type Error = Error;

    closed spec fn state(&self) -> completion::CompletionState<Captured<I,P,C>,Error> {
        use completion::CompletionState as State;
        match self.stage {
            StageEffect::Pending => State::Pending,
            StageEffect::ScratchReleased => State::ScratchReleased,
            StageEffect::Retired { order, receipt } => match order {
                DiscardOrder::BeforeRelease => State::CallbackDroppedOnError(receipt.before@),
                DiscardOrder::ReleasedAfterDiscard => State::ReleasedOnError(receipt.before@),
                DiscardOrder::AfterRelease => State::Discarded(receipt.before@),
            },
        }
    }

    fn release_scratch(&mut self, _scratch:Self::Scratch) {
        if let StageEffect::Retired { order, .. } = &mut self.stage {
            *order = DiscardOrder::ReleasedAfterDiscard;
        } else {
            self.stage = StageEffect::ScratchReleased;
        }
    }

    fn discard(&mut self, callback:Captured<I,P,C>) {
        let retired = pinned!("discard-stage.rs");
        let order = if matches!(self.stage,StageEffect::Pending) { DiscardOrder::BeforeRelease }
            else { DiscardOrder::AfterRelease };
        self.stage = StageEffect::Retired { order, receipt:retired };
    }
}

fn stage_gate<I,P,C,R,S>(
    tool:&mut R, command:R::Command, captured:Captured<I,P,C>,
) -> (r:Result<Captured<I,P,C>,(producer::RunResult<Error>,StageRetirement<I,P,C>)>)
    where I:NativeIo+Branch+PathStatus, P:NativePath, C:DiscardEditor<Io=I>,
        R:producer::Runner<Error=Error,Scratch=Option<S>>,
    requires old(tool).run() is None,
    ensures final(tool).run() matches Some((c,s,report)) && c==command && s is None && {
        if report.result() == Ok(crate::child::Outcome::Exited(crate::child::WaitStatus(0))) {
            r == Ok(captured)
        } else {
            r matches Err((actual,retired)) && actual == report && retired.before@ == captured && retired.finished()
        }
    },
{
    let mut effects = StageEffects { stage:StageEffect::Pending, scratch:core::marker::PhantomData };
    match producer::gate(tool,&mut effects,command,None,captured,false) {
        Ok(callback) => Ok(callback),
        Err(report) => match effects.stage {
            StageEffect::Retired { receipt:retired, .. } => {
                proof { use_type_invariant(&retired); }
                Err((report,retired))
            },
            _ => { assert(false); unreachable!() },
        },
    }
}

// The borrowed argument to a builder is the same retained staged path. Its
// own behavior follows its contract at this invocation.
fn build<P,C,E,B:FnOnce(&P)->Result<C,E>>(command:B,staged:&P) -> (r:Result<C,E>)
    requires command.requires((staged,)),
    ensures command.ensures((staged,),r),
{
    pinned!("build.rs")
}

#[verifier::inline]
spec fn produced<A,P,R,G,B,C,H,S>(
    reservation:&A, fs:&P, tool:&R, resources:&G, destination:Seq<u8>, command:B, edit:C,
    result:RunResult<A::Error>,
) -> bool
    where A:reservation::Reservation<Directory=TempDir>,
        P:Publication<A::Path,H,C,A::Error>,
        R:producer::Runner<Error=A::Error,Scratch=Option<S>>,
        G:completion::Resources<(reservation::Reserved<A::Path,TempDir>,C),Error=A::Error,Scratch=Option<S>>,
        B:producer::Builder<A::Path,Command=R::Command,Error=A::Error>,
{
    exists|target:reservation::ReservationResult<A::Path,TempDir,A::Error>|
        reservation::finished::<A>(reservation.events(),destination,target)
        && #[trigger] reservation::performed(target,command,None::<S>,edit,tool.run(),resources.state(),fs.events(),result)
}

fn produce<A,P,R,G,B,C,H,S>(
    reservation:&mut A, fs:&mut P, tool:&mut R, resources:&mut G, destination:&[u8], command:B, edit:C,
) -> (r:RunResult<A::Error>)
    where A:reservation::Reservation<Directory=TempDir>,
        P:Publication<A::Path,H,C,A::Error>,
        R:producer::Runner<Error=A::Error,Scratch=Option<S>>,
        G:completion::Resources<(reservation::Reserved<A::Path,TempDir>,C),Error=A::Error,Scratch=Option<S>>,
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
        G:completion::Resources<(reservation::Reserved<A::Path,TempDir>,C),Error=A::Error,Scratch=Option<S>>,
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
        G:completion::Resources<(reservation::Reserved<P,TempDir>,C),Error=Error,Scratch=Option<S>>,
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
