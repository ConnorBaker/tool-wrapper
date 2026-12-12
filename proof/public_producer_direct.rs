//! The public direct producer carries one parent through preflight, launch and edit.

use super::{Signals, coordinate};
use crate::completion::{CompletionState as State, Resources};
use crate::direct::{self, DirectEditCause, DirectEditOutcome, Event, Output, observe};
use crate::file_identity::{Entry, Version};
use crate::generated_file::{DirectEditError, inner, public_result};
use crate::inheritance::{HookTarget as _, captured_bindings};
use crate::native_artifact::Error as FileError;
use crate::native_commit::{self, Abi, File, retain, retains, unchanged_slots};
use crate::native_delivery::{self as delivery, ProcessId};
use crate::native_direct_output::{self as files, direct_lookup};
use crate::native_fcntl::Target;
use crate::native_pipes::native_parent::{self, ParentRelease, StderrActor};
use crate::native_pipes::{Command as NativeCommand, Lease};
use crate::native_publication_io::{Editor, NativeIo, checked_on_actor};
use crate::native_wait::Error as WaitError;
use crate::producer::{self, GateResult, RunResult};
use crate::public_publication::DiscardEditor;
use crate::signals::SignalIo as _;
use crate::{command_drop, launch, native_child, signals};
use vstd::prelude::*;

verus! {

type Seen = Result<Option<Entry>,i32>;
type Raw = Result<DirectEditOutcome<RunResult<WaitError>>,DirectEditCause<FileError>>;
type Public = Result<DirectEditOutcome<RunResult<WaitError>>,DirectEditError<Vec<u8>,FileError>>;
type Report = RunResult<WaitError>;

fn os<T>(reply:Result<T,i32>) -> (r:Result<T,FileError>)
    ensures r == as_file_result(reply),
{
    match reply { Ok(value) => Ok(value), Err(errno) => Err(FileError::Os(errno)) }
}

spec fn as_file_result<T>(reply:Result<T,i32>) -> Result<T,FileError> {
    match reply { Ok(value) => Ok(value), Err(errno) => Err(FileError::Os(errno)) }
}

// The returning branches of the remaining native file primitives. Open
// includes retiring an unadmitted owner. The direct loop's implicit drops
// are still Rust drop-glue obligations, separate from the checked edit.
trait Files: NativeIo {
    fn open_output(&mut self,abi:Abi,path:&[u8]) -> (r:Result<(File,Entry),i32>)
        ensures retains(old(self),final(self)),
            !path@.contains(0u8) ==>
                files::opened(abi,path@,old(self).history(),final(self).history(),r);

    fn close_output(&mut self,target:Target,file:File) -> (r:direct::Close<FileError>)
        ensures retains(old(self),final(self));

    fn unlink_output(&mut self,abi:Abi,path:&[u8],file:&File) -> (r:Result<(),i32>)
        ensures retains(old(self),final(self));
}

#[verifier::reject_recursive_types(C)]
struct Native<K,C> {
    actor:Option<K>,
    target:Target,
    abi:Abi,
    anchor:Ghost<K>,
    events:Ghost<Seq<Event<Vec<u8>,File,C,FileError>>>,
}

impl<K:Files,C:Editor<Io=K>> Native<K,C> {
    fn new(actor:K,target:Target) -> (r:Self)
        ensures r.actor == Some(actor), r.target == target, r.active(),
            r.events().len() == 0, r.scope() == actor,
    {
        let ghost anchor = actor;
        let abi = match target { Target::Gnu(abi) | Target::Musl(abi) => abi };
        Native { actor:Some(actor), target, abi, anchor:Ghost(anchor), events:Ghost(Seq::empty()) }
    }

    fn lookup_path(&mut self,path:&Vec<u8>) -> (r:Result<Option<Entry>,FileError>)
        requires old(self).active(),
        ensures final(self).active(), final(self).scope() == old(self).scope(),
            final(self).target == old(self).target,
            final(self).events() == old(self).events().push(Event::Lookup(*path,r)),
            sampled(old(self).target,&old(self).actor.unwrap(),&final(self).actor.unwrap(),path@,r),
    {
        let abi = self.abi;
        let actor = self.actor.as_mut().unwrap();
        let ghost before = *actor;
        let raw = files::lookup_bytes(actor,abi,path.as_slice());
        let reply = os(raw);
        proof {
            retain(&self.anchor@,&before,actor);
            assert(sampled(self.target,&before,actor,path@,reply));
        }
        self.events = Ghost(self.events@.push(Event::Lookup(*path,reply)));
        reply
    }
}

impl<K:Files,C:Editor<Io=K>> Output<Vec<u8>,File,C,FileError> for Native<K,C> {
    type Scope = K;

    closed spec fn events(&self) -> Seq<Event<Vec<u8>,File,C,FileError>> { self.events@ }
    closed spec fn scope(&self) -> K { self.anchor@ }
    closed spec fn active(&self) -> bool {
        self.actor matches Some(kernel) && retains(&self.anchor@,&kernel)
            && self.abi == self.target.abi()
    }

    fn lookup(&mut self,path:&Vec<u8>) -> (r:Result<Option<Entry>,FileError>) {
        self.lookup_path(path)
    }

    fn open(&mut self,path:&Vec<u8>) -> (r:Result<(File,Entry),FileError>) {
        let actor = self.actor.as_mut().unwrap();
        let ghost before = *actor;
        let reply = os(actor.open_output(self.abi,path.as_slice()));
        proof { retain(&self.anchor@,&before,actor); }
        self.events = Ghost(self.events@.push(Event::Open(*path,reply)));
        reply
    }

    fn update(&mut self,file:&File,size:u64,editor:C) -> (r:Result<Result<(),FileError>,FileError>) {
        let actor = self.actor.take().unwrap();
        let ghost before = actor;
        let (actor,reply,_) = checked_on_actor(actor,self.abi,file,size,editor);
        proof { retain(&self.anchor@,&before,&actor); }
        self.actor = Some(actor);
        self.events = Ghost(self.events@.push(Event::Edit(*file,size,editor,reply)));
        reply
    }

    fn close(&mut self,file:File) -> (r:direct::Close<FileError>) {
        let ghost used = file;
        let actor = self.actor.as_mut().unwrap();
        let ghost before = *actor;
        let reply = actor.close_output(self.target,file);
        proof { retain(&self.anchor@,&before,actor); }
        self.events = Ghost(self.events@.push(Event::Close(used,reply)));
        reply
    }

    fn unlink(&mut self,path:&Vec<u8>,file:&File) -> (r:Result<(),FileError>) {
        let actor = self.actor.as_mut().unwrap();
        let ghost before = *actor;
        let reply = os(actor.unlink_output(self.abi,path.as_slice(),file));
        proof { retain(&self.anchor@,&before,actor); }
        self.events = Ghost(self.events@.push(Event::Unlink(*path,*file,reply)));
        reply
    }
}

spec fn sampled<K:Files>(target:Target,before:&K,after:&K,path:Seq<u8>,
    observed:Result<Option<Entry>,FileError>) -> bool {
    &&& retains(before,after) && unchanged_slots(before,after)
    &&& exists|raw:Seen| #[trigger] as_file_result(raw) == observed &&
        direct_lookup(target.abi(),path,after.history().skip(before.history().len() as int),raw)
}

type Callback<'a,C> = (&'a Vec<u8>,Option<Version>,C);

#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(C)]
struct Gate<K:Files,C:DiscardEditor<Io=K>> {
    actor:Option<K>,
    initial:Ghost<K>,
    state:Ghost<State<C,WaitError>>,
}

impl<K:Files,C:DiscardEditor<Io=K>> Resources<C> for Gate<K,C> {
    type Origin = K;
    type Scratch = ();
    type Error = WaitError;
    type Discarded = ();

    closed spec fn origin(&self) -> K { self.initial@ }
    closed spec fn state(&self) -> State<C,WaitError> {
        if self.actor is None { State::Unavailable } else { self.state@ }
    }
    closed spec fn discarded(callback:C,_:()) -> bool { true }

    fn release_scratch(&mut self,_scratch:()) {
        proof { use_type_invariant(&*self); }
        self.state = Ghost(match self.state@ {
            State::CallbackDroppedOnError(callback) => State::ReleasedOnError(callback),
            _ => State::ScratchReleased,
        });
    }

    fn discard(&mut self,callback:C) {
        proof { use_type_invariant(&*self); }
        let ghost original = callback;
        let actor = self.actor.take().unwrap();
        let dropped = callback.drop_unused(actor);
        self.state = Ghost(if self.state@ is Pending {
            State::CallbackDroppedOnError(original)
        } else { State::Discarded(original) });
        self.actor = Some(dropped);
    }
}

impl<K:Files,C:DiscardEditor<Io=K>> Gate<K,C> {
    #[verifier::type_invariant]
    spec fn settled(&self) -> bool {
        self.actor matches Some(actor) ==> {
            &&& retains(&self.initial@,&actor)
            &&& match self.state@ {
                State::Pending | State::ScratchReleased => actor == self.initial@,
                State::CallbackDroppedOnError(edit) | State::ReleasedOnError(edit) | State::Discarded(edit) => edit.discarded(&self.initial@,&actor),
                _ => false,
            }
        }
    }
}

type Returned<K,S> = (K,Report,ParentRelease<S,K>,K);

type Run<K,S> = Option<Returned<K,S>>;

fn gate_native<'a,K,S,P,C,const MUSL:bool>(
    fs:&mut Native<K,C>, command:NativeCommand, signals:&mut Signals<S,MUSL>, process:&mut P,
    target:Target, returned:&mut Ghost<Run<K,Signals<S,MUSL>>>,
    scratch:Option<Lease>, callback:Callback<'a,C>, diagnose:bool,
) -> (r:GateResult<Callback<'a,C>,WaitError,()>)
    where K:Files+StderrActor<Child=S>, S:native_child::Kernel, P:ProcessId, C:DiscardEditor<Io=K>,
    requires old(fs).active(), old(returned)@ is None, scratch is None, !diagnose,
        old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
        old(signals).signal_target() == target,
        captured_bindings(command.captures(),old(fs).actor.unwrap().table()),
    ensures final(returned)@ matches Some(run) && run.0 == old(fs).actor.unwrap() &&
        launch_cut(command,callback.2,final(signals),run,&final(fs).actor.unwrap()),
        final(returned)@ matches Some(run) ==> match r {
            Ok(selected) => selected == callback && run.1.result() == Ok(crate::child::Outcome::Exited(crate::child::WaitStatus(0))),
            Err((declined,_)) => declined == run.1 &&
                run.1.result() != Ok(crate::child::Outcome::Exited(crate::child::WaitStatus(0))),
        },
        final(fs).active(), final(fs).events() == old(fs).events(),
        final(fs).scope() == final(fs).actor.unwrap(),
{
    let actor = fs.actor.take().unwrap();
    let ghost admitted = actor;
    let (report,release,actor) = native_parent::run_public(actor,command,None,signals,process,target);
    let ghost retired = actor;
    let mut resources = Gate { actor:Some(actor), initial:Ghost(retired), state:Ghost(State::Pending) };
    let (path,before,editor) = callback;
    let result = producer::finish_gate(&mut resources,report,(),editor);
    proof { use_type_invariant(&resources); }
    let next = resources.actor.take().unwrap();
    fs.anchor = Ghost(next);
    fs.actor = Some(next);
    *returned = Ghost(Some((admitted,report,release@,retired)));
    match result { Ok(editor) => Ok((path,before,editor)), Err(decline) => Err(decline) }
}

spec fn clean_zero(report:Report) -> bool {
    report.result() == Ok(crate::child::Outcome::Exited(crate::child::WaitStatus(0)))
}

spec fn launch_cut<K,S,C,const MUSL:bool>(
    command:NativeCommand, editor:C, signals:&Signals<S,MUSL>, run:Returned<K,Signals<S,MUSL>>, scope:&K,
) -> bool
    where K:Files+StderrActor<Child=S>, S:native_child::Kernel, C:DiscardEditor<Io=K>,
{
    let (admitted,report,release,retired) = run;
    &&& launch::reported(release.stage,delivery::watched_mask(),WaitError::ImplicitPipes,report)
    &&& launch::signal_reported(release.stage,&release.restored,report)
    &&& *signals == release.restored
    &&& report.outcome matches launch::CommandResult::Exited(status) ==> crate::owned_wait_status(release.stage,status)
    &&& release.command.identity@ == command.identity@
    &&& release.diagnostic is None
    &&& command_drop::complete(release.command.hooks@,release.callbacks.0,release.retiring.table(),release.callbacks.1)
    &&& retired.table() == crate::native_pipes::retire_configured_stdio(release.callbacks.1,&release.command)
    &&& retains(&admitted,&retired) && retains(&retired,scope)
    &&& if clean_zero(report) { *scope == retired } else { editor.discarded(&retired,scope) }
}


fn preflight_result<K:Files+StderrActor,C:DiscardEditor<Io=K>>(
    fs:&mut Native<K,C>, seen:Result<Option<Entry>,FileError>, command:NativeCommand, editor:C,
    preflight:&mut Ghost<Option<K>>,
) -> (r:Result<(Option<Version>,NativeCommand,C),DirectEditCause<FileError>>)
    requires old(fs).active(), old(preflight)@ is None,
    ensures final(preflight)@ == old(fs).actor, final(fs).active(),
        final(fs).events() == old(fs).events(), final(fs).target == old(fs).target,
        retains(&old(fs).actor.unwrap(),&final(fs).actor.unwrap()),
        match direct::initial(seen) {
            Ok(before) => *final(fs) == *old(fs) && r == Ok((before,command,editor)),
            Err(cause) => r == Err(cause) && final(fs).actor == Some(final(fs).scope()),
        },
{
    *preflight = Ghost(fs.actor);
    match observe(seen) {
        Ok(before) => Ok((before,command,editor)),
        Err(cause) => {
            let actor = fs.actor.take().unwrap();
            let ghost original = actor;
            let dropped = editor.drop_unused(actor);
            let ghost cut = dropped;
            let (actor,_) = command_drop::release(dropped,command);
            proof { retain(&original,&cut,&actor); }
            fs.anchor = Ghost(actor);
            fs.actor = Some(actor);
            Err(cause)
        },
    }
}

fn produce_native<K,S,P,C,const MUSL:bool>(
    fs:&mut Native<K,C>,command:NativeCommand,signals:&mut Signals<S,MUSL>,process:&mut P,target:Target,
    preflight:&mut Ghost<Option<K>>,returned:&mut Ghost<Run<K,Signals<S,MUSL>>>,path:&Vec<u8>,editor:C,
) -> (r:Raw)
    where K:Files+StderrActor<Child=S>, S:native_child::Kernel, P:ProcessId,C:DiscardEditor<Io=K>,
    requires old(fs).active(), old(fs).events().len() == 0, old(fs).target == target,
        old(preflight)@ is None, old(returned)@ is None,
        old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
        old(signals).signal_target() == target,
        captured_bindings(command.captures(),old(fs).actor.unwrap().table()),
    ensures final(fs).active(), final(preflight)@ matches Some(checked),
        final(preflight)@ matches Some(checked) ==> {
            &&& final(fs).events().len() > 0
            &&& final(fs).events()[0] matches Event::Lookup(p,reply) && p == *path
                && sampled(target,&old(fs).actor.unwrap(),&checked,path@,reply)
            &&& retained_launch(command,editor,&checked,final(signals),final(returned)@,
                &final(fs).scope(),&final(fs).actor.unwrap())
        },
        direct::produced(final(fs).events(),*path,command,(),editor,run_report(command,final(returned)@),r),
{
    proof { old(fs).actor.unwrap().stderr_parent_context(); }
    include!(concat!(env!("PUBLIC_PRODUCER"),"/native-direct-produce.rs"))
}

spec fn run_report<K,S>(command:NativeCommand, run:Run<K,S>) -> Option<(NativeCommand,(),Report)> {
    match run { Some(observed) => Some((command,(),observed.1)), None => None }
}

spec fn retained_launch<K,S,C,const MUSL:bool>(
    command:NativeCommand,editor:C,preflight:&K,signals:&Signals<S,MUSL>,run:Run<K,Signals<S,MUSL>>,
    scope:&K,after:&K,
) -> bool
    where K:Files+StderrActor<Child=S>,S:native_child::Kernel,C:DiscardEditor<Io=K>,
{
    &&& retains(preflight,scope) && retains(scope,after)
    &&& match run {
        Some(observed) => observed.0 == *preflight &&
            launch_cut(command,editor,signals,observed,scope) &&
            (!clean_zero(observed.1) ==> *scope == *after),
        None => *scope == *after,
    }
}

type Receipts<K,S,C> = (K,Retained<K,S,C>);
type Retained<K,S,C> = Ghost<(Option<K>,Run<K,S>,K,Seq<Event<Vec<u8>,File,C,FileError>>)>;

closed spec fn observed<K,S,C,const MUSL:bool>(
    initial:&K,command:NativeCommand,editor:C,path:Seq<u8>,signals:&Signals<S,MUSL>,target:Target,
    result:Public,retained:Receipts<K,Signals<S,MUSL>,C>,
) -> bool
    where K:Files+StderrActor<Child=S>,S:native_child::Kernel,C:DiscardEditor<Io=K>,
{
    let (after,proofs) = retained;
    let (preflight,run,scope,events) = proofs@;
    &&& result matches Err(error) ==> error.path@ == path
    &&& events.len() > 0
    &&& events[0] matches Event::Lookup(resolved,seen) && resolved@ == path && (preflight matches Some(checked)
        && sampled(target,initial,&checked,path,seen) && retained_launch(command,editor,&checked,signals,run,&scope,&after))
        && direct::produced(events,resolved,command,(),editor,run_report(command,run),inner(result))
    &&& retains(initial,&after)
}

fn edit_after_native<K,S,P,C,const MUSL:bool>(
    actor:K,signals:&mut Signals<S,MUSL>,process:&mut P,target:Target,command:NativeCommand,path:Vec<u8>,editor:C,
) -> (r:(Public,Receipts<K,Signals<S,MUSL>,C>))
    where K:Files+StderrActor<Child=S>,S:native_child::Kernel,P:ProcessId,C:DiscardEditor<Io=K>,
    requires old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
        old(signals).signal_target() == target,captured_bindings(command.captures(),actor.table()),
    ensures observed(&actor,command,editor,path@,final(signals),target,r.0,r.1),
{
    let ghost initial = actor;
    let mut io = Native::new(actor,target);
    let mut checked = Ghost(None);
    let mut run = Ghost(None);
    let fs = &mut io;
    let preflight = &mut checked;
    let returned = &mut run;
    let result = include!(concat!(env!("PUBLIC_PRODUCER"),"/native-edit-after.rs"));
    proof {
        let after = io.actor.unwrap();
        let scope = io.scope();
        retain(&initial,&checked@.unwrap(),&scope);
        retain(&initial,&scope,&after);
        assert(public_result(path,inner(result),result));
    }
    let witness = Ghost((checked@,run@,io.scope(),io.events()));
    (result,(io.actor.unwrap(),witness))
}

fn edit_output_native<K,S,P,C,const MUSL:bool>(
    actor:K,signals:&mut Signals<S,MUSL>,process:&mut P,target:Target,command:NativeCommand,output:Vec<u8>,edit:C,
) -> (r:(Public,Receipts<K,Signals<S,MUSL>,C>))
    where K:Files+StderrActor<Child=S>,S:native_child::Kernel,P:ProcessId,C:DiscardEditor<Io=K>,
    requires old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
        old(signals).signal_target() == target,captured_bindings(command.captures(),actor.table()),
    ensures observed(&actor,command,edit,coordinate(command.cwd_bytes(),output@),final(signals),target,r.0,r.1),
{
    include!(concat!(env!("PUBLIC_PRODUCER"),"/native-edit-output.rs"))
}

}
