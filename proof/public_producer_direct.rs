//! The public direct producer carries one parent through preflight, launch and edit.

use super::{Signals, coordinate};
use crate::completion::{CompletionState as State, Resources};
use crate::direct::{self, DirectEditCause, DirectEditOutcome, Event, Output, observe};
use crate::file_identity::{Entry, Version};
use crate::generated_file::{DirectEditError, inner, public_result};
use crate::inheritance::{HookTarget as _, captured_bindings};
use crate::native_artifact::Error as FileError;
use crate::native_commit::{
    self, Abi, File, borrowed, carrying_close, current_slots, retain, retains, unchanged_slots,
};
use crate::native_delivery::{self as delivery, ProcessId};
use crate::native_direct_output::{self as files, direct_lookup};
use crate::native_directory::has_slot;
use crate::native_fcntl::Target;
use crate::native_pipes::native_parent::{self, ParentRelease, StderrActor};
use crate::native_pipes::{Command as NativeCommand, Lease};
use crate::native_publication_io::{
    self, Editor, NativeIo, checked_on_actor, edit_observed, os, os_result,
};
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

type Observation<C> = Event<Vec<u8>,File,C,FileError>;

// A successful open lends one description until ownership is consumed.
// Err means that the requests could not have come from a single owner.
spec fn owner<C>(events:Seq<Observation<C>>) -> Result<Option<i32>,()>
    decreases events.len(),
{
    if events.len() == 0 { Ok(None) } else {
        let prior = owner(events.drop_last());
        match events.last() {
            Event::Open(_,Err(_)) => if prior == Ok(None) { prior } else { Err(()) },
            Event::Open(_,Ok((file,_))) =>
                if prior == Ok(None) { Ok(Some(file.descriptor)) } else { Err(()) },
            Event::Close(file,_) =>
                if prior == Ok(Some(file.descriptor)) { Ok(None) } else { Err(()) },
            Event::Edit(file,_,_,_) | Event::Unlink(_,file,_) =>
                if prior == Ok(Some(file.descriptor)) { prior } else { Err(()) },
            _ => prior,
        }
    }
}

proof fn one_owner<C>(events:Seq<Observation<C>>,path:Vec<u8>,command:NativeCommand,editor:C,
    run:Option<(NativeCommand,(),Report)>,result:Raw)
    requires direct::produced(events,path,command,(),editor,run,result),
    ensures owner(events) is Ok,
{
    reveal_with_fuel(owner,7);
    assert(1 <= events.len() <= 6);
}

spec fn live<K:NativeIo,C>(actor:&K,events:Seq<Observation<C>>) -> bool {
    owner(events) matches Ok(Some(fd)) ==> has_slot(current_slots(actor),fd)
}

spec fn inspected<K:NativeIo,C:Editor<Io=K>>(
    before:&K,after:&K,abi:Abi,file:File,size:u64,editor:C,reply:Result<Result<(),FileError>,FileError>,
) -> bool {
    &&& native_publication_io::retains(before,after,file.descriptor)
    &&& exists|cut:Option<int>| #[trigger] edit_observed(abi,before.history(),after.history(),file,size,editor,cut,reply)
}

// Every abstract request is a cut of the same actor's native history.
// Preflight has its own cut because the producer runs before the next lookup.
spec fn observed_step<K:NativeIo,C:Editor<Io=K>>(target:Target,before:&K,after:&K,event:Observation<C>) -> bool {
    let abi = target.abi();
    &&& retains(before,after)
    &&& match event {
        Event::Lookup(path,reply) => sampled(target,before,after,path@,reply),
        Event::Open(path,reply) => exists|raw:Result<(File,Entry),i32>| #[trigger] os_result(raw) == reply
            && files::opened(abi,path@,before,after,raw),
        Event::Edit(file,size,editor,reply) => inspected(before,after,abi,file,size,editor,reply),
        Event::Close(file,reply) => files::closed(before,after,target,file.descriptor,reply),
        Event::Unlink(path,_,reply) => exists|raw:Result<(),i32>| #[trigger] os_result(raw) == reply
            && files::unlinked(before,after,abi,path@,raw),
    }
}

spec fn continuing<K:NativeIo,C>(before:&K,after:&K,events:Seq<Observation<C>>) -> bool {
    owner(events) matches Ok(Some(fd)) ==> (owner(events.drop_last()) == Ok(Some(fd))
        ==> native_publication_io::retains(before,after,fd))
}

spec fn recorded<K:NativeIo,C:Editor<Io=K>>(
    scope:(K,Target,nat),actor:&K,events:Seq<Observation<C>>,
) -> bool
    decreases events.len(),
{
    &&& live(actor,events)
    &&& if events.len() <= scope.2 { events.len() == scope.2 && *actor == scope.0 }
    else { exists|prior:K| #[trigger] observed_step(scope.1,&prior,actor,events.last())
        && continuing(&prior,actor,events) && recorded(scope,&prior,events.drop_last()) }
}

proof fn append<K:NativeIo,C:Editor<Io=K>>(
    scope:(K,Target,nat),prior:&K,actor:&K,events:Seq<Observation<C>>,event:Observation<C>,
)
    requires scope.2 <= events.len(), retains(&scope.0,prior), recorded(scope,prior,events),
        observed_step(scope.1,prior,actor,event),
    ensures recorded(scope,actor,events.push(event)), retains(&scope.0,actor),
        events.push(event).drop_last() == events,
{
    retain(&scope.0,prior,actor);
    let log = events.push(event);
    assert(log.drop_last() =~= events);
    if event is Open {
        let raw = choose|raw:Result<(File,Entry),i32>| #[trigger] os_result(raw) == event->Open_1
            && files::opened(scope.1.abi(),(event->Open_0)@,prior,actor,raw);
        assert(live(actor,log));
    }
    if event is Unlink {
        let raw = choose|raw:Result<(),i32>| #[trigger] os_result(raw) == event->Unlink_2
            && files::unlinked(prior,actor,scope.1.abi(),(event->Unlink_0)@,raw);
        assert(unchanged_slots(prior,actor));
    }
    assert(live(actor,log));
    assert(continuing(prior,actor,log)) by {
        if let Ok(Some(fd)) = owner(events) {
            if owner(log) == Ok(Some(fd)) && !(event is Edit) {
                assert(unchanged_slots(prior,actor));
                assert forall|i:int| prior.history().len() <= i <= actor.history().len() implies
                    borrowed(#[trigger] actor.slots_at(i),fd,current_slots(prior)[fd as u32].descriptor.description) by {}
            }
        }
    }
    assert(exists|previous:K| #[trigger] observed_step(scope.1,&previous,actor,log.last())
        && continuing(&previous,actor,log) && recorded(scope,&previous,log.drop_last())) by {
        assert(observed_step(scope.1,prior,actor,log.last()));
        assert(continuing(prior,actor,log));
        assert(recorded(scope,prior,log.drop_last()));
    }
}

#[verifier::reject_recursive_types(C)]
struct Native<K,C> {
    actor:Option<K>,
    pending:Option<i32>,
    target:Target,
    abi:Abi,
    anchor:Ghost<K>,
    first:Ghost<nat>,
    events:Ghost<Seq<Observation<C>>>,
}

impl<K:NativeIo,C:Editor<Io=K>> Native<K,C> {
    fn new(actor:K,target:Target) -> (r:Self)
        ensures r.actor == Some(actor), r.target == target, r.active(),
            r.events().len() == 0, r.scope() == (actor,target,0nat),
    {
        let ghost anchor = actor;
        let abi = match target { Target::Gnu(abi) | Target::Musl(abi) => abi };
        Native { actor:Some(actor), pending:None, target, abi, anchor:Ghost(anchor), first:Ghost(0), events:Ghost(Seq::empty()) }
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
            append(old(self).scope(),&before,actor,self.events@,Event::Lookup(*path,reply));
            assert(sampled(self.target,&before,actor,path@,reply));
        }
        self.events = Ghost(self.events@.push(Event::Lookup(*path,reply)));
        reply
    }
}

impl<K:NativeIo,C:Editor<Io=K>> Output<Vec<u8>,File,C,FileError> for Native<K,C> {
    type Scope = (K,Target,nat);

    closed spec fn events(&self) -> Seq<Observation<C>> { self.events@ }
    closed spec fn scope(&self) -> Self::Scope { (self.anchor@,self.target,self.first@) }
    closed spec fn active(&self) -> bool {
        self.actor matches Some(kernel) && retains(&self.anchor@,&kernel)
            && self.abi == self.target.abi() && self.first@ <= self.events@.len()
            && (owner(self.events@) matches Ok(pending) ==> self.pending == pending)
            && recorded(self.scope(),&kernel,self.events@)
    }

    fn lookup(&mut self,path:&Vec<u8>) -> (r:Result<Option<Entry>,FileError>) {
        self.lookup_path(path)
    }

    fn open(&mut self,path:&Vec<u8>) -> (r:Result<(File,Entry),FileError>) {
        let actor = self.actor.as_mut().unwrap();
        let ghost before = *actor;
        let reply = os(files::open(actor,self.target,path.as_slice()));
        if let Ok((file,_)) = &reply { self.pending = Some(file.descriptor); }
        proof { append(old(self).scope(),&before,actor,self.events@,Event::Open(*path,reply)); }
        self.events = Ghost(self.events@.push(Event::Open(*path,reply)));
        reply
    }

    fn update(&mut self,file:&File,size:u64,editor:C) -> (r:Result<Result<(),FileError>,FileError>) {
        let actor = self.actor.take().unwrap();
        let ghost before = actor;
        let (actor,reply,called) = checked_on_actor(actor,self.abi,file,size,editor);
        proof {
            assert(exists|cut:Option<int>| #[trigger] edit_observed(self.target.abi(),before.history(),actor.history(),*file,size,editor,cut,reply)) by {
                assert(edit_observed(self.target.abi(),before.history(),actor.history(),*file,size,editor,called@,reply));
            }
            assert(inspected(&before,&actor,self.target.abi(),*file,size,editor,reply));
            append(old(self).scope(),&before,&actor,self.events@,Event::Edit(*file,size,editor,reply));
        }
        self.actor = Some(actor);
        self.events = Ghost(self.events@.push(Event::Edit(*file,size,editor,reply)));
        reply
    }

    fn close(&mut self,file:File) -> (r:direct::Close<FileError>) {
        let ghost used = file;
        let actor = self.actor.as_mut().unwrap();
        let ghost before = *actor;
        let reply = files::close(actor,self.target,file);
        self.pending = None;
        proof { append(old(self).scope(),&before,actor,self.events@,Event::Close(used,reply)); }
        self.events = Ghost(self.events@.push(Event::Close(used,reply)));
        reply
    }

    fn unlink(&mut self,path:&Vec<u8>,file:&File) -> (r:Result<(),FileError>) {
        let actor = self.actor.as_mut().unwrap();
        let ghost before = *actor;
        let reply = os(files::unlink(actor,self.abi,path.as_slice(),file));
        proof { append(old(self).scope(),&before,actor,self.events@,Event::Unlink(*path,*file,reply)); }
        self.events = Ghost(self.events@.push(Event::Unlink(*path,*file,reply)));
        reply
    }
}

spec fn sampled<K:NativeIo>(target:Target,before:&K,after:&K,path:Seq<u8>,
    observed:Result<Option<Entry>,FileError>) -> bool {
    &&& retains(before,after) && unchanged_slots(before,after)
    &&& exists|raw:Seen| #[trigger] os_result(raw) == observed &&
        direct_lookup(target.abi(),path,after.history().skip(before.history().len() as int),raw)
}

type Callback<'a,C> = (&'a Vec<u8>,Option<Version>,C);

#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(C)]
struct Gate<K:NativeIo,C:DiscardEditor<Io=K>> {
    actor:Option<K>,
    initial:Ghost<K>,
    state:Ghost<State<C,WaitError>>,
}

impl<K:NativeIo,C:DiscardEditor<Io=K>> Resources<C> for Gate<K,C> {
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

impl<K:NativeIo,C:DiscardEditor<Io=K>> Gate<K,C> {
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
    where K:NativeIo+StderrActor<Child=S>, S:native_child::Kernel, P:ProcessId<Task=K::Task>, C:DiscardEditor<Io=K>,
    requires old(fs).active(), old(returned)@ is None, scratch is None, !diagnose,
        old(fs).target == target, old(fs).events().len() == 1, old(fs).events()[0] is Lookup,
        old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
        crate::native_task::matches_target::<K>(target,MUSL),
        captured_bindings(command.captures(),old(fs).actor.unwrap().table()),
    ensures final(returned)@ matches Some(run) && run.0 == old(fs).actor.unwrap() &&
        launch_cut(command,callback.2,old(signals),final(signals),run,&final(fs).actor.unwrap()),
        final(returned)@ matches Some(run) ==> match r {
            Ok(selected) => selected == callback && run.1.result() == Ok(crate::child::Outcome::Exited(crate::child::WaitStatus(0))),
            Err((declined,_)) => declined == run.1 &&
                run.1.result() != Ok(crate::child::Outcome::Exited(crate::child::WaitStatus(0))),
        },
        final(fs).active(), final(fs).events() == old(fs).events(),
        final(fs).scope() == (final(fs).actor.unwrap(),target,1nat),
{
    proof { reveal_with_fuel(owner,2); assert(owner(fs.events()) == Ok(None)); }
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
    fs.first = Ghost(1);
    fs.actor = Some(next);
    *returned = Ghost(Some((admitted,report,release@,retired)));
    match result { Ok(editor) => Ok((path,before,editor)), Err(decline) => Err(decline) }
}

spec fn clean_zero(report:Report) -> bool {
    report.result() == Ok(crate::child::Outcome::Exited(crate::child::WaitStatus(0)))
}

spec fn launch_cut<K,S,C,const MUSL:bool>(
    command:NativeCommand, editor:C, caller:&Signals<S,MUSL>, signals:&Signals<S,MUSL>,
    run:Returned<K,Signals<S,MUSL>>, scope:&K,
) -> bool
    where K:NativeIo+StderrActor<Child=S>, S:native_child::Kernel, C:DiscardEditor<Io=K>,
{
    let (admitted,report,release,retired) = run;
    &&& release.session(&admitted,&command,false,caller,report)
    &&& !(release.stage is LeaseFailed)
    &&& *signals == release.restored
    &&& report.outcome matches launch::CommandResult::Exited(status) ==> crate::owned_wait_status(release.stage,status)
    &&& release.command.identity@ == command.identity@
    &&& release.diagnostic is None
    &&& command_drop::complete(release.command.hooks@,release.callbacks.0,release.retiring.table(),release.callbacks.1)
    &&& retired.table() == crate::native_pipes::retire_configured_stdio(release.callbacks.1,&release.command)
    &&& retains(&admitted,&retired) && retains(&retired,scope)
    &&& if clean_zero(report) { *scope == retired } else { editor.discarded(&retired,scope) }
}


fn preflight_result<K:NativeIo+StderrActor,C:DiscardEditor<Io=K>>(
    fs:&mut Native<K,C>, seen:Result<Option<Entry>,FileError>, command:NativeCommand, editor:C,
    preflight:&mut Ghost<Option<K>>,
) -> (r:Result<(Option<Version>,NativeCommand,C),DirectEditCause<FileError>>)
    requires old(fs).active(), old(preflight)@ is None, old(fs).events().len() == 1, old(fs).events()[0] is Lookup,
    ensures final(preflight)@ == old(fs).actor, final(fs).active(),
        final(fs).events() == old(fs).events(), final(fs).target == old(fs).target,
        retains(&old(fs).actor.unwrap(),&final(fs).actor.unwrap()),
        match direct::initial(seen) {
            Ok(before) => *final(fs) == *old(fs) && r == Ok((before,command,editor)),
            Err(cause) => r == Err(cause) && final(fs).scope() == (final(fs).actor.unwrap(),old(fs).target,1nat),
        },
{
    proof { reveal_with_fuel(owner,2); assert(owner(fs.events()) == Ok(None)); }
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
            fs.first = Ghost(1);
            fs.actor = Some(actor);
            Err(cause)
        },
    }
}

fn produce_native<K,S,P,C,const MUSL:bool>(
    fs:&mut Native<K,C>,command:NativeCommand,signals:&mut Signals<S,MUSL>,process:&mut P,target:Target,
    preflight:&mut Ghost<Option<K>>,returned:&mut Ghost<Run<K,Signals<S,MUSL>>>,path:&Vec<u8>,editor:C,
) -> (r:Raw)
    where K:NativeIo+StderrActor<Child=S>, S:native_child::Kernel, P:ProcessId<Task=K::Task>,C:DiscardEditor<Io=K>,
    requires old(fs).active(), old(fs).events().len() == 0, old(fs).target == target,
        old(preflight)@ is None, old(returned)@ is None,
        old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
        crate::native_task::matches_target::<K>(target,MUSL),
        captured_bindings(command.captures(),old(fs).actor.unwrap().table()),
    ensures final(fs).active(), final(preflight)@ matches Some(checked),
        final(fs).target == target, final(fs).first@ == 1,
        final(preflight)@ matches Some(checked) ==> {
            &&& final(fs).events().len() > 0
            &&& final(fs).events()[0] matches Event::Lookup(p,reply) && p == *path
                && sampled(target,&old(fs).actor.unwrap(),&checked,path@,reply)
            &&& retained_launch(command,editor,&checked,old(signals),final(signals),final(returned)@,
                &final(fs).scope().0,&final(fs).actor.unwrap())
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
    command:NativeCommand,editor:C,preflight:&K,caller:&Signals<S,MUSL>,signals:&Signals<S,MUSL>,
    run:Run<K,Signals<S,MUSL>>,
    scope:&K,after:&K,
) -> bool
    where K:NativeIo+StderrActor<Child=S>,S:native_child::Kernel,C:DiscardEditor<Io=K>,
{
    &&& retains(preflight,scope) && retains(scope,after)
    &&& match run {
        Some(observed) => observed.0 == *preflight &&
            launch_cut(command,editor,caller,signals,observed,scope) &&
            (!clean_zero(observed.1) ==> *scope == *after),
        None => *scope == *after && *signals == *caller,
    }
}

spec fn retired<K:NativeIo,C>(before:&K,after:&K,target:Target,events:Seq<Observation<C>>) -> bool {
    &&& retains(before,after)
    &&& match owner(events) {
        Err(()) => false,
        Ok(None) => *after == *before,
        Ok(Some(fd)) => {
            let reply = after.history().last().1;
            &&& has_slot(current_slots(before),fd) && !has_slot(current_slots(after),fd)
            &&& after.history() == before.history().push((files::close_call(target.abi(),fd),reply))
            &&& carrying_close(before,after,fd,reply)
        }
    }
}

fn finish<K:NativeIo,C:Editor<Io=K>>(mut io:Native<K,C>) -> (after:K)
    requires io.active(), owner(io.events()) is Ok,
    ensures retired(&io.actor.unwrap(),&after,io.target,io.events()),
{
    let mut actor = io.actor.take().unwrap();
    if let Some(fd) = io.pending {
        files::retire_file(&mut actor,io.target,File { descriptor:fd });
    }
    actor
}

type Receipts<K,S,C> = (K,Retained<K,S,C>);
type Retained<K,S,C> = Ghost<(Option<K>,Run<K,S>,K,K,Seq<Observation<C>>)>;

closed spec fn observed<K,S,C,const MUSL:bool>(
    initial:&K,command:NativeCommand,editor:C,path:Seq<u8>,caller:&Signals<S,MUSL>,signals:&Signals<S,MUSL>,
    target:Target,
    result:Public,retained:Receipts<K,Signals<S,MUSL>,C>,
) -> bool
    where K:NativeIo+StderrActor<Child=S>,S:native_child::Kernel,C:DiscardEditor<Io=K>,
{
    let (after,proofs) = retained;
    let (preflight,run,scope,cut,events) = proofs@;
    &&& result matches Err(error) ==> error.path@ == path
    &&& events.len() > 0
    &&& events[0] matches Event::Lookup(resolved,seen) && resolved@ == path && (preflight matches Some(checked)
        && sampled(target,initial,&checked,path,seen)
        && retained_launch(command,editor,&checked,caller,signals,run,&scope,&after))
        && direct::produced(events,resolved,command,(),editor,run_report(command,run),inner(result))
    &&& retains(initial,&after)
    &&& recorded((scope,target,1nat),&cut,events)
    &&& retired(&cut,&after,target,events)
}

fn edit_after_native<K,S,P,C,const MUSL:bool>(
    actor:K,signals:&mut Signals<S,MUSL>,process:&mut P,target:Target,command:NativeCommand,path:Vec<u8>,editor:C,
) -> (r:(Public,Receipts<K,Signals<S,MUSL>,C>))
    where K:NativeIo+StderrActor<Child=S>,S:native_child::Kernel,P:ProcessId<Task=K::Task>,C:DiscardEditor<Io=K>,
    requires old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
        crate::native_task::matches_target::<K>(target,MUSL),captured_bindings(command.captures(),actor.table()),
    ensures observed(&actor,command,editor,path@,old(signals),final(signals),target,r.0,r.1),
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
        let scope = io.scope().0;
        retain(&initial,&checked@.unwrap(),&scope);
        retain(&initial,&scope,&after);
        assert(public_result(path,inner(result),result));
        one_owner(io.events(),path,command,editor,run_report(command,run@),inner(result));
    }
    let witness = Ghost((checked@,run@,io.scope().0,io.actor.unwrap(),io.events()));
    let ghost cut = io.actor.unwrap();
    let after = finish(io);
    proof {
        retain(&initial,&cut,&after);
        retain(&witness@.2,&cut,&after);
        if cut == witness@.2 && witness@.4.len() == 1 {
            reveal_with_fuel(owner,2);
        }
    }
    (result,(after,witness))
}

fn edit_output_native<K,S,P,C,const MUSL:bool>(
    actor:K,signals:&mut Signals<S,MUSL>,process:&mut P,target:Target,command:NativeCommand,output:Vec<u8>,edit:C,
) -> (r:(Public,Receipts<K,Signals<S,MUSL>,C>))
    where K:NativeIo+StderrActor<Child=S>,S:native_child::Kernel,P:ProcessId<Task=K::Task>,C:DiscardEditor<Io=K>,
    requires old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
        crate::native_task::matches_target::<K>(target,MUSL),captured_bindings(command.captures(),actor.table()),
    ensures observed(&actor,command,edit,coordinate(command.cwd_bytes(),output@),old(signals),final(signals),target,r.0,r.1),
{
    include!(concat!(env!("PUBLIC_PRODUCER"),"/native-edit-output.rs"))
}

}
