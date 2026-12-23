//! Project returning signal operations from the calling thread's raw receipt.

use crate::native_delivery::Mask;
use crate::native_fcntl::Target;
use crate::native_wait::Error;
pub(super) use crate::raw_sigaction::Action;
use crate::raw_sigaction::{Kernel, Restorer, default_action};
use crate::raw_signals::{effective, saved as saved_member_set};
use crate::signals::{self, KernelAction, MaskChange, Reply, SignalIo};
use crate::wake::{Observation, Schedule, Scheduled};
use crate::{raw_sigaction, raw_signals};
use vstd::{iset::ISet, prelude::*};

verus! {

// Libc can normalize its input. Keep the userspace operand and the actual
// cuts with the raw result, which owns the status and pending sample.
enum Input { Mask(Mask), Action(Action) }

pub(super) struct Call {
    start: nat,
    input: Input,
    raw: Observation,
    previous: KernelAction,
    masks: (Mask,Mask),
    schedules: (Schedule,Schedule),
}

impl Call {
    pub(super) closed spec fn schedules(self) -> (Schedule,Schedule) { self.schedules }

    spec fn word(self) -> i64 {
        match self.raw {
            Observation::Mask(_,word,_) | Observation::Action(_,word,_) => word,
            _ => arbitrary(),
        }
    }

    spec fn report(self) -> Result<(),Error> {
        if self.word() == 0 { Ok(()) } else { Err(Error::Os((-(self.word() as int)) as i32)) }
    }

    spec fn mask_change(self) -> Option<MaskChange> {
        match self.raw {
            Observation::Mask(_,0,sample) => Some(MaskChange {
                pending:sample.signals,before:self.masks.0.members(),after:self.masks.1.members(),
            }),
            _ => None,
        }
    }

    spec fn returned_mask(self,target:Target) -> Result<Mask,Error> {
        match raw_signals::returned(target,self.word(),self.masks.0,true) {
            Ok(Some(mask)) => Ok(mask), Err(e) => Err(Error::Os(e)), _ => arbitrary(),
        }
    }

    spec fn returned_action(self,target:Target) -> Result<Action,Error> {
        match raw_sigaction::projected(target,self.word(),self.previous,Some(raw_sigaction::default_input())) {
            Ok(Some(action)) => Ok(action), Err(e) => Err(Error::Os(e)), _ => arbitrary(),
        }
    }
}

pub(super) open spec fn applied(musl:bool,action:Action) -> KernelAction {
    raw_sigaction::accepted(raw_sigaction::installed(crate::native_task::linked(musl),action))
}

// Musl may first unblock private signals. Its action still supplies its
// own result and pending sample.
pub(super) closed spec fn observed(target:Target,call:Call,prior:Seq<Observation>,log:Seq<Observation>) -> bool {
    let step = call.raw;
    &&& log.last() == step && -4095 <= call.word() <= 0
    &&& match (call.input,step) {
        (Input::Mask(input),Observation::Mask(request,_,_)) => {
            &&& request == raw_signals::mask_call(target,request.how,input,request.copy_previous)
            &&& log == prior.push(step)
        },
        (Input::Action(input),Observation::Action(request,_,_)) => {
            let first = log[prior.len() as int];
            &&& request == raw_sigaction::action_call(target,request.signal,input,request.collect)
            &&& (log == prior.push(step) || (target is Musl && input.sa_sigaction > 1
                && (first matches Observation::Mask(request,_,_)
                    && request == raw_signals::mask_call(target,1,crate::signals::private_unmask(),false))
                && log == prior.push(first).push(step)))
        },
        _ => false,
    }
}

proof fn place(target:Target,call:Call,prior:Seq<Observation>,log:Seq<Observation>)
    requires observed(target,call,prior,log),
    ensures signals::placed(prior.len(),prior,log),
{
    assert(prior =~= log.take(prior.len() as int));
    assert forall|j:int| prior.len()<=j<log.len() implies (#[trigger] log[j] is Mask || log[j] is Action) by {
        if j+1<log.len() { assert(log[j]==log[prior.len() as int]); }
    }
}

pub(super) struct LinuxSignalIo<K:Kernel,const MUSL:bool> {
    native: Option<K>,
    calls: Ghost<Seq<Call>>,
}

impl<K:Kernel,const MUSL:bool> LinuxSignalIo<K,MUSL> {
    spec fn linked() -> Target { crate::native_task::linked(MUSL) }

    fn target() -> (t:Target)
        ensures t == Self::linked(),
        no_unwind
    {
        if MUSL { Target::Musl(crate::native_task::HOST) } else { Target::Gnu(crate::native_task::HOST) }
    }

    pub(super) fn new(native:K) -> (io:Self)
        ensures io.signal_schedule() is Some, io.observations().len() == 0, io.chronology() == native.chronology(),
            io.child_observation() == signals::child_observation(&native),
    {
        Self { native:Some(native),calls:Ghost(Seq::empty()) }
    }
    pub(super) closed spec fn signal_actor(&self) -> Option<K> { self.native }

    pub(super) closed spec fn with_actor(self, native:Option<K>) -> Self {
        LinuxSignalIo { native, ..self }
    }

    pub(super) proof fn actor_round_trip(before:&Self, lent:&Self, after:&Self, native:K)
        requires before.signal_actor() == Some(native),
            *lent == before.with_actor(None), *after == lent.with_actor(Some(native)),
        ensures *before == *after,
    {}

    pub(super) fn lend(&mut self) -> (native:K)
        requires old(self).signal_schedule() is Some,
        ensures *final(self) == old(self).with_actor(None),
            signals::extended(old(self),final(self),0),
            signals::child_observation(&native) == old(self).child_observation(),
            old(self).signal_actor() == Some(native),
            old(self).chronology() == native.chronology(),
            final(self).signal_actor() is None,
            old(self).signal_schedule() == Some(native.schedule()),
            final(self).signal_schedule() is None,
    {
        self.native.take().unwrap()
    }

    pub(super) fn resume(&mut self,native:K)
        requires old(self).signal_schedule() is None,
        ensures *final(self) == old(self).with_actor(Some(native)), signals::extended(old(self),final(self),0),
            final(self).child_observation() == signals::child_observation(&native),
            final(self).signal_actor() == Some(native),
            final(self).chronology() == native.chronology(),
            final(self).signal_schedule() == Some(native.schedule()),
    {
        self.native = Some(native);
    }
}

impl<K:Kernel,const MUSL:bool> SignalIo for LinuxSignalIo<K,MUSL> {
    type Mask = Mask;
    type Child = Action;
    type Error = Error;
    type Event = Call;

    closed spec fn chronology(&self) -> Seq<Observation> { self.native->Some_0.chronology() }
    closed spec fn start(event:Call) -> nat { event.start }
    open spec fn recorded(call:Call,prior:Seq<Observation>,log:Seq<Observation>) -> bool {
        observed(crate::native_task::linked(MUSL),call,prior,log)
    }
    closed spec fn observations(&self) -> Seq<Call> { self.calls@ }
    closed spec fn reply(call:Call) -> Reply<Mask,Action,Error> {
        match (call.input,call.raw) {
            (Input::Mask(m),Observation::Mask(r,_,_)) if r.how == 0 && r.copy_previous =>
                Reply::Block(m,call.returned_mask(Self::linked())),
            (Input::Action(a),Observation::Action(r,_,_))
                if r.signal == 17 && r.collect && a == raw_sigaction::default_input() =>
                Reply::Default(call.returned_action(Self::linked())),
            (Input::Action(a),Observation::Action(r,_,_)) if r.signal == 17 && !r.collect =>
                Reply::Reinstall(a,call.report()),
            (Input::Mask(m),Observation::Mask(r,_,_)) if r.how == 2 && !r.copy_previous =>
                Reply::SetMask(m,call.report()),
            _ => Reply::Other,
        }
    }
    closed spec fn members(mask:Mask) -> ISet<i32> { effective(mask.members(),MUSL) }
    open spec fn restorable(entry:Mask) -> ISet<i32> { effective(saved_member_set(entry.members(),MUSL),MUSL) }
    open spec fn saved_child(prior:KernelAction) -> Action {
        raw_sigaction::observed_action(crate::native_task::linked(MUSL),prior,Restorer::Absent)
    }
    open spec fn installed_child(action:Action) -> KernelAction { applied(MUSL,action) }
    open spec fn default_disposition() -> KernelAction { applied(MUSL,raw_sigaction::default_input()) }
    closed spec fn child_observation(&self) -> (Mask,KernelAction) { signals::child_observation(&self.native->Some_0) }
    closed spec fn mask_effect(event:Call) -> Option<MaskChange> { event.mask_change() }
    closed spec fn mask_cut(event:Call) -> (Mask,Mask) { event.masks }
    closed spec fn signal_schedule(&self) -> Option<Schedule> {
        match self.native { Some(native) => Some(native.schedule()), None => None }
    }
    open spec fn schedule_cut(event:Call) -> (Schedule,Schedule) { event.schedules() }

    fn block(&mut self,watched:&Mask) -> Result<Mask,Error> {
        let target = Self::target();
        let native = self.native.as_mut().unwrap();
        let ghost start = *native;
        let (reply,_) = native.sigprocmask(target,0,*watched,true);
        proof { raw_signals::mask_members(target,start.blocked(),0,*watched,true); }
        let ghost call = receipt(&start,native,Input::Mask(*watched));
        proof { place(Self::linked(),call,start.chronology(),native.chronology()); }
        self.calls = Ghost(self.calls@.push(call));
        match reply { Ok(mask) => Ok(mask.unwrap()), Err(e) => Err(Error::Os(e)) }
    }

    fn default_child(&mut self) -> Result<Action,Error> {
        let target = Self::target();
        let native = self.native.as_mut().unwrap();
        let ghost start = *native;
        let action = default_action();
        let (reply,_) = native.sigaction(target,17,action,Some(action));
        let ghost call = receipt(&start,native,Input::Action(action));
        proof { place(Self::linked(),call,start.chronology(),native.chronology()); }
        self.calls = Ghost(self.calls@.push(call));
        proof {
            assert(applied(false,raw_sigaction::default_input()).flags & 3u64 == 0) by(compute_only);
            assert(applied(true,raw_sigaction::default_input()).flags & 3u64 == 0) by(compute_only);
        }
        match reply { Ok(action) => Ok(action.unwrap()), Err(e) => Err(Error::Os(e)) }
    }

    fn restore_child(&mut self,child:&Action) -> Result<(),Error> {
        let target = Self::target();
        let native = self.native.as_mut().unwrap();
        let ghost start = *native;
        let (reply,_) = native.sigaction(target,17,*child,None);
        let ghost call = receipt(&start,native,Input::Action(*child));
        proof { place(Self::linked(),call,start.chronology(),native.chronology()); }
        self.calls = Ghost(self.calls@.push(call));
        match reply { Ok(_) => Ok(()), Err(e) => Err(Error::Os(e)) }
    }

    fn restore_mask(&mut self,mask:&Mask) -> Result<(),Error> {
        let target = Self::target();
        let native = self.native.as_mut().unwrap();
        let ghost start = *native;
        let (reply,_) = native.sigprocmask(target,2,*mask,false);
        proof { raw_signals::mask_members(target,start.blocked(),2,*mask,false); }
        let ghost call = receipt(&start,native,Input::Mask(*mask));
        proof { place(Self::linked(),call,start.chronology(),native.chronology()); }
        self.calls = Ghost(self.calls@.push(call));
        match reply { Ok(_) => Ok(()), Err(e) => Err(Error::Os(e)) }
    }
}

spec fn receipt<K:Kernel>(before:&K,after:&K,input:Input) -> Call {
    Call { start:before.chronology().len(),input,raw:after.chronology().last(),previous:before.disposition(17),
        masks:(before.blocked(),after.blocked()),schedules:(before.schedule(),after.schedule()) }
}

pub(super) proof fn watches_child<K:Kernel,const MUSL:bool>()
    ensures LinuxSignalIo::<K,MUSL>::members(crate::native_delivery::watched_mask()).contains(17),
{
    crate::native_delivery::watched_mask_members();
}

// Instantiate the production driver against the raw calling thread.
fn round_trip<K:Kernel,const MUSL:bool>(kernel:K,watched:&Mask)
    -> (Result<(),Error>,signals::SignalRestoration<Error>)
{
    let mut io = LinuxSignalIo::<K,MUSL>::new(kernel);
    match signals::block(&mut io,watched) {
        Err((error,restoration)) => (Err(error),restoration),
        Ok((mask,action)) => (Ok(()),signals::restore(&mut io,&mask,&action)),
    }
}

// A caller who installed the action through this libc gets its original
// kernel disposition back, except when reinstalling the saved action fails.
pub(crate) proof fn disposition_after_return<K:Kernel,const MUSL:bool>(
    prior:&LinuxSignalIo<K,MUSL>, after:&LinuxSignalIo<K,MUSL>, input:Action, result:signals::SignalRestoration<Error>,
)
    requires signals::returned_child(prior,after,result),
        prior.child_observation().1 == applied(MUSL,input),
    ensures after.child_observation().1 == match result {
        signals::SignalRestoration::Attempted { disposition:Err(_), .. } => applied(MUSL,raw_sigaction::default_input()),
        _ => prior.child_observation().1,
    },
{
    raw_sigaction::restore_round_trip(crate::native_task::linked(MUSL),input,Restorer::Absent);
}


} // verus!
