//! Refine the returning Linux signal setup and restoration calls.

use crate::native_delivery::Mask;
use crate::native_fcntl::Target;
use crate::native_wait::Error;
pub(super) use crate::raw_sigaction::Action;
use crate::raw_sigaction::Restorer;
use crate::raw_signals::{effective, saved as saved_member_set};
use crate::signals::{self, KernelAction, MaskChange, Phase, SignalIo};
use crate::wake::{Observation, Schedule, Scheduled, Timeline};
use crate::{raw_sigaction, raw_signals};
use vstd::{iset::ISet, prelude::*};

mod libc {
    include!(concat!(env!("NATIVE_SIGNALS"), "/constants.rs"));
}
use libc::{SIG_BLOCK, SIG_DFL, SIG_SETMASK, SIG_UNBLOCK, SIGCHLD};

macro_rules! checked {
    ($kernel:ident, $call:expr) => {{
        let raw = $call;
        check($kernel, raw)
    }};
}

#[allow(unused_macros)] // Erased on the second Verus pass.
macro_rules! next_call {
    ($io:ident,$kernel:ident) => {
        verus_proof_expr!({
            let calls=final($io).calls();
            &&& final($io).available()
            &&& old($io).signal_schedule() == Some(calls.last().schedules.0)
            &&& final($io).signal_schedule() == Some(calls.last().schedules.1)
            &&& calls.drop_last() =~= old($io).calls() && calls.len() == old($io).calls().len()+1
            &&& observed(crate::native_task::linked($kernel::musl()),calls.last(),old($io).history(),final($io).history())
        })
    };
}

verus! {

#[derive(Clone, Copy)]
pub(super) enum Request { Mask(i32, Mask, bool), Child(i32, Action, bool) }

pub(super) enum Effect {
    Mask { pending: ISet<i32>, saved:Option<Mask> },
    Child { pending: ISet<i32>, previous: Option<Action> },
}

pub(super) struct Call {
    pub request: Request,
    pub result: Result<Effect,i32>,
    pub masks: (Mask,Mask),
    pub schedules: (Schedule,Schedule),
}

impl Call {
    pub(super) closed spec fn mask_change(self) -> Option<MaskChange> {
        match self.result {
            Ok(Effect::Mask { pending, .. }) => Some(MaskChange {
                pending, before:self.masks.0.members(), after:self.masks.1.members(),
            }),
            _ => None,
        }
    }

    // The disposition's immediate effect, before any new arrival.
    pub(super) open spec fn disposition_pending(self) -> Option<ISet<i32>> {
        match (self.request,self.result) {
            (Request::Child(signal,action,_),Ok(Effect::Child { pending, .. })) =>
                Some(raw_sigaction::purged(signal,action.sa_sigaction,pending)),
            _ => None,
        }
    }
}

spec fn raw_report(call: Call) -> Result<(), i32> {
    match call.result { Ok(_) => Ok(()), Err(errno) => Err(errno) }
}

spec fn report(call: Call) -> Result<(), Error> {
    match call.result { Ok(_) => Ok(()), Err(errno) => Err(Error::Os(errno)) }
}

pub(super) open spec fn raw(call: Call) -> i32 { if call.result is Ok { 0 } else { -1i32 } }

pub(super) open spec fn child_default() -> Action {
    Action { sa_sigaction:SIG_DFL, sa_flags:0, sa_restorer:Restorer::Absent, sa_mask:Mask { word:0 } }
}

pub(super) open spec fn applied(musl:bool, action:Action) -> KernelAction {
    raw_sigaction::accepted(raw_sigaction::installed(crate::native_task::linked(musl),action))
}

// One public libc report denotes a contiguous suffix of this thread's
// raw observations. Musl may unblock its private signals before installing
// a handler. It does not change the origin of the action's receipt.
pub(super) open spec fn observed(target:Target, call:Call, prior:Seq<Observation>, log:Seq<Observation>) -> bool {
    let step = log.last();
    let word = match call.result { Ok(_) => 0int, Err(e) => -(e as int) };
    &&& prior.len() < log.len()
    &&& call.result matches Err(e) ==> 1 <= e <= 4095
    &&& match call.request {
        Request::Mask(how,input,save) => {
            &&& log == prior.push(step)
            &&& step matches Observation::Mask(request,raw,sample)
                && request == raw_signals::mask_call(target,how,input,save) && raw == word
                && (call.result matches Ok(effect) ==> effect matches Effect::Mask { pending, saved }
                    && (saved is Some) == save && pending == sample.signals)
        },
        Request::Child(sig,input,save) => {
            let first = log[prior.len() as int];
            &&& log == prior.push(step) || (target is Musl && input.sa_sigaction > 1
                && (first matches Observation::Mask(request,_,_)
                    && request == raw_signals::mask_call(target,1,crate::signals::private_unmask(),false))
                && log == prior.push(first).push(step))
            &&& step matches Observation::Action(request,raw,sample)
                && request == raw_sigaction::action_call(target,sig,input,save) && raw == word
                && (call.result matches Ok(effect) ==> effect matches Effect::Child { pending, previous }
                    && (previous is Some) == save && pending == sample.signals)
        }
    }
}

pub(super) trait Linux {
    spec fn available(&self) -> bool;
    spec fn calls(&self) -> Seq<Call>;
    spec fn history(&self) -> Seq<Observation>;
    spec fn signal_schedule(&self) -> Option<Schedule>;
    spec fn unread_errno(&self) -> bool;
    spec fn musl() -> bool;
    spec fn child_observation(&self) -> (Mask, KernelAction);

    fn sigemptyset(&mut self, set: &mut Mask)
        requires old(self).available(),
        ensures final(self).available(), final(set).word == 0, final(set).members() =~= ISet::empty(),
            final(self).calls() == old(self).calls(), final(self).unread_errno() == old(self).unread_errno(),
            final(self).child_observation() == old(self).child_observation(),
            final(self).history() == old(self).history(),
            final(self).signal_schedule() == old(self).signal_schedule(),
        no_unwind;

    fn sigprocmask(&mut self, how: i32, set: &Mask, out: &mut Option<Mask>) -> (returned: i32)
        requires old(self).available(), how == SIG_BLOCK || how == SIG_UNBLOCK || how == SIG_SETMASK,
        ensures next_call!(self,Self),
            ({
                let call = final(self).calls().last();
                &&& final(self).child_observation().1 == old(self).child_observation().1
                &&& call.request == Request::Mask(how, *set, (*old(out)) is Some)
                &&& call.masks == (old(self).child_observation().0,final(self).child_observation().0)
                &&& returned == raw(call)
                &&& final(self).unread_errno() == (call.result is Err)
                &&& match call.result {
                    Ok(Effect::Mask { saved, .. }) => {
                        let change = call.mask_change()->Some_0;
                        &&& saved == *final(out)
                        &&& (saved is Some) == ((*old(out)) is Some)
                        &&& (saved matches Some(mask) ==> mask.members() =~= saved_member_set(change.before, Self::musl()))
                        &&& (how == SIG_BLOCK ==> change.after == change.before.union(effective(set.members(),Self::musl())))
                        &&& (how == SIG_UNBLOCK ==> change.after == change.before.difference(effective(set.members(),Self::musl())))
                        &&& (how == SIG_SETMASK ==> change.after == effective(set.members(),Self::musl()))
                    },
                    Err(_) => call.masks.1 == call.masks.0,
                    _ => false,
                }
            }),
        no_unwind;

    fn sigaction(&mut self, signal: i32, action: &Action, out: &mut Option<Action>) -> (returned: i32)
        requires old(self).available(), signal == SIGCHLD,
        ensures next_call!(self,Self),
            signals::can_wait(old(self).child_observation()) ==>
                crate::wake::at_action(old(self).signal_schedule()->Some_0,final(self).history().last()),
            action.sa_sigaction <= 1 ==> final(self).child_observation().0 == old(self).child_observation().0,
            ({
                let call = final(self).calls().last();
                &&& final(self).child_observation().1 == if returned == 0 {
                    applied(Self::musl(),*action)
                } else { old(self).child_observation().1 }
                &&& call.request == Request::Child(signal, *action, (*old(out)) is Some)
                &&& call.masks == (old(self).child_observation().0,final(self).child_observation().0)
                &&& returned == raw(call)
                &&& final(self).unread_errno() == (call.result is Err)
                &&& match call.result {
                    Ok(Effect::Child { previous, .. }) =>
                        *final(out) == previous && raw_sigaction::projected(crate::native_task::linked(Self::musl()),
                            0,old(self).child_observation().1,*old(out)) == Ok(previous),
                    Err(_) => true,
                    _ => false,
                }
            }),
        no_unwind;

    fn read_errno(&mut self) -> (errno: i32)
        requires old(self).available(), old(self).unread_errno(),
        ensures final(self).available(), final(self).calls() == old(self).calls(), !final(self).unread_errno(),
            old(self).calls().last().result == Err(errno),
            final(self).child_observation() == old(self).child_observation(),
            final(self).history() == old(self).history(),
            final(self).signal_schedule() == old(self).signal_schedule(),
        no_unwind;
}

// A single calling-thread kernel receipt supplies both the libc result and
// the observation consumed by the production signal methods.
pub(super) struct Bound<K: raw_sigaction::Kernel, const MUSL: bool> {
    native: Option<K>,
    log: Ghost<Seq<Call>>,
    errno: Option<i32>,
}

impl<K: raw_sigaction::Kernel,const MUSL:bool> Bound<K,MUSL> {
    pub(super) fn new(native:K) -> (r:Self)
        ensures r.available(), r.calls().len() == 0, r.history() == native.chronology(),
            r.child_observation() == signals::child_observation(&native),
    {
        Bound { native:Some(native),log:Ghost(Seq::empty()),errno:None }
    }

    fn target(&self) -> (t:Target)
        ensures t == crate::native_task::linked(MUSL),
        no_unwind
    {
        if MUSL { Target::Musl(crate::native_task::HOST) } else { Target::Gnu(crate::native_task::HOST) }
    }
}

impl<K:raw_sigaction::Kernel,const MUSL:bool> Linux for Bound<K,MUSL> {
    closed spec fn available(&self) -> bool { self.native is Some }
    closed spec fn signal_schedule(&self) -> Option<Schedule> {
        match self.native { Some(native) => Some(native.schedule()), None => None }
    }
    closed spec fn calls(&self) -> Seq<Call> { self.log@ }
    closed spec fn history(&self) -> Seq<Observation> { self.native->Some_0.chronology() }
    closed spec fn unread_errno(&self) -> bool {
        self.errno matches Some(e) && self.log@.last().result == Err(e)
    }
    open spec fn musl() -> bool { MUSL }
    closed spec fn child_observation(&self) -> (Mask, KernelAction) {
        signals::child_observation(&self.native->Some_0)
    }

    fn sigemptyset(&mut self, set: &mut Mask) {
        *set = zeroed();
        proof { set.empty(); }
    }

    fn sigprocmask(&mut self,how:i32,set:&Mask,out:&mut Option<Mask>) -> i32 {
        let target = self.target();
        let copy = out.is_some();
        let Some(native) = &mut self.native else { unreachable!() };
        let ghost before = native.blocked();
        let ghost start = native.schedule();
        let (result,pending) = raw_signals::change_mask(native,target,how,*set,copy);
        proof { raw_signals::mask_members(target,before,how,*set,copy); }
        let ghost after = native.blocked();
        let (value,error,detail) = match result {
            Ok(previous) => {
                *out = previous;
                (0,None,Ghost(Ok(Effect::Mask { pending:pending@.signals,saved:previous })))
            },
            Err(errno) => (-1,Some(errno),Ghost(Err(errno))),
        };
        self.log = Ghost(self.log@.push(Call { request:Request::Mask(how,*set,copy),result:detail@,
            schedules:(start,native.schedule()),masks:(before,after) }));
        self.errno = error;
        value
    }

    fn sigaction(&mut self,signal:i32,action:&Action,out:&mut Option<Action>) -> i32 {
        let target = self.target();
        let copy = out.is_some();
        let Some(native) = &mut self.native else { unreachable!() };
        let ghost before = native.blocked();
        let ghost start = native.schedule();
        let (result,pending) = raw_sigaction::change_action(native,target,signal,*action,*out);
        let (value,error,detail) = match result {
            Ok(previous) => {
                *out = previous;
                (0,None,Ghost(Ok(Effect::Child { pending:pending@.signals,previous })))
            },
            Err(errno) => (-1,Some(errno),Ghost(Err(errno))),
        };
        self.log = Ghost(self.log@.push(Call { request:Request::Child(signal,*action,copy),result:detail@,
            schedules:(start,native.schedule()),masks:(before,native.blocked()) }));
        self.errno = error;
        value
    }

    fn read_errno(&mut self) -> i32 {
        let e = saved(self.errno);
        self.errno = None;
        e
    }
}

// Used only for initialized out storage. None encodes a null out pointer.
fn zeroed() -> (r:Mask) ensures r.word == 0, no_unwind { Mask { word: 0 } }

fn zero_action() -> (r: Action)
    ensures r.sa_flags == 0, r.sa_restorer is Absent,
{
    Action { sa_sigaction: 0, sa_mask: zeroed(), sa_flags: 0, sa_restorer: Restorer::Absent }
}

fn saved<T>(slot: Option<T>) -> (r: T)
    requires slot is Some,
    ensures Some(r) == slot,
    no_unwind
{
    match slot { Some(value) => value, None => unreachable!() }
}

mod io {
    use super::*;
    pub(super) type Error = crate::native_wait::Error;

    // std stores an OS error's number and raw_os_error returns that number.
    pub(super) fn from_raw_os_error(errno: i32) -> (error: Error)
        ensures error == Error::Os(errno),
        no_unwind
    { Error::Os(errno) }
}

fn check_errno<K: Linux>(kernel: &mut K, result: i32) -> (r: Result<(), i32>)
    requires old(kernel).available(), result == raw(old(kernel).calls().last()),
        old(kernel).unread_errno() == (result < 0),
    ensures final(kernel).available(), r == raw_report(old(kernel).calls().last()),
        final(kernel).calls() == old(kernel).calls(), !final(kernel).unread_errno(),
        final(kernel).child_observation() == old(kernel).child_observation(),
        final(kernel).history() == old(kernel).history(),
        final(kernel).signal_schedule() == old(kernel).signal_schedule(),
    no_unwind
{ include!(concat!(env!("NATIVE_SIGNALS"), "/check_errno.rs")) }

fn check<K: Linux>(kernel: &mut K, result: i32) -> (r: Result<(), io::Error>)
    requires old(kernel).available(), result == raw(old(kernel).calls().last()),
        old(kernel).unread_errno() == (result < 0),
    ensures final(kernel).available(), r == report(old(kernel).calls().last()),
        final(kernel).calls() == old(kernel).calls(), !final(kernel).unread_errno(),
        final(kernel).child_observation() == old(kernel).child_observation(),
        final(kernel).history() == old(kernel).history(),
        final(kernel).signal_schedule() == old(kernel).signal_schedule(),
{ include!(concat!(env!("NATIVE_SIGNALS"), "/check.rs")) }

spec fn returned_mask(call: Call) -> Result<Mask, Error> {
    match call.result { Ok(Effect::Mask { saved:Some(mask), .. }) => Ok(mask), Err(e) => Err(Error::Os(e)), _ => arbitrary() }
}

spec fn returned_action(call: Call) -> Result<Action, Error> {
    match call.result { Ok(Effect::Child { previous:Some(previous), .. }) => Ok(previous), Err(e) => Err(Error::Os(e)), _ => arbitrary() }
}

type Stage = Phase<Mask, Action, io::Error>;

// Interpret the observed calls. This is the adapter's only phase state.
spec fn replay(start: Stage, calls: Seq<Call>) -> Stage
    decreases calls.len()
{
    if calls.len() == 0 { start } else {
        let step = calls.last();
        let prior = replay(start, calls.drop_last());
        match (prior, step.request) {
            (Phase::Setup(watched), Request::Mask(SIG_BLOCK, input, true)) if watched == input =>
                match returned_mask(step) { Ok(mask) => Phase::Blocked(mask), Err(e) => Phase::BlockFailed(e) },
            (Phase::Blocked(mask), Request::Child(SIGCHLD, action, true)) if action == child_default() =>
                match returned_action(step) { Ok(child) => Phase::Ready(mask, child), Err(e) => Phase::SetupFailed(mask, e) },
            (Phase::Ready(mask, child), Request::Child(SIGCHLD, input, false)) if child == input =>
                Phase::ChildRestoreAttempted(mask, child, report(step)),
            (Phase::SetupFailed(mask, e), Request::Mask(SIG_SETMASK, input, false)) if mask == input =>
                Phase::RollbackAttempted(mask, e, report(step)),
            (Phase::ChildRestoreAttempted(mask, child, r), Request::Mask(SIG_SETMASK, input, false)) if mask == input =>
                Phase::RestoreAttempted(mask, child, r, report(step)),
            _ => prior,
        }
    }
}

proof fn never_lends(start:Stage,calls:Seq<Call>)
    requires !(start is Supervising),
    ensures !(replay(start,calls) is Supervising),
    decreases calls.len(),
{
    if calls.len() > 0 { never_lends(start,calls.drop_last()); }
}

pub(super) struct LinuxSignalIo<K: Linux> { kernel: K, watched: Ghost<Mask> }

impl<K:raw_sigaction::Kernel,const MUSL:bool> LinuxSignalIo<Bound<K,MUSL>> {
    pub(super) closed spec fn signal_actor(&self) -> Option<K> { self.kernel.native }

    pub(super) fn lend(&mut self) -> (native:K)
        requires !(old(self).phase() is Supervising),
        ensures final(self).phase() is Supervising,
            signals::extended(old(self),final(self),0),
            signals::phase_at(final(self),final(self).observations().len() as int) == old(self).phase(),
            signals::child_observation(&native) == old(self).child_observation(),
            old(self).signal_actor() == Some(native),
            old(self).chronology() == native.chronology(),
            final(self).signal_actor() is None,
            old(self).signal_schedule() == Some(native.schedule()),
            final(self).signal_schedule() is None,
    {
        self.kernel.native.take().unwrap()
    }

    pub(super) fn resume(&mut self,native:K)
        requires old(self).phase() is Supervising,
        ensures signals::extended(old(self),final(self),0),
            final(self).phase() == signals::phase_at(old(self),old(self).observations().len() as int),
            final(self).child_observation() == signals::child_observation(&native),
            final(self).signal_actor() == Some(native),
            final(self).chronology() == native.chronology(),
            final(self).signal_schedule() == Some(native.schedule()),
    {
        proof {
            never_lends(self.starting_phase(),self.kernel.calls());
            assert(self.kernel.native is None);
        }
        self.kernel.native = Some(native);
    }
}

impl<K: Linux> SignalIo for LinuxSignalIo<K> {
    type Mask = Mask;
    type Child = Action;
    type Error = io::Error;

    type Event = Call;

    closed spec fn chronology(&self) -> Seq<Observation> { self.kernel.history() }
    open spec fn recorded(call:Call,prior:Seq<Observation>,log:Seq<Observation>) -> bool {
        observed(crate::native_task::linked(K::musl()),call,prior,log)
    }
    closed spec fn observations(&self) -> Seq<Call> { self.kernel.calls() }
    closed spec fn starting_phase(&self) -> Stage { Phase::Setup(self.watched@) }
    closed spec fn replay(start:Stage, events:Seq<Call>) -> Stage { replay(start,events) }
    closed spec fn phase(&self) -> Stage {
        if self.kernel.available() { replay(self.starting_phase(), self.kernel.calls()) } else { Phase::Supervising }
    }
    closed spec fn members(mask: Mask) -> ISet<i32> { effective(mask.members(),K::musl()) }
    open spec fn restorable(entry:Mask) -> ISet<i32> { effective(saved_member_set(entry.members(),K::musl()),K::musl()) }
    open spec fn saved_child(prior:KernelAction) -> Action {
        raw_sigaction::observed_action(crate::native_task::linked(K::musl()),prior,Restorer::Absent)
    }
    open spec fn installed_child(action:Action) -> KernelAction { applied(K::musl(),action) }
    open spec fn default_disposition() -> KernelAction { applied(K::musl(),child_default()) }
    closed spec fn child_observation(&self) -> (Mask, KernelAction) { self.kernel.child_observation() }
    closed spec fn mask_effect(event: Call) -> Option<MaskChange> {
        event.mask_change()
    }
    closed spec fn mask_cut(event:Call) -> (Mask,Mask) { event.masks }
    closed spec fn signal_schedule(&self) -> Option<Schedule> { self.kernel.signal_schedule() }
    open spec fn schedule_cut(event:Call) -> (Schedule,Schedule) { event.schedules }

    fn block(&mut self, watched: &Mask) -> Result<Mask, io::Error> {
        block(&mut self.kernel, watched)
    }

    fn default_child(&mut self) -> Result<Action, io::Error> {
        let r = install(&mut self.kernel);
        proof {
            assert(applied(false,child_default()).flags & 3u64 == 0) by(compute_only);
            assert(applied(true,child_default()).flags & 3u64 == 0) by(compute_only);
        }
        r
    }

    fn restore_child(&mut self, child: &Action) -> Result<(), io::Error> {
        restore_child(&mut self.kernel, child)
    }

    fn restore_mask(&mut self, mask: &Mask) -> Result<(), io::Error> {
        restore_mask(&mut self.kernel, mask)
    }
}

fn block<K: Linux>(kernel: &mut K, watched: &Mask) -> (r: Result<Mask, io::Error>)
    requires old(kernel).available(),
    ensures next_call!(kernel,K), !final(kernel).unread_errno(),
        final(kernel).child_observation().1 == old(kernel).child_observation().1,
        r is Ok ==> final(kernel).child_observation().0.members() =~= old(kernel).child_observation().0.members()
            .union(effective(watched.members(),K::musl())),
        ({
            let call = final(kernel).calls().last();
            call.request == Request::Mask(SIG_BLOCK, *watched, true) && r == returned_mask(call)
                && call.masks == (old(kernel).child_observation().0,final(kernel).child_observation().0)
                && (r is Err ==> call.masks.1 == call.masks.0)
                && (r matches Ok(mask) ==> mask.members() == saved_member_set(call.masks.0.members(),K::musl()))
                && (r is Ok ==> call.mask_change() is Some)
        }),
{ include!(concat!(env!("NATIVE_SIGNALS"), "/block.rs")) }

fn install<K: Linux>(kernel: &mut K) -> (r: Result<Action, io::Error>)
    requires old(kernel).available(),
    ensures next_call!(kernel,K), !final(kernel).unread_errno(),
        match r {
            Ok(saved) => saved == raw_sigaction::observed_action(crate::native_task::linked(K::musl()),
                old(kernel).child_observation().1,Restorer::Absent)
                && final(kernel).child_observation().1 == applied(K::musl(),child_default()),
            Err(_) => final(kernel).child_observation().1 == old(kernel).child_observation().1,
        },
        final(kernel).child_observation().0 == old(kernel).child_observation().0,
        ({
            let call = final(kernel).calls().last();
            call.request matches Request::Child(SIGCHLD, input, true) && input == child_default()
                && r == returned_action(call)
                && call.masks == (old(kernel).child_observation().0,final(kernel).child_observation().0)
        }),
        ({
            let call = final(kernel).calls().last();
            call.result matches Ok(Effect::Child { pending, .. }) ==>
                call.disposition_pending() == Some(pending.remove(SIGCHLD))
        }),
{ include!(concat!(env!("NATIVE_SIGNALS"), "/default_child.rs")) }

fn restore_child<K: Linux>(kernel: &mut K, child: &Action) -> (r: Result<(), io::Error>)
    requires old(kernel).available(),
    ensures next_call!(kernel,K), !final(kernel).unread_errno(),
        signals::can_wait(old(kernel).child_observation()) ==>
            crate::wake::at_action(old(kernel).signal_schedule()->Some_0,final(kernel).history().last()),
        final(kernel).child_observation().1 == if r is Ok {
            applied(K::musl(),*child)
        } else { old(kernel).child_observation().1 },
        ({
            let call = final(kernel).calls().last();
            &&& call.request == Request::Child(SIGCHLD, *child, false) && r == report(call)
            &&& call.masks == (old(kernel).child_observation().0,final(kernel).child_observation().0)
        }),

{ include!(concat!(env!("NATIVE_SIGNALS"), "/restore_child.rs")) }

fn restore_mask<K: Linux>(kernel: &mut K, mask: &Mask) -> (r: Result<(), io::Error>)
    requires old(kernel).available(),
    ensures next_call!(kernel,K), !final(kernel).unread_errno(),
        final(kernel).child_observation().1 == old(kernel).child_observation().1,
        ({
            let call = final(kernel).calls().last();
            &&& call.request == Request::Mask(SIG_SETMASK, *mask, false) && r == report(call)
            &&& call.masks == (old(kernel).child_observation().0,final(kernel).child_observation().0)
            &&& call.result matches Ok(Effect::Mask { saved, .. }) ==> saved is None
            &&& call.mask_change() matches Some(change) ==> change.after == effective(mask.members(),K::musl())
            &&& (call.mask_change() is Some) == (r is Ok)
            &&& r is Err ==> call.masks.1 == call.masks.0
        }),
{ include!(concat!(env!("NATIVE_SIGNALS"), "/restore_mask.rs")) }

pub(super) fn start<K: Linux>(kernel: K, Ghost(watched): Ghost<Mask>) -> (io: LinuxSignalIo<K>)
    requires kernel.available(), kernel.calls().len() == 0,
    ensures io.phase() == Phase::Setup(watched), io.chronology() == kernel.history(),
        io.child_observation() == kernel.child_observation(),
{
    LinuxSignalIo { kernel, watched: Ghost(watched) }
}

pub(super) proof fn watches_child<K: raw_sigaction::Kernel,const MUSL:bool>()
    ensures LinuxSignalIo::<Bound<K,MUSL>>::members(crate::native_delivery::watched_mask()).contains(SIGCHLD),
{
    crate::native_delivery::watched_mask_members();
}

// The same instantiated driver is used at launch and during child/parent
// restoration. A child starts at Ready with the pair copied through fork.
fn round_trip_on_native<K:raw_sigaction::Kernel,const MUSL:bool>(kernel:K,watched:&Mask)
    -> (Result<(),io::Error>,signals::SignalRestoration<io::Error>)
{
    round_trip(Bound::<K,MUSL>::new(kernel),watched)
}

fn round_trip<K: Linux>(kernel: K, watched: &Mask) -> (r: (Result<(), io::Error>, signals::SignalRestoration<io::Error>))
    requires kernel.available(), kernel.calls().len() == 0,
{
    let mut io = start(kernel, Ghost(*watched));
    match signals::block(&mut io, watched) {
        Err((error, restoration)) => (Err(error), restoration),
        Ok((mask, action)) => (Ok(()), signals::restore(&mut io, &mask, &action)),
    }
}

// A caller who installed the action through this libc gets its original
// kernel disposition back, except when reinstalling the saved action fails.
pub(crate) proof fn disposition_after_return<K: Linux>(
    prior:&LinuxSignalIo<K>, after:&LinuxSignalIo<K>, input:Action, result:signals::SignalRestoration<Error>,
)
    requires signals::returned_child(prior,after,result),
        prior.child_observation().1 == applied(K::musl(),input),
    ensures after.child_observation().1 == match result {
        signals::SignalRestoration::Attempted { disposition:Err(_), .. } => applied(K::musl(),child_default()),
        _ => prior.child_observation().1,
    },
{
    raw_sigaction::restore_round_trip(crate::native_task::linked(K::musl()),input,Restorer::Absent);
}


} // verus!
