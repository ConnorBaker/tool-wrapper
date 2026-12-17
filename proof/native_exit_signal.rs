//! Effects of the public wait-status signal path on the participating thread.

use crate::child::{Termination, WaitStatus};
use crate::completion::{self, ExitIo, ExitPhase};
use crate::native_commit::Abi;
use crate::native_delivery::{self as abi, Libc, Mask};
use crate::native_task::Current;
use crate::raw_sigaction::{self, Action, Restorer, default_ignores, immutable};
use crate::signals::{self, SignalIo};
use crate::wake::{self, Observation as NativeEvent, PendingSample};
use crate::{native_signals, native_stop, raw_signals};
use vstd::prelude::*;

pub(super) const SIGABRT: i32 = 6;
pub(super) const APP_MASK: u64 = 0xfffffffc7fffffff;

verus! {

pub(super) struct State {
    pub(super) disposition: usize,
    pub(super) blocked: ISet<i32>,
    pub(super) pending: bool,
}

pub(super) enum Observation {
    None,
    Handler(i32),
    Terminated(i32),
    Stopped(i32),
}

pub(super) open spec fn action(state: State, n: i32, job_control: bool) -> Observation {
    if n == 9 { Observation::Terminated(n) }
    else if n == 19 { Observation::Stopped(n) }
    else if state.disposition == 1 || state.disposition == 0 && default_ignores(n) { Observation::None }
    else if state.disposition != 0 { Observation::Handler(n) }
    else if job_control && matches!(n, 20 | 21 | 22) { Observation::Stopped(n) }
    else if matches!(n, 20 | 21 | 22) { Observation::None }
    else { Observation::Terminated(n) }
}

// A selected signal either remains pending or is delivered before control
// returns to this thread. A stopped job can make progress after continuation.
pub(super) open spec fn settled(state: State, n: i32, job_control: bool) -> (State, Observation) {
    if !state.pending || state.blocked.contains(n) && !immutable(n) { (state,Observation::None) }
    else { (State { pending: false, ..state },action(state,n,job_control)) }
}

pub(super) open spec fn blockable(set: ISet<i32>) -> ISet<i32> { set.remove(9).remove(19) }

// The raw operations below are scoped to a valid calling thread, a stable
// process disposition, and the selected signal. A disposition change by a
// handler, ptracer, or another actor lies outside this selected-signal law.
pub(super) trait StateView: native_stop::Kernel {
    spec fn job_control(&self) -> bool;
    spec fn resumed(&self) -> bool;
    spec fn siginterrupt(&self, number: i32) -> bool;
}

pub(super) trait Selected {
    spec fn libc(&self) -> Libc;
    spec fn state(&self, number: i32) -> State;
}

impl<K: StateView + ?Sized> Selected for K {
    open spec fn libc(&self) -> Libc {
        if self.target() is Musl { Libc::Musl } else { Libc::Gnu }
    }

    open spec fn state(&self, number: i32) -> State {
        State { disposition:self.disposition(number).handler, blocked:self.blocked().members(),
            pending:self.pending().contains(number) }
    }
}

pub(super) trait Boundary: StateView + Sized {
    // Retirements and returning caller code can change this thread's live
    // mask, dispositions and pending signals. Earlier kernel observations
    // on the participating thread remain valid. The exit path samples the
    // result only on an ordinary return reaching the propagation arm.
    fn observe_return(&mut self, status: WaitStatus)
        ensures returning_cut(old(self),final(self),status);

    // A returning signal reset reports whether libc installed SIG_DFL.
    // A terminal receipt preserves the prefix through delivery during mask
    // restoration in the SIGABRT path.
    fn reset_default(&mut self,number:i32) -> (r:Option<bool>)
        requires 1<=number<127,
        ensures reset_reply(old(self),final(self),number,r);

    // The initialized singleton mask admits one signal. A successful mask
    // change can deliver an already pending signal before returning.
    fn unblock_exit(&mut self,number:i32) -> (r:Option<()>)
        requires abi::admitted(old(self).libc(),number),
        ensures fixed(old(self),final(self)), unblock_effect(old(self),final(self),number,r is Some);

    // libc raise targets this thread. GNU can deliver during tgkill; musl
    // can also deliver when it restores the private mask around tkill.
    fn raise_exit(&mut self,number:i32) -> (r:Option<Result<(),i32>>)
        requires abi::admitted(old(self).libc(),number),
        ensures raise_reply(old(self),final(self),number,r);

}

pub(super) open spec fn fixed<K: StateView + ?Sized>(before: &K, after: &K) -> bool {
    before.job_control() == after.job_control()
}

pub(super) open spec fn returning_cut<K: StateView + ?Sized>(before: &K, live: &K, status: WaitStatus) -> bool {
    &&& wake::prefix(before.chronology(),live.chronology())
    &&& before.chronology().len() < live.chronology().len()
    &&& live.chronology().last() == NativeEvent::ExitCut(status)
}

pub(super) open spec fn unchanged<K: StateView + ?Sized>(before: &K, after: &K, n: i32) -> bool {
    fixed(before,after) && before.state(n) == after.state(n) && before.chronology() == after.chronology()
}

pub(super) open spec fn can_return(observation: Observation, resumed: bool) -> bool {
    !(observation is Terminated) && (observation is Stopped ==> resumed)
}

pub(super) open spec fn observed(effect:Observation, resumed:bool, returned:bool) -> bool {
    if returned { can_return(effect,resumed) } else { effect is Terminated }
}

pub(super) open spec fn private_event<K: StateView + ?Sized>(actor:&K, n:i32, how:i32, set:Mask, event:NativeEvent) -> bool {
    &&& event matches NativeEvent::PrivateMask(call,_,signal,raw)
    &&& call == raw_signals::raw_call(actor.target(),how,set,how == 0)
    &&& signal == n && -4095 <= raw <= 0 && (how == 0 ==> raw == 0)
}

pub(super) open spec fn protected<K:StateView>(before:&K, after:&K, n:i32, word:u64, middle:NativeEvent) -> bool {
    let prior = before.chronology();
    let log = after.chronology();
    let entry = log[prior.len() as int];
    &&& log == prior.push(entry).push(middle).push(log.last())
    &&& private_event(before,n,0,Mask { word },entry)
    &&& private_event(before,n,2,before.blocked(),log.last())
    &&& after.blocked().members() == if log.last()->PrivateMask_3 == 0 { before.blocked().members() }
        else { blockable(before.blocked().members().union((Mask { word }).members())) }
}

// Unused argument positions are canonical padding in the receipt.
pub(super) open spec fn thread_request<K: StateView + ?Sized>(io: &K, n: i32) -> (i64,[i64;6]) {
    let arm = io.target().abi() is Arm;
    if io.libc() is Gnu {
        (if arm { 131 } else { 234 }, [io.caller() as i64,io.caller_tid() as i64,n as i64,0,0,0])
    } else {
        (if arm { 130 } else { 200 }, [io.caller_tid() as i64,n as i64,0,0,0,0])
    }
}

pub(super) open spec fn sent_to_caller<K: StateView + ?Sized>(before: &K, n: i32, event: NativeEvent, succeeded: bool) -> bool {
    &&& event matches NativeEvent::ExitSend(call)
    &&& (call.number,call.args) == thread_request(before,n)
    &&& -4095 <= call.raw <= 0
    &&& succeeded == (call.raw == 0)
}

pub(super) open spec fn sends<K: StateView + ?Sized>(before: &K, after: &K, n: i32, succeeded: bool, returned:bool) -> bool {
    let step = send(before.state(n),n,before.job_control(),succeeded);
    let event = after.chronology().last();
    &&& after.state(n) == step.0
    &&& after.chronology() == before.chronology().push(event)
    &&& sent_to_caller(before,n,event,succeeded)
    &&& observed(step.1, after.resumed(),returned)
}

pub(super) open spec fn send(state: State, n: i32, job_control: bool, succeeded: bool) -> (State, Observation) {
    if succeeded { settled(State { pending: true, ..state },n,job_control) }
    else { (state,Observation::None) }
}

pub(super) open spec fn delivery_at_mask<K: StateView + ?Sized>(before: &K, after: &K, n: i32, sample: PendingSample, returned:bool) -> bool {
    delivery(before.state(n),after,n,sample,before.job_control(),returned)
}

pub(super) open spec fn delivery<K: StateView + ?Sized>(prior: State, after: &K, n: i32, sample: PendingSample, job_control:bool, returned:bool) -> bool {
    let at = State { pending:sample.signals.contains(n), blocked:after.blocked().members(), ..prior };
    let (value,event) = settled(at,n,job_control);
    &&& prior.pending && prior.blocked.contains(n) ==> at.pending
    &&& value.pending ==> after.state(n).pending
    &&& after.state(n).pending ==> at.blocked.contains(n)
    &&& observed(event,after.resumed(),returned)
}

pub(super) open spec fn unblock_effect<K: StateView>(before: &K, after: &K, n: i32, returned:bool) -> bool {
    let step = after.chronology().last();
    let blocked = before.blocked().members();
    &&& after.chronology() == before.chronology().push(step)
    &&& step matches NativeEvent::Mask(call,word,sample)
    &&& exists|only:Mask| call == #[trigger] raw_signals::mask_call(before.target(),1,only,false)
        && only.members() == ISet::empty().insert(n)
    &&& call.input.members() == ISet::empty().insert(n)
    &&& -4095 <= word <= 0
    &&& after.blocked().members() == if word == 0 { blocked.remove(n) } else { blocked }
    &&& after.disposition(n) == before.disposition(n)
    &&& delivery_at_mask(before,after,n,sample,returned)
}

pub(super) open spec fn sampled_pending(n: i32, at: PendingSample, succeeded: bool) -> bool {
    if succeeded { raw_sigaction::purged(n,0,at.signals).contains(n) } else { at.signals.contains(n) }
}

pub(super) open spec fn default_request(libc: Libc, n: i32, interrupted: bool) -> Action {
    Action { sa_sigaction: 0, sa_restorer: Restorer::Absent,
        sa_flags: if libc is Gnu && interrupted { 0 } else { 0x10000000 },
        sa_mask: Mask { word: if libc is Gnu { 1u64 << ((n - 1) as u32) } else { 0 } },
    }
}

pub(super) open spec fn reset_event<K: StateView>(before: &K, n: i32, input: Action, succeeded: bool, event: NativeEvent) -> bool {
    &&& event matches NativeEvent::Action(call,word,_)
    &&& call == raw_sigaction::action_call(before.target(),n,input,true)
    &&& -4095 <= word <= 0
    &&& succeeded == (word == 0)
    &&& immutable(n) ==> word == -22
}

pub(super) open spec fn reset_disposition(before: State, succeeded: bool) -> usize {
    if succeeded { 0 } else { before.disposition }
}

pub(super) open spec fn reset_effect<K: StateView>(before: &K, after: &K, n: i32, succeeded: bool, returned:bool) -> bool {
    &&& fixed(before,after)
    &&& !returned ==> n == SIGABRT
    &&& if !abi::admitted(before.libc(),n) {
        !succeeded && unchanged(before,after,n)
    } else {
        let native = after.chronology()[before.chronology().len() + (if n == SIGABRT { 1int } else { 0int })];
        &&& reset_event(before,n,default_request(before.libc(),n,before.siginterrupt(n)),succeeded,native)
        &&& before.state(n).blocked.contains(n) && before.state(n).pending
            ==> native->Action_2.signals.contains(n)
        &&& if n == SIGABRT {
            let restored = after.chronology().last()->PrivateMask_1;
            let disposition = reset_disposition(before.state(n),succeeded);
            let pending = sampled_pending(n,native->Action_2,succeeded);
            let state = State { disposition, pending, blocked:blockable(before.state(n).blocked.union((Mask{word:u64::MAX}).members())) };
            &&& protected(before,after,n,u64::MAX,native)
            &&& after.state(n).disposition == disposition
            &&& delivery(state,after,n,restored,before.job_control(),returned)
        } else {
            let state = before.state(n);
            &&& after.chronology() == before.chronology().push(native)
            &&& after.state(n).blocked == state.blocked
            &&& after.state(n).disposition == reset_disposition(state,succeeded)
            &&& state.blocked.contains(n) && sampled_pending(n,native->Action_2,succeeded)
                ==> after.state(n).pending
        }
    }
}

pub(super) open spec fn reset_reply<K:StateView>(before:&K,after:&K,n:i32,r:Option<bool>) -> bool {
    match r {
        Some(ok) => reset_effect(before,after,n,ok,true),
        None => reset_effect(before,after,n,false,false) || reset_effect(before,after,n,true,false),
    }
}

// On success the selected pending signal has to be considered at the
// unmask boundary. A terminating action leaves no returning mask receipt.
pub(super) proof fn terminal_at_unblock<K: StateView>(before: &K, after: &K, n: i32)
    requires unblock_effect(before,after,n,true),
        before.state(n).pending && before.state(n).blocked.contains(n)
            || after.chronology().last()->Mask_2.signals.contains(n),
        action(before.state(n),n,before.job_control()) is Terminated,
    ensures after.chronology().last()->Mask_1 != 0,
{}

pub(super) open spec fn musl_sends<K: StateView>(before: &K, after: &K, n: i32, succeeded: bool, returned:bool) -> bool {
    let initial = before.state(n);
    let entry = after.chronology()[before.chronology().len() as int]->PrivateMask_1;
    let start = State { blocked: blockable(initial.blocked.union((Mask { word: APP_MASK }).members())),
        pending:entry.signals.contains(n), ..initial };
    let (pending, sent) = send(start,n,before.job_control(),succeeded);
    let request = after.chronology()[before.chronology().len()+1int];
    let prior = before.chronology();
    let log = after.chronology();
    let block = log[prior.len() as int];
    &&& initial.pending && initial.blocked.contains(n) ==> start.pending
    &&& (settled(start,n,before.job_control()).1 is Terminated) == (!returned && log.len() == prior.len()+1)
    &&& after.state(n).disposition == initial.disposition
    &&& if !returned && log.len() <= prior.len()+2 {
        &&& private_event(before,n,0,Mask {word:APP_MASK},block)
        &&& after.state(n).blocked == start.blocked
        &&& log == prior.push(block)
            || log == prior.push(block).push(request) && succeeded && sent_to_caller(before,n,request,true)
                && send(start,n,before.job_control(),true).1 is Terminated
    } else {
        &&& protected(before,after,n,APP_MASK,request)
        &&& sent_to_caller(before,n,request,succeeded)
        &&& !(sent is Terminated)
        &&& delivery(pending,after,n,after.chronology().last()->PrivateMask_1,before.job_control(),returned)
    }
}

pub(super) open spec fn raise_effect<K: StateView>(before: &K, after: &K, n: i32, succeeded: bool, returned:bool) -> bool {
    &&& fixed(before,after)
    &&& if before.libc() is Gnu { sends(before,after,n,succeeded,returned) } else { musl_sends(before,after,n,succeeded,returned) }
}

pub(super) open spec fn raise_reply<K:StateView>(before:&K,after:&K,n:i32,r:Option<Result<(),i32>>) -> bool {
    match r {
        Some(reply) => {
            let index = before.chronology().len() + if before.libc() is Musl { 1int } else { 0int };
            raise_effect(before,after,n,reply is Ok,true)
                && (after.chronology()[index] matches NativeEvent::ExitSend(call)
                    && reply == native_stop::unit(call.raw))
        },
        None => raise_effect(before,after,n,false,false) || raise_effect(before,after,n,true,false),
    }
}

// A numeric fallback for an admitted fatal signal needs an effective
// failure in this attempt. Earlier errors do not explain a return.
pub(super) open spec fn explains_return(state:State, n:i32, log:Seq<NativeEvent>, i:int) -> bool {
    let raise_can_explain = !(state.pending && state.blocked.contains(n));
    match log[i] {
        NativeEvent::Action(_,raw,_) => raw < 0 && state.disposition != 0,
        NativeEvent::Mask(_,raw,_) => raw < 0 && (state.blocked.contains(n)
            || n == SIGABRT && i > 0 && log[i-1] is PrivateMask && log[i-1]->PrivateMask_3 < 0),
        NativeEvent::PrivateMask(call,_,_,raw) => i+1 == log.len() && call.how == 2 && raw < 0 && raise_can_explain,
        NativeEvent::ExitSend(call) => call.raw < 0 && raise_can_explain,
        _ => false,
    }
}

// This observation alone places a cut at the successful mask change.
// It uses neither later errno values nor the returned fallback byte.
pub(super) open spec fn exposes(n:i32, event:NativeEvent) -> bool {
    match event {
        NativeEvent::Mask(call,raw,at) => raw == 0 && call.how == 1
            && call.input.members().contains(n) && at.signals.contains(n),
        NativeEvent::PrivateMask(call,at,_,raw) => raw == 0 && call.how == 2
            && !call.input.members().contains(n) && at.signals.contains(n),
        _ => false,
    }
}

pub(super) open spec fn fatal_fallback<K:Boundary>(status:WaitStatus,a:&K,z:&K) -> bool {
    let log = z.chronology();
    match status.cause() {
        Termination::Signal(n) => {
            let state = a.state(n);
            &&& action(z.state(n),n,z.job_control()) is Terminated ==>
                forall|i:int| a.chronology().len() <= i < log.len() ==> !exposes(n,#[trigger] log[i])
            &&& abi::admitted(a.libc(),n) && action(State { disposition:0,..state },n,a.job_control()) is Terminated
                ==> exists|i:int| a.chronology().len() <= i < log.len() && #[trigger] explains_return(state,n,log,i)
        },
        _ => true,
    }
}

proof fn surviving_send<K:Boundary>(a:&K, b:&K, n:i32)
    requires raise_effect(a,b,n,true,true), !a.state(n).blocked.contains(n), !b.state(n).blocked.contains(n),
    ensures !(action(a.state(n),n,a.job_control()) is Terminated),
{}

proof fn explain_fallback<K:Boundary>(status:WaitStatus,a:&K,z:&K)
    requires reached(a,z,status,Some(completion::returning_code(status))),
    ensures fatal_fallback(status,a,z),
{
    if let Termination::Signal(n) = status.cause() {
        let state = a.state(n);
        let (b,c) = choose|b:K,c:K| propagation(a,&b,&c,z,n,true);
        if !abi::admitted(a.libc(),n) {
            assert(a.chronology() == z.chronology());
        } else {
            let i = a.chronology().len() + if n == SIGABRT { 1int } else { 0int };
            let j = b.chronology().len() as int;
            let k = c.chronology().len() + if c.libc() is Musl { 1int } else { 0int };
            let log = z.chronology();
            assert(log[i] == b.chronology()[i]);
            assert(log[j] == c.chronology().last());
            if action(z.state(n),n,z.job_control()) is Terminated {
                assert forall|at:int| a.chronology().len() <= at < log.len()
                    implies !exposes(n,#[trigger] log[at]) by {
                    if at < j {
                        assert(log[at] == b.chronology()[at]);
                        if at != i { assert(n == SIGABRT); }
                    } else if at > j && at != k {
                        assert(c.libc() is Musl);
                    }
                }
            }
            if !(action(State { disposition:0,..state },n,a.job_control()) is Terminated) { return; }
            if c.state(n).blocked.contains(n) {
                assert(explains_return(state,n,log,j));
            } else {
                if state.pending && state.blocked.contains(n) {
                    if action(b.state(n),n,b.job_control()) is Terminated {
                        assert(b.state(n).pending);
                        terminal_at_unblock(&b,&c,n);
                    }
                } else if z.state(n).blocked.contains(n) {
                    assert(explains_return(state,n,log,log.len()-1));
                    return;
                } else if raise_effect(&c,z,n,true,true) {
                    surviving_send(&c,z,n);
                } else {
                    assert(explains_return(state,n,log,k));
                    return;
                }
                assert(explains_return(state,n,log,i));
            }
        }
    }
}

// The suffix at each observation ends exactly at the effect which did
// not resume the thread. A rejected signal takes no mask or send step.
pub(super) open spec fn propagation<K:Boundary>(a:&K,b:&K,c:&K,z:&K,n:i32,returned:bool) -> bool {
    if !abi::admitted(a.libc(),n) {
        returned && unchanged(a,z,n)
    } else if !returned && reset_reply(a,z,n,None) {
        true
    } else {
        &&& reset_effect(a,b,n,true,true) || reset_effect(a,b,n,false,true)
        &&& fixed(b,c)
        &&& if !returned && *c == *z {
            unblock_effect(b,z,n,false)
        } else {
            &&& unblock_effect(b,c,n,true)
            &&& raise_effect(c,z,n,true,returned) || raise_effect(c,z,n,false,returned)
        }
    }
}

pub(super) open spec fn witnessed<K:Boundary>(a:&K,z:&K,n:i32,returned:bool) -> bool {
    exists|b:K,c:K| #[trigger] propagation(a,&b,&c,z,n,returned)
}

pub(super) open spec fn reached<K:Boundary>(a:&K,z:&K,status:WaitStatus,result:Option<i32>) -> bool {
    &&& result is Some ==> result == Some(completion::returning_code(status))
    &&& match status.cause() {
        Termination::Signal(n) => witnessed(a,z,n,result is Some),
        _ => *a == *z && result is Some,
    }
}

pub(super) open spec fn fatal_prefix<K:Boundary>(a:&K,z:&K,n:i32) -> bool {
    let log = z.chronology();
    let prior = a.chronology().len();
    &&& wake::prefix(a.chronology(),log) && prior < log.len()
    &&& action(z.state(n),n,z.job_control()) == Observation::Terminated(n)
    &&& !z.state(n).blocked.contains(n) || immutable(n)
    &&& match log.last() {
        NativeEvent::Mask(call,_,sample) => call.how == 1 && call.input.members() == ISet::empty().insert(n)
            && sample.signals.contains(n),
        NativeEvent::PrivateMask(call,sample,signal,_) => signal == n && sample.signals.contains(n)
            && (call.how == 2 || call.how == 0 && immutable(n)),
        NativeEvent::ExitSend(_) => (a.libc() is Gnu || immutable(n)) && sent_to_caller(a,n,log.last(),true),
        _ => false,
    }
    &&& forall|at:int| prior <= at < log.len()-1 ==> {
        &&& !exposes(n,#[trigger] log[at])
        &&& log[at] is ExitSend ==> a.libc() is Musl && at+2 == log.len() && log.last() is PrivateMask
    }
}

proof fn first_delivery<K:Boundary>(a:&K,b:&K,c:&K,z:&K,n:i32)
    requires propagation(a,b,c,z,n,false),
    ensures fatal_prefix(a,z,n),
{
    let log = z.chronology();
    let prior = a.chronology().len();
    if a.libc() is Musl {
        assert((APP_MASK & (1u64 << ((n-1) as u32))) != 0) by(bit_vector)
            requires 1 <= n <= 64, n != 32, n != 33, n != 34;
        assert((Mask {word:APP_MASK}).members().contains(n));
    }
    assert forall|at:int| prior <= at < log.len()-1 implies {
        &&& !exposes(n,#[trigger] log[at])
        &&& log[at] is ExitSend ==> a.libc() is Musl && at+2 == log.len() && log.last() is PrivateMask
    } by {
        if reset_reply(a,z,n,None) {
            assert(at == prior || at == prior + 1);
        } else if at < b.chronology().len() {
            assert(log[at] == b.chronology()[at]);
            if at != prior { assert(n == SIGABRT); }
        } else if at == b.chronology().len() {
            assert(log[at] == c.chronology().last());
        }
    }
}

pub(super) open spec fn projection<K:Boundary>(a:&K,z:&K,status:WaitStatus,r:Option<i32>) -> bool {
    &&& reached(a,z,status,r)
    &&& match r {
        Some(code) => 0 <= code <= 255 && fatal_fallback(status,a,z),
        None => status.cause() matches Termination::Signal(n) && fatal_prefix(a,z,n),
    }
}

struct Exit<K: Boundary> {
    native: K,
    phase: Ghost<ExitPhase>,
}

impl<K:Boundary> ExitIo for Exit<K> {
    type Terminated = ();

    closed spec fn phase(&self) -> ExitPhase {
        if self.phase@ matches ExitPhase::Unblocked(n) && !abi::admitted(self.native.libc(),n) {
            ExitPhase::Ready
        } else {
            self.phase@
        }
    }

    closed spec fn step(&self,before:&Self) -> bool {
        let a = &before.native;
        let b = &self.native;
        match self.phase@ {
            ExitPhase::Reset(n) => reset_effect(a,b,n,true,true) || reset_effect(a,b,n,false,true),
            ExitPhase::TerminatedOnReset(n) => reset_reply(a,b,n,None),
            ExitPhase::Refused(n) => !abi::admitted(a.libc(),n) && *a == *b,
            ExitPhase::Unblocked(n) => abi::admitted(a.libc(),n) && fixed(a,b) && unblock_effect(a,b,n,true),
            ExitPhase::TerminatedOnUnblock(n) => abi::admitted(a.libc(),n) && fixed(a,b) && unblock_effect(a,b,n,false),
            ExitPhase::Raised(n) => raise_effect(a,b,n,true,true) || raise_effect(a,b,n,false,true),
            ExitPhase::TerminatedOnRaise(n) => raise_effect(a,b,n,true,false) || raise_effect(a,b,n,false,false),
            _ => false,
        }
    }

    fn reset(&mut self,signal:i32)->Result<(),()> {
        if self.native.reset_default(signal).is_some() {
            self.phase=Ghost(ExitPhase::Reset(signal));
            Ok(())
        } else {
            self.phase=Ghost(ExitPhase::TerminatedOnReset(signal));
            Err(())
        }
    }

    fn unblock(&mut self,signal:i32)->Result<bool,()> {
        let mut mask = Mask { word:0 };
        let target = self.native.linux_target();
        let libc = match target {
            crate::native_fcntl::Target::Gnu(_) => Libc::Gnu,
            crate::native_fcntl::Target::Musl(_) => Libc::Musl,
        };
        if !abi::add_if_admitted(libc,&mut mask,signal) {
            self.phase=Ghost(ExitPhase::Refused(signal));
            return Ok(false);
        }
        if self.native.unblock_exit(signal).is_some() {
            self.phase=Ghost(ExitPhase::Unblocked(signal));
            Ok(true)
        } else {
            self.phase=Ghost(ExitPhase::TerminatedOnUnblock(signal));
            Err(())
        }
    }

    fn raise(&mut self,signal:i32)->Result<(),()> {
        // The prior shared-driver stage admits the signal before sending.
        if self.native.raise_exit(signal).is_some() {
            self.phase=Ghost(ExitPhase::Raised(signal));
            Ok(())
        } else {
            self.phase=Ghost(ExitPhase::TerminatedOnRaise(signal));
            Err(())
        }
    }
}

proof fn compose<K:Boundary>(a:&Exit<K>,z:&Exit<K>,status:WaitStatus,result:Result<i32,()>)
    requires result matches Ok(code) ==> completion::exit_path(status,a,z)
            && completion::exit_phase(status,z.phase()) && code == completion::returning_code(status),
        result is Err ==> completion::terminal_exit_path(status,a,z),
    ensures projection(&a.native,&z.native,status,match result {Ok(x)=>Some(x),Err(_)=>None}),
{
    let low = status.0 as u8;
    assert((low & 127u8) <= 127u8) by (bit_vector);
    match status.cause() {
        Termination::Signal(n) => {
            assert(1<=n<127);
            if result is Ok {
                let (b,c)=choose|b:Exit<K>,c:Exit<K>| completion::signal_path(a,&b,&c,z,n);
                assert(propagation(&a.native,&b.native,&c.native,&z.native,n,true));
                assert(witnessed(&a.native,&z.native,n,true));
                explain_fallback(status,&a.native,&z.native);
            } else {
                let (b,c)=choose|b:Exit<K>,c:Exit<K>| completion::terminal_path(a,&b,&c,z,n);
                if z.phase() == ExitPhase::TerminatedOnReset(n) {
                    assert(propagation(&a.native,&z.native,&z.native,&z.native,n,false));
                    assert(witnessed(&a.native,&z.native,n,false));
                    first_delivery(&a.native,&z.native,&z.native,&z.native,n);
                } else if z.phase() == ExitPhase::TerminatedOnUnblock(n) {
                    assert(propagation(&a.native,&b.native,&z.native,&z.native,n,false));
                    assert(witnessed(&a.native,&z.native,n,false));
                    first_delivery(&a.native,&b.native,&z.native,&z.native,n);
                } else {
                    assert(c.native != z.native) by {
                        let log = z.native.chronology();
                        let prior = c.native.chronology();
                        assert(log.len() > prior.len());
                    };
                    assert(propagation(&a.native,&b.native,&c.native,&z.native,n,false));
                    assert(witnessed(&a.native,&z.native,n,false));
                    first_delivery(&a.native,&b.native,&c.native,&z.native,n);
                }
            }
        },
        _ => {},
    }
}

pub(super) type Frame<K,const MUSL:bool> = native_signals::LinuxSignalIo<native_signals::Bound<K,MUSL>>;
pub(super) type Receipt<K> = Option<(K,K)>;
pub(super) type CliResult<E> = Result<Option<i32>,E>;

// The caller lends the restored thread once. Only a return continues it.
pub(super) open spec fn propagated<K:Boundary,const MUSL:bool>(
    status:WaitStatus, restored:&Frame<K,MUSL>, live:&Frame<K,MUSL>, receipt:Receipt<K>, r:Option<i32>,
) -> bool {
    &&& signals::extended(restored,live,0)
    &&& restored.signal_actor() matches Some(prior)
    &&& receipt matches Some((before,after))
    &&& returning_cut(&prior,&before,status)
    &&& projection(&before,&after,status,r)
    &&& if r is Some {
        live.phase() == restored.phase() && live.signal_actor() == Some(after)
    } else {
        live.signal_actor() is None
    }
}

pub(super) open spec fn resolved<K:Boundary,E,const MUSL:bool>(
    directive:Result<completion::ExitDirective,E>, before:&Frame<K,MUSL>, after:&Frame<K,MUSL>,
    receipt:Receipt<K>, result:CliResult<E>,
) -> bool {
    match directive {
        Ok(completion::ExitDirective::Wait(status)) => result matches Ok(code)
            && propagated(status,before,after,receipt,code),
        Ok(completion::ExitDirective::Code(code)) => before == after && receipt is None && result == Ok(Some(code)),
        Err(error) => before == after && receipt is None && result == Err(error),
    }
}

pub(super) fn apply<K:Boundary,E,const MUSL:bool>(
    directive:Result<completion::ExitDirective,E>, signals:&mut Frame<K,MUSL>, receipt:&mut Ghost<Receipt<K>>,
) -> (r:CliResult<E>)
    requires !(old(signals).phase() is Supervising), old(receipt)@ is None,
    ensures resolved(directive,old(signals),final(signals),final(receipt)@,r),
{
    let directive = directive?;
    let status = match &directive {
        completion::ExitDirective::Wait(status) => Some(*status),
        completion::ExitDirective::Code(_) => None,
    };
    let mut native = signals.lend();
    let ghost lent = *signals;
    if let Some(status) = status {
        native.observe_return(status);
    }
    let mut exit = Exit { native, phase:Ghost(ExitPhase::Ready) };
    let ghost before = exit;
    let result = completion::apply(&mut exit,directive);
    if let Some(status) = status {
        proof { compose(&before,&exit,status,result); }
        *receipt = Ghost(Some((before.native,exit.native)));
    }
    if result.is_ok() {
        let ghost returned = exit.native;
        signals.resume(exit.native);
        proof {
            signals::chain(old(signals),&lent,signals,0,0);
            if status is None { Frame::actor_round_trip(old(signals),&lent,signals,returned); }
        }
    }
    Ok(result.ok())
}

// A blocked SIGUSR1 was pending at a successful public unblock. Both
// linked mask encodings supply this cut, with no subsequent raise.
proof fn pending_usr1(target:crate::native_fcntl::Target) {
    let only = Mask { word:512 };
    let signal = 10i32;
    let call = raw_signals::mask_call(target,1,only,false);
    let sample = PendingSample { at:1, signals:ISet::empty().insert(signal) };
    let event = NativeEvent::Mask(call,0,sample);
    let blocked = raw_signals::changed(only,1,call.input);
    let at = State { disposition:0,blocked:blocked.members(),pending:sample.signals.contains(signal) };
    assert((512u64 & (1u64 << 9u32)) != 0 && (512u64 & !0x180000000u64) == 512u64
        && (512u64 & !(512u64 & !0x40100u64)) == 0u64) by(bit_vector);
    assert(only.members().contains(signal));
    assert(call.input.word == only.word);
    blocked.empty();
    assert(exposes(signal,event));
    assert(observed(settled(at,signal,false).1,false,false));
    assert(!observed(settled(at,signal,false).1,true,true));
}

} // verus!
