//! Effects of the public wait-status signal path on the participating thread.

use crate::child::{Termination, WaitStatus};
use crate::completion::{self, ExitIo, ExitPhase};
use crate::native_commit::{Abi, musl_return};
use crate::native_delivery::{self as abi, Libc, Mask};
use crate::native_task::Current;
use crate::raw_sigaction::{self, Action, Restorer, default_ignores, immutable};
use crate::wake::{self, Observation as NativeEvent, PendingSample};
use crate::{native_stop, raw_signals};
use vstd::prelude::*;

include!(concat!(env!("NATIVE_DELIVERY"), "/mask-operations.rs"));
include!(concat!(env!("NATIVE_DELIVERY"), "/aarch64-restart.rs"));

pub(super) const APP_MASK: u64 = include!(concat!(env!("NATIVE_DELIVERY"), "/musl-app-mask.rs"));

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

// Ordinary call receipts specialize the same effect interpreter to runs
// that reached the next instruction. Prefix receipts need no such premise.
pub(super) trait Kernel: Boundary {
    proof fn returns(&self) ensures Self::returning();
}

pub(super) trait Boundary: StateView + Sized {
    spec fn returning() -> bool;

    // Retirements and returning caller code can change this thread's live
    // mask, dispositions and pending signals. Earlier kernel observations
    // on the participating thread remain valid. The exit path samples the
    // result only on an ordinary return reaching the propagation arm.
    fn observe_return(&mut self, status: WaitStatus)
        ensures returning_cut(old(self),final(self),status);

    fn exit_libc(&self) -> (r: Libc) ensures r == self.libc();
    fn getpid(&self) -> (r: i32) ensures r == self.caller();
    fn gettid(&self) -> (r: i32) ensures r == self.caller_tid();
    fn thread_tid(&self) -> (r: i32) ensures r == self.caller_tid();

    fn interrupted(&self, number: i32) -> (r: bool)
        requires self.libc() is Gnu, abi::admitted(self.libc(),number),
        ensures r == self.siginterrupt(number);

    // The raw disposition syscall does not move its caller between processes,
    // threads, or job-control contexts. While the selected signal stays blocked
    // and the caller owns its receipt, no other consumer drains the sample.
    proof fn action_cut(&self, before: &Self, number: i32, sample: PendingSample, word: i64)
        requires self.owner() == before.owner(), self.blocked() == before.blocked(),
            self.chronology() == before.chronology().push(self.chronology().last()),
            self.chronology().last() matches NativeEvent::Action(call,raw,at)
                && call.signal == number && call.input.handler == 0 && raw == word && at == sample,
        ensures fixed(before,self),
            before.state(number).blocked.contains(number) && before.state(number).pending
                ==> sample.signals.contains(number),
            self.blocked().members().contains(number) && sampled_pending(number,sample,word == 0)
                ==> self.pending().contains(number);

    fn abort_lock(&mut self) ensures unchanged(old(self),final(self),SIGABRT);
    fn abort_unlock(&mut self) ensures unchanged(old(self),final(self),SIGABRT);

    // Linux owns delivery between the mask effect and return.
    fn resume(&self, Ghost(before):Ghost<Self>, Ghost(n):Ghost<i32>, Ghost(sample):Ghost<PendingSample>) -> (returned:bool)
        requires abi::admitted(before.libc(),n), self.owner() == before.owner(),
            self.disposition(n) == before.disposition(n),
            self.chronology() == before.chronology().push(self.chronology().last()),
            match self.chronology().last() {
                NativeEvent::Mask(call,_,at) => call.how == 1 && at == sample
                    && call.input.members() == ISet::empty().insert(n),
                NativeEvent::PrivateMask(call,at,signal,_) => at == sample && signal == n
                    && (call.how == 0 || call.how == 2),
                _ => false,
            },
        ensures fixed(&before,self), before.blocked().members() == blockable(before.blocked().members()),
            delivery_at_mask(&before,self,n,sample,returned), Self::returning() ==> returned;

    fn raw_send(&mut self, opcode: i64, args: [i64;6], Ghost(n): Ghost<i32>) -> (r: (i64,bool))
        requires abi::admitted(old(self).libc(),n), (opcode,args) == thread_request(old(self),n),
        ensures fixed(old(self),final(self)), -4095 <= r.0 <= 0, Self::returning() ==> r.1,
            final(self).chronology() == old(self).chronology().push(
                NativeEvent::ExitSend(native_stop::Syscall { number:opcode,args,raw:r.0 })),
            final(self).state(n) == send(old(self).state(n),n,old(self).job_control(),r.0 == 0).0,
            observed(send(old(self).state(n),n,old(self).job_control(),r.0 == 0).1,final(self).resumed(),r.1);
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

fn private_mask<K:Boundary>(io:&mut K, how:i32, input:Mask, save:bool, Ghost(n):Ghost<i32>) -> (saved:Option<Mask>)
    requires abi::admitted(old(io).libc(),n), how == 0 && save || how == 2 && !save,
    ensures fixed(old(io),final(io)), final(io).disposition(n) == old(io).disposition(n),
        final(io).chronology() == old(io).chronology().push(final(io).chronology().last()),
        private_event(old(io),n,how,input,final(io).chronology().last()),
        K::returning() ==> saved is Some,
        how == 0 ==> (saved is Some ==> saved == Some(old(io).blocked()))
            && final(io).state(n).blocked == blockable(old(io).blocked().members().union(input.members())),
        how == 2 ==> final(io).state(n).blocked == if final(io).chronology().last()->PrivateMask_3 == 0 {
            blockable(input.members())
        } else { old(io).state(n).blocked },
        delivery_at_mask(old(io),final(io),n,final(io).chronology().last()->PrivateMask_1,saved is Some),
        old(io).blocked().members() == blockable(old(io).blocked().members()),
{
    let ghost before = *io;
    let target = io.linux_target();
    let opcode = raw_signals::mask_number(target);
    let (raw,Ghost(at)) = io.rt_sigprocmask(opcode,how,input,save,8,Ghost(Some(n)));
    proof { raw_signals::raw_members(before.blocked(),how,input); }
    if !io.resume(Ghost(before),Ghost(n),Ghost(at)) { return None; }
    Some(match raw.previous { Some(mask) => mask, None => Mask { word:0 } })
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

fn unblock_one<K: Boundary>(io: &mut K, how: i32, only: Mask, copy_previous: bool, Ghost(n): Ghost<i32>) -> (r:Option<()>)
    requires how == 1, !copy_previous, abi::admitted(old(io).libc(),n),
        only.members() == ISet::empty().insert(n),
    ensures fixed(old(io),final(io)), unblock_effect(old(io),final(io),n,r is Some), K::returning() ==> r is Some,
{
    let ghost before = *io;
    let target = io.linux_target();
    let (_,Ghost(sample)) = raw_signals::change_mask(io,target,how,only,copy_previous);
    proof {
        raw_signals::mask_members(target,before.blocked(),how,only,copy_previous);
        let call = raw_signals::mask_call(target,how,only,copy_previous);
        assert(call.input.members() =~= only.members());
    }
    let resumed = io.resume(Ghost(before),Ghost(n),Ghost(sample));
    proof {
        let prior = before.blocked().members();
        assert(prior.difference(raw_signals::effective(only.members(),target is Musl)) =~= prior.remove(n));
    }
    if resumed { Some(()) } else { None }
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

fn empty_action() -> (r: Action)
    ensures r == (Action { sa_sigaction: 0, sa_flags: 0, sa_restorer: Restorer::Absent, sa_mask: Mask { word: 0 } }),
{
    Action { sa_sigaction: 0, sa_flags: 0, sa_restorer: Restorer::Absent, sa_mask: Mask { word: 0 } }
}

fn add_to_empty(mask: &mut Mask, number: i32)
    requires old(mask).word == 0, abi::admitted(Libc::Gnu,number),
    ensures final(mask).word == (1u64 << ((number - 1) as u32)),
{
    abi::sigaddset(Libc::Gnu,mask,number);
    let ghost bit = (number - 1) as u32;
    assert((0u64 | (1u64 << bit)) == (1u64 << bit)) by(bit_vector);
}

pub(super) open spec fn installed_default<K: StateView>(before: &K, after: &K, n: i32, input: Action, succeeded: bool) -> bool {
    let event = after.chronology().last();
    &&& fixed(before,after)
    &&& after.blocked() == before.blocked()
    &&& after.chronology() == before.chronology().push(event)
    &&& reset_event(before,n,input,succeeded,event)
    &&& before.state(n).blocked.contains(n) && before.state(n).pending
        ==> event->Action_2.signals.contains(n)
    &&& after.state(n).disposition == reset_disposition(before.state(n),succeeded)
    &&& after.state(n).blocked.contains(n) && sampled_pending(n,event->Action_2,succeeded) ==> after.state(n).pending
}

fn install_default<K: Boundary>(io: &mut K, number: i32, input: Action) -> (r: bool)
    requires raw_sigaction::admitted(number), input.sa_sigaction == 0,
    ensures installed_default(old(io),final(io),number,input,r),
{
    let ghost before = *io;
    let target = io.linux_target();
    let (result, Ghost(at)) = raw_sigaction::change_action(io,target,number,input,Some(empty_action()));
    proof {
        let word = io.chronology().last()->Action_1;
        io.action_cut(&before,number,at,word);
    }
    result.is_ok()
}

proof fn finish_reset<K: StateView>(start: &K, pre_action: &K, post_action: &K, end: &K, n: i32, succeeded: bool, input: Action, returned:bool)
    requires !returned ==> n == SIGABRT, abi::admitted(start.libc(),n), input == default_request(start.libc(),n,start.siginterrupt(n)),
        installed_default(pre_action,post_action,n,input,succeeded),
        fixed(start,pre_action), fixed(post_action,end),
        start.state(n).disposition == pre_action.state(n).disposition,
        if n == SIGABRT {
            &&& pre_action.state(n).blocked == blockable(start.state(n).blocked.union((Mask {word:u64::MAX}).members()))
            &&& pre_action.state(n).blocked.contains(n)
            &&& delivery_at_mask(start,pre_action,n,pre_action.chronology().last()->PrivateMask_1,true)
            &&& pre_action.chronology() == start.chronology().push(pre_action.chronology().last())
            &&& private_event(start,n,0,Mask {word:u64::MAX},pre_action.chronology().last())
            &&& end.chronology() == post_action.chronology().push(end.chronology().last())
            &&& private_event(post_action,n,2,start.blocked(),end.chronology().last())
            &&& end.state(n).blocked == if end.chronology().last()->PrivateMask_3 == 0 {
                start.state(n).blocked
            } else { post_action.state(n).blocked }
            &&& end.state(n).disposition == post_action.state(n).disposition
            &&& delivery_at_mask(post_action,end,n,end.chronology().last()->PrivateMask_1,returned)
        } else { start == pre_action && post_action == end },
    ensures reset_effect(start,end,n,succeeded,returned),
{
    let native = post_action.chronology().last();
    if n == SIGABRT {
        assert(native == end.chronology()[start.chronology().len() + 1int]);
        assert(protected(start,end,n,u64::MAX,native));
    } else {
        assert(native == end.chronology()[start.chronology().len() as int]);
    }
}

pub(super) open spec fn reset_reply<K:StateView>(before:&K,after:&K,n:i32,r:Option<bool>) -> bool {
    match r {
        Some(ok) => reset_effect(before,after,n,ok,true),
        None => reset_effect(before,after,n,false,false) || reset_effect(before,after,n,true,false),
    }
}

fn protected_sigaction<K: Boundary>(io: &mut K, number: i32, input: Action) -> (r: Option<bool>)
    requires abi::admitted(old(io).libc(),number),
        input == default_request(old(io).libc(),number,old(io).siginterrupt(number)),
    ensures K::returning() ==> r is Some, reset_reply(old(io),final(io),number,r),
{
    let ghost start = *io;
    assert((u64::MAX & (1u64 << 5u32)) != 0) by(bit_vector);
    assert((Mask { word: u64::MAX }).members().contains(SIGABRT));
    include!(concat!(env!("NATIVE_DELIVERY"), "/protected-sigaction.rs"))
}

fn musl_sigaction<K: Boundary>(io: &mut K, number: i32, input: Action) -> (r: Option<bool>)
    requires old(io).libc() is Musl, 1 <= number < 127,
        input == default_request(Libc::Musl,number,false),
    ensures K::returning() ==> r is Some, reset_reply(old(io),final(io),number,r),
{ include!(concat!(env!("NATIVE_DELIVERY"), "/musl-sigaction.rs")) }

fn reset<K: Boundary>(io: &mut K, number: i32, handler: usize) -> (r: Option<bool>)
    requires handler == 0, 1 <= number < 127,
    ensures K::returning() ==> r is Some, reset_reply(old(io),final(io),number,r),
{
    match io.exit_libc() {
        Libc::Gnu => { include!(concat!(env!("NATIVE_DELIVERY"), "/gnu-reset.rs")) },
        Libc::Musl => include!(concat!(env!("NATIVE_DELIVERY"), "/musl-reset.rs")),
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

fn thread_send<K: Boundary>(io: &mut K, opcode: i64, args: [i64;6], Ghost(n): Ghost<i32>) -> (r: Option<Result<(),i32>>)
    requires abi::admitted(old(io).libc(),n), (opcode,args) == thread_request(old(io),n),
    ensures fixed(old(io),final(io)), K::returning() ==> r is Some,
        sends(old(io),final(io),n,r is None || r.unwrap() is Ok,r is Some),
        r is Some ==> r.unwrap() == native_stop::unit(final(io).chronology().last()->ExitSend_0.raw),
{
    let (raw,returned) = io.raw_send(opcode,args,Ghost(n));
    if !returned { return None; }
    Some(match io.exit_libc() {
        Libc::Gnu => if raw < 0 { Err((-raw) as i32) } else { Ok(()) },
        Libc::Musl => {
            let (value,errno) = musl_return(raw);
            if value < 0 { Err(errno) } else { Ok(()) }
        },
    })
}

fn gnu_raise<K: Boundary>(io: &mut K, number: i32) -> (r: Option<Result<(), i32>>)
    requires old(io).libc() is Gnu, abi::admitted(old(io).libc(),number),
    ensures fixed(old(io),final(io)), K::returning() ==> r is Some,
        sends(old(io),final(io),number,r is None || r.unwrap() is Ok,r is Some),
{
    let opcode = match io.linux_target().architecture() {
        Abi::Arm => include!(concat!(env!("NATIVE_DELIVERY"), "/aarch64-tgkill.rs")),
        Abi::X86 => include!(concat!(env!("NATIVE_DELIVERY"), "/x86_64-tgkill.rs")),
    };
    include!(concat!(env!("NATIVE_DELIVERY"), "/gnu-raise.rs"))
}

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

fn musl_raise<K: Boundary>(io: &mut K, number: i32) -> (r: Option<Result<(), i32>>)
    requires old(io).libc() is Musl, abi::admitted(old(io).libc(),number),
    ensures fixed(old(io),final(io)), K::returning() ==> r is Some,
        match r {
            Some(reply) => musl_sends(old(io),final(io),number,reply is Ok,true),
            None => musl_sends(old(io),final(io),number,true,false) || musl_sends(old(io),final(io),number,false,false),
        },
{
    let opcode = match io.linux_target().architecture() {
        Abi::Arm => include!(concat!(env!("NATIVE_DELIVERY"), "/aarch64-tkill.rs")),
        Abi::X86 => include!(concat!(env!("NATIVE_DELIVERY"), "/x86_64-tkill.rs")),
    };
    include!(concat!(env!("NATIVE_DELIVERY"), "/musl-raise.rs"))
}

pub(super) struct Exit<K: Boundary> {
    native: K,
    stage: Ghost<ExitPhase>,
}

impl<K: Boundary> Exit<K> {
    pub(super) closed spec fn thread(&self) -> K { self.native }

    pub(super) fn from_return(mut native: K, status: WaitStatus) -> (exit: Self) where K:Kernel
        ensures exit.phase() is Ready, returning_cut(&native,&exit.thread(),status),
    {
        native.observe_return(status);
        Self { native, stage:Ghost(ExitPhase::Ready) }
    }

    pub(super) fn into_thread(self) -> (native: K)
        ensures native == self.thread(),
    { self.native }

    fn native_unblock(&mut self, signal: i32) -> (admitted: Option<bool>)
        requires 1 <= signal < 127,
        ensures final(self).stage@ == old(self).stage@, fixed(&old(self).native,&final(self).native),
            K::returning() ==> admitted is Some,
            (admitted == Some(false)) == !abi::admitted(old(self).native.libc(),signal),
            admitted == Some(false) ==> final(self).native == old(self).native,
            admitted != Some(false) ==> unblock_effect(&old(self).native,&final(self).native,signal,admitted is Some),
    {
        include!(concat!(env!("NATIVE_DELIVERY"), "/exit-unblock.rs"))
    }

    fn attempt_reset(&mut self,signal:i32) -> (r:Option<bool>)
        requires 1 <= signal < 127,
        ensures K::returning() ==> r is Some, reset_reply(&old(self).native,&final(self).native,signal,r),
    { include!(concat!(env!("NATIVE_DELIVERY"), "/exit-reset.rs")) }

    fn attempt_raise(&mut self,signal:i32) -> (r:Option<Result<(),i32>>)
        requires abi::admitted(old(self).native.libc(),signal),
        ensures K::returning() ==> r is Some, raise_reply(&old(self).native,&final(self).native,signal,r),
    { include!(concat!(env!("NATIVE_DELIVERY"), "/exit-raise.rs")) }
}

impl<K: Kernel> ExitIo for Exit<K> {
    closed spec fn phase(&self) -> ExitPhase {
        match self.stage@ {
            ExitPhase::Unblocked(signal) if !abi::admitted(self.native.libc(),signal) => ExitPhase::Refused(signal),
            phase => phase,
        }
    }

    closed spec fn step(&self, before: &Self) -> bool {
        let a = &before.native;
        let b = &self.native;
        match self.phase() {
            ExitPhase::Ready => false,
            ExitPhase::Reset(n) => reset_effect(a,b,n,false,true) || reset_effect(a,b,n,true,true),
            ExitPhase::Refused(n) => !abi::admitted(a.libc(),n) && unchanged(a,b,n),
            ExitPhase::Unblocked(n) => abi::admitted(a.libc(),n) && fixed(a,b) && unblock_effect(a,b,n,true),
            ExitPhase::Raised(n) => raise_effect(a,b,n,false,true) || raise_effect(a,b,n,true,true),
        }
    }

    fn reset(&mut self, signal: i32) {
        proof { self.native.returns(); }
        let r = self.attempt_reset(signal).unwrap();
        self.stage = Ghost(ExitPhase::Reset(signal));
        assert(reset_effect(&old(self).native,&self.native,signal,r,true));
        assert(self.step(old(self)));
    }

    fn unblock(&mut self, signal: i32) -> (admitted: bool) {
        proof { self.native.returns(); }
        let admitted = self.native_unblock(signal).unwrap();
        self.stage = Ghost(if admitted { ExitPhase::Unblocked(signal) } else { ExitPhase::Refused(signal) });
        admitted
    }

    fn raise(&mut self, signal: i32) {
        proof { self.native.returns(); }
        let r = self.attempt_raise(signal).unwrap();
        self.stage = Ghost(ExitPhase::Raised(signal));
        assert(raise_effect(&old(self).native,&self.native,signal,r is Ok,true));
        assert(self.step(old(self)));
    }
}

pub(super) open spec fn raise_effect<K: StateView>(before: &K, after: &K, n: i32, succeeded: bool, returned:bool) -> bool {
    &&& fixed(before,after)
    &&& if before.libc() is Gnu { sends(before,after,n,succeeded,returned) } else { musl_sends(before,after,n,succeeded,returned) }
}

spec fn raise_reply<K:StateView>(before:&K,after:&K,n:i32,r:Option<Result<(),i32>>) -> bool {
    match r {
        Some(reply) => raise_effect(before,after,n,reply is Ok,true),
        None => raise_effect(before,after,n,false,false) || raise_effect(before,after,n,true,false),
    }
}

fn raise<K: Boundary>(io: &mut K, signal: i32) -> (r: Option<Result<(),i32>>)
    requires abi::admitted(old(io).libc(),signal),
    ensures K::returning() ==> r is Some, raise_reply(old(io),final(io),signal,r),
{
    match io.exit_libc() {
        Libc::Gnu => gnu_raise(io,signal),
        Libc::Musl => musl_raise(io,signal),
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

pub(super) open spec fn fatal_fallback<K:Kernel>(status:WaitStatus, before:&Exit<K>, after:&Exit<K>) -> bool {
    let a = before.thread();
    let log = after.thread().chronology();
    match status.cause() {
        Termination::Signal(n) => {
            let state = a.state(n);
            let z = after.thread();
            &&& action(z.state(n),n,z.job_control()) is Terminated ==>
                forall|i:int| a.chronology().len() <= i < log.len() ==> !exposes(n,#[trigger] log[i])
            &&& abi::admitted(a.libc(),n) && action(State { disposition:0,..state },n,a.job_control()) is Terminated
                ==> exists|i:int| a.chronology().len() <= i < log.len() && #[trigger] explains_return(state,n,log,i)
        },
        _ => true,
    }
}

proof fn surviving_send<K:Kernel>(a:&K, b:&K, n:i32)
    requires raise_effect(a,b,n,true,true), !a.state(n).blocked.contains(n), !b.state(n).blocked.contains(n),
    ensures !(action(a.state(n),n,a.job_control()) is Terminated),
{}

pub(super) proof fn explain_fallback<K:Kernel>(status:WaitStatus, before:&Exit<K>, after:&Exit<K>)
    requires completion::exit_path(status,before,after),
    ensures fatal_fallback(status,before,after),
{
    if let Termination::Signal(n) = status.cause() {
        let a = before.thread();
        let z = after.thread();
        let state = a.state(n);
        let (reset,mask) = choose|r:Exit<K>,m:Exit<K>| completion::signal_path(before,&r,&m,after,n);
        if !abi::admitted(a.libc(),n) {
            assert(a.chronology() == z.chronology());
        } else {
            let b = reset.thread();
            let c = mask.thread();
            let i = a.chronology().len() + if n == SIGABRT { 1int } else { 0int };
            let j = b.chronology().len() as int;
            let k = c.chronology().len() + if c.libc() is Musl { 1int } else { 0int };
            let log = z.chronology();
            assert(mask.phase() == ExitPhase::Unblocked(n));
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
                } else if raise_effect(&c,&z,n,true,true) {
                    surviving_send(&c,&z,n);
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

proof fn record<K:Boundary>(a:&K,b:&K,c:&K,z:&K,n:i32,status:WaitStatus)
    requires status.cause() == Termination::Signal(n), propagation(a,b,c,z,n,true),
    ensures reached(a,z,status,Some(completion::returning_code(status))),
{
    assert(witnessed(a,z,n,true));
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

// The source lift supplies snapshots only at the operation just reached.
// The result is forwarded intact. None short-circuits the subsequent call.
fn advance<K:Boundary,T>(reply:Option<T>, n:i32, Ghost(cuts):Ghost<(K,K,K,K)>) -> (r:Option<T>)
    requires reply is None ==> propagation(&cuts.0,&cuts.1,&cuts.2,&cuts.3,n,false),
    ensures r == reply, r is None ==> witnessed(&cuts.0,&cuts.3,n,false) && fatal_prefix(&cuts.0,&cuts.3,n),
{
    proof { if reply is None { first_delivery(&cuts.0,&cuts.1,&cuts.2,&cuts.3,n); } }
    reply
}

fn propagate<K:Boundary>(io:&mut Exit<K>, status:WaitStatus) -> (r:Option<i32>)
    requires old(io).stage@ is Ready,
    ensures reached(&old(io).native,&final(io).native,status,r),
        r is None ==> (status.cause() matches Termination::Signal(n)
            && fatal_prefix(&old(io).native,&final(io).native,n)),
{ include!(concat!(env!("NATIVE_DELIVERY"), "/propagation.rs")) }

// The observation keeps a snapshot. A terminal receipt carries no
// executable thread that could issue another request.
pub(super) fn observed_status<K:Boundary>(native:K,status:WaitStatus) -> (r:(Option<i32>,Ghost<K>))
    ensures reached(&native,&r.1@,status,r.0),
        r.0 is None ==> (status.cause() matches Termination::Signal(n) && fatal_prefix(&native,&r.1@,n)),
{
    let mut exit = Exit { native, stage:Ghost(ExitPhase::Ready) };
    let io = &mut exit;
    let result = include!(concat!(env!("NATIVE_DELIVERY"), "/observed-exit.rs"));
    (result,Ghost(exit.native))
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

pub(super) fn exit_status<K: Kernel>(io: &mut Exit<K>, status: WaitStatus) -> (r: i32)
    requires old(io).phase() is Ready,
    ensures completion::exit_phase(status, final(io).phase()), completion::exit_path(status,old(io),final(io)),
        fatal_fallback(status,old(io),final(io)), r == completion::returning_code(status), 0 <= r <= 255,
{
    let low = status.0 as u8;
    assert((low & 127u8) <= 127u8) by (bit_vector);
    let result = include!(concat!(env!("NATIVE_DELIVERY"), "/exit.rs"));
    proof { explain_fallback(status,old(io),io); }
    result
}

} // verus!
