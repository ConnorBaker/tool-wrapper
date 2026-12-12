//! Effects of the public wait-status signal path on the participating thread.

use crate::child::{Termination, WaitStatus};
use crate::completion::{self, ExitIo, ExitPhase};
use crate::native_commit::{Abi, musl_return};
use crate::native_delivery::{self as abi, Libc, Mask};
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

pub(super) trait Kernel: StateView {
    // Retirements and returning caller code can change this thread's live
    // mask, dispositions and pending signals. Earlier kernel observations
    // on the participating thread remain valid. The exit path samples the
    // result only on an ordinary return reaching the propagation arm.
    fn observe_return(&mut self, status: WaitStatus)
        ensures returning_cut(old(self),final(self),status);

    fn exit_libc(&self) -> (r: Libc) ensures r == self.libc();
    fn getpid(&self) -> (r: i32) ensures r as i64 == self.pid();
    fn gettid(&self) -> (r: i32) ensures r as i64 == self.tid();
    fn thread_tid(&self) -> (r: i32) ensures r as i64 == self.tid();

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
            self.blocked().members().contains(number) && sampled_pending(number,sample,word == 0)
                ==> self.pending().contains(number);

    fn abort_lock(&mut self) ensures unchanged(old(self),final(self),SIGABRT);
    fn abort_unlock(&mut self) ensures unchanged(old(self),final(self),SIGABRT);

    // Linux owns delivery between the mask effect and return.
    proof fn mask_return(&self, before: &Self, n: i32, sample: PendingSample)
        requires abi::admitted(before.libc(),n), self.owner() == before.owner(),
            self.chronology() == before.chronology().push(self.chronology().last()),
            self.chronology().last() matches NativeEvent::Mask(call,_,at)
                && call.how == 1 && at == sample && call.input.members() == ISet::empty().insert(n),
        ensures fixed(before,self), before.blocked().members() == blockable(before.blocked().members()),
            delivery_at_mask(before,self,n,sample);

    fn raw_send(&mut self, opcode: i64, args: [i64;6], Ghost(n): Ghost<i32>) -> (raw: i64)
        requires abi::admitted(old(self).libc(),n), (opcode,args) == thread_request(old(self),n),
        ensures fixed(old(self),final(self)), -4095 <= raw <= 0,
            final(self).chronology() == old(self).chronology().push(
                NativeEvent::ExitSend(native_stop::Syscall { number:opcode,args,raw })),
            final(self).state(n) == send(old(self).state(n),n,old(self).job_control(),raw == 0).0,
            can_return(send(old(self).state(n),n,old(self).job_control(),raw == 0).1,final(self).resumed());

    fn block_signals(&mut self, how: i32, set: u64, Ghost(number): Ghost<i32>) -> (saved: Mask)
        requires how == SIG_BLOCK, set == APP_MASK || set == u64::MAX,
        ensures fixed(old(self),final(self)), saved.members() == old(self).state(number).blocked,
            final(self).chronology() == old(self).chronology(),
            final(self).state(number) == (State {
                blocked: blockable(saved.members().union((Mask { word: set }).members())),
                ..old(self).state(number)
            });

    fn restore_mask(&mut self, how: i32, set: Mask, Ghost(number): Ghost<i32>)
        requires how == SIG_SETMASK,
        ensures fixed(old(self),final(self)), changes_mask(old(self),final(self),number,set.members());
}

pub(super) open spec fn same_caller<K: StateView + ?Sized>(before: &K, after: &K) -> bool {
    before.pid() == after.pid() && before.tid() == after.tid() && before.target() == after.target()
}

pub(super) open spec fn fixed<K: StateView + ?Sized>(before: &K, after: &K) -> bool {
    same_caller(before,after) && before.job_control() == after.job_control()
}

pub(super) open spec fn returning_cut<K: StateView + ?Sized>(before: &K, live: &K, status: WaitStatus) -> bool {
    &&& same_caller(before,live)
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

pub(super) open spec fn changes_mask<K: StateView + ?Sized>(before: &K, after: &K, n: i32, blocked: ISet<i32>) -> bool {
    let event = settled(State { blocked, ..before.state(n) },n,before.job_control());
    &&& after.state(n) == event.0
    &&& after.chronology() == before.chronology().push(NativeEvent::ExitDelivery(event.1))
    &&& can_return(event.1, after.resumed())
}

// Unused argument positions are canonical padding in the receipt.
pub(super) open spec fn thread_request<K: StateView + ?Sized>(io: &K, n: i32) -> (i64,[i64;6]) {
    let arm = io.target().abi() is Arm;
    if io.libc() is Gnu {
        (if arm { 131 } else { 234 }, [io.pid(),io.tid(),n as i64,0,0,0])
    } else {
        (if arm { 130 } else { 200 }, [io.tid(),n as i64,0,0,0,0])
    }
}

pub(super) open spec fn sent_to_caller<K: StateView + ?Sized>(before: &K, n: i32, event: NativeEvent, succeeded: bool) -> bool {
    &&& event matches NativeEvent::ExitSend(call)
    &&& (call.number,call.args) == thread_request(before,n)
    &&& -4095 <= call.raw <= 0
    &&& succeeded == (call.raw == 0)
}

pub(super) open spec fn sends<K: StateView + ?Sized>(before: &K, after: &K, n: i32, succeeded: bool) -> bool {
    let step = send(before.state(n),n,before.job_control(),succeeded);
    let event = after.chronology().last();
    &&& after.state(n) == step.0
    &&& after.chronology() == before.chronology().push(event)
    &&& sent_to_caller(before,n,event,succeeded)
    &&& can_return(step.1, after.resumed())
}

pub(super) open spec fn send(state: State, n: i32, job_control: bool, succeeded: bool) -> (State, Observation) {
    if succeeded { settled(State { pending: true, ..state },n,job_control) }
    else { (state,Observation::None) }
}

pub(super) open spec fn delivery_at_mask<K: StateView + ?Sized>(before: &K, after: &K, n: i32, sample: PendingSample) -> bool {
    let prior = before.state(n);
    let at = State { pending:sample.signals.contains(n), blocked:after.blocked().members(), ..prior };
    let (value,event) = settled(at,n,before.job_control());
    &&& prior.pending && prior.blocked.contains(n) ==> at.pending
    &&& value.pending ==> after.state(n).pending
    &&& after.state(n).pending ==> at.blocked.contains(n)
    &&& can_return(event,after.resumed())
}

pub(super) open spec fn returning_unblock<K: StateView>(before: &K, after: &K, n: i32) -> bool {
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
    &&& delivery_at_mask(before,after,n,sample)
}

fn unblock_one<K: Kernel>(io: &mut K, how: i32, only: Mask, copy_previous: bool, Ghost(n): Ghost<i32>)
    requires how == 1, !copy_previous, abi::admitted(old(io).libc(),n),
        only.members() == ISet::empty().insert(n),
    ensures fixed(old(io),final(io)), returning_unblock(old(io),final(io),n),
{
    let ghost before = *io;
    let target = io.linux_target();
    let (_,Ghost(sample)) = raw_signals::change_mask(io,target,how,only,copy_previous);
    proof {
        raw_signals::mask_members(target,before.blocked(),how,only,copy_previous);
        let call = raw_signals::mask_call(target,how,only,copy_previous);
        assert(call.input.members() =~= only.members());
        io.mask_return(&before,n,sample);
        let prior = before.blocked().members();
        assert(prior.difference(raw_signals::effective(only.members(),target is Musl)) =~= prior.remove(n));
    }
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

pub(super) open spec fn abort_settled<K: StateView>(before: &K, after: &K, n: i32, succeeded: bool,
    native: NativeEvent, pending: bool) -> bool
{
    let prior = before.state(n);
    let updated = State { disposition: reset_disposition(prior,succeeded), pending, ..prior };
    let (value,event) = settled(updated,n,before.job_control());
    &&& sampled_pending(n,native->Action_2,succeeded) ==> pending
    &&& after.state(n) == value
    &&& after.chronology() == before.chronology().push(native).push(NativeEvent::ExitDelivery(event))
    &&& can_return(event,after.resumed())
}

pub(super) open spec fn reset_effect<K: StateView>(before: &K, after: &K, n: i32, succeeded: bool) -> bool {
    &&& fixed(before,after)
    &&& if !abi::admitted(before.libc(),n) {
        !succeeded && unchanged(before,after,n)
    } else {
        let native = after.chronology()[before.chronology().len() as int];
        &&& reset_event(before,n,default_request(before.libc(),n,before.siginterrupt(n)),succeeded,native)
        &&& if n == SIGABRT {
            exists|queued: bool| #[trigger] abort_settled(before,after,n,succeeded,native,queued)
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
    &&& after.state(n).disposition == reset_disposition(before.state(n),succeeded)
    &&& after.state(n).blocked.contains(n) && sampled_pending(n,event->Action_2,succeeded) ==> after.state(n).pending
}

fn install_default<K: Kernel>(io: &mut K, number: i32, input: Action) -> (r: bool)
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

proof fn finish_reset<K: StateView>(start: &K, pre_action: &K, post_action: &K, end: &K, n: i32, succeeded: bool, input: Action)
    requires abi::admitted(start.libc(),n), input == default_request(start.libc(),n,start.siginterrupt(n)),
        installed_default(pre_action,post_action,n,input,succeeded),
        fixed(start,pre_action), fixed(post_action,end), start.chronology() == pre_action.chronology(),
        start.state(n).disposition == pre_action.state(n).disposition,
        if n == SIGABRT {
            pre_action.state(n).blocked.contains(n) && changes_mask(post_action,end,n,start.state(n).blocked)
        } else { start == pre_action && post_action == end },
    ensures reset_effect(start,end,n,succeeded),
{
    let native = post_action.chronology().last();
    assert(native == end.chronology()[start.chronology().len() as int]);
    if n == SIGABRT {
        assert(abort_settled(start,end,n,succeeded,native,post_action.state(n).pending));
    }
}

fn protected_sigaction<K: Kernel>(io: &mut K, number: i32, input: Action) -> (r: bool)
    requires abi::admitted(old(io).libc(),number),
        input == default_request(old(io).libc(),number,old(io).siginterrupt(number)),
    ensures reset_effect(old(io),final(io),number,r),
{
    let ghost start = *io;
    assert((u64::MAX & (1u64 << 5u32)) != 0) by(bit_vector);
    assert((Mask { word: u64::MAX }).members().contains(SIGABRT));
    include!(concat!(env!("NATIVE_DELIVERY"), "/protected-sigaction.rs"))
}

fn musl_sigaction<K: Kernel>(io: &mut K, number: i32, input: Action) -> (r: bool)
    requires old(io).libc() is Musl, 1 <= number < 127,
        input == default_request(Libc::Musl,number,false),
    ensures reset_effect(old(io),final(io),number,r),
{ include!(concat!(env!("NATIVE_DELIVERY"), "/musl-sigaction.rs")) }

fn reset<K: Kernel>(io: &mut K, number: i32, handler: usize) -> (r: bool)
    requires handler == 0, 1 <= number < 127,
    ensures reset_effect(old(io),final(io),number,r),
{
    match io.exit_libc() {
        Libc::Gnu => { include!(concat!(env!("NATIVE_DELIVERY"), "/gnu-reset.rs")) },
        Libc::Musl => include!(concat!(env!("NATIVE_DELIVERY"), "/musl-reset.rs")),
    }
}

// On success the selected pending signal has to be considered at the
// unmask boundary. A terminating action leaves no returning mask receipt.
pub(super) proof fn terminal_at_unblock<K: StateView>(before: &K, after: &K, n: i32)
    requires returning_unblock(before,after,n),
        before.state(n).pending && before.state(n).blocked.contains(n)
            || after.chronology().last()->Mask_2.signals.contains(n),
        action(before.state(n),n,before.job_control()) is Terminated,
    ensures after.chronology().last()->Mask_1 != 0,
{}

fn thread_send<K: Kernel>(io: &mut K, opcode: i64, args: [i64;6], Ghost(n): Ghost<i32>) -> (r: Result<(),i32>)
    requires abi::admitted(old(io).libc(),n), (opcode,args) == thread_request(old(io),n),
    ensures fixed(old(io),final(io)), sends(old(io),final(io),n,r is Ok),
        r == native_stop::unit(final(io).chronology().last()->ExitSend_0.raw),
{
    let raw = io.raw_send(opcode,args,Ghost(n));
    match io.exit_libc() {
        Libc::Gnu => if raw < 0 { Err((-raw) as i32) } else { Ok(()) },
        Libc::Musl => {
            let (value,errno) = musl_return(raw);
            if value < 0 { Err(errno) } else { Ok(()) }
        },
    }
}

fn gnu_raise<K: Kernel>(io: &mut K, number: i32) -> (r: Result<(), i32>)
    requires old(io).libc() is Gnu, abi::admitted(old(io).libc(),number),
    ensures fixed(old(io),final(io)), sends(old(io),final(io),number,r is Ok),
{
    let opcode = match io.linux_target().architecture() {
        Abi::Arm => include!(concat!(env!("NATIVE_DELIVERY"), "/aarch64-tgkill.rs")),
        Abi::X86 => include!(concat!(env!("NATIVE_DELIVERY"), "/x86_64-tgkill.rs")),
    };
    include!(concat!(env!("NATIVE_DELIVERY"), "/gnu-raise.rs"))
}

pub(super) open spec fn musl_sends<K: StateView>(before: &K, after: &K, n: i32, succeeded: bool) -> bool {
    let initial = before.state(n);
    let start = State { blocked: blockable(initial.blocked.union((Mask { word: APP_MASK }).members())), ..initial };
    let (pending, sent) = send(start,n,before.job_control(),succeeded);
    let request = after.chronology()[before.chronology().len() as int];
    let (settled, restored) = settled(State { blocked: initial.blocked, ..pending },n,before.job_control());
    &&& after.state(n) == settled
    &&& sent_to_caller(before,n,request,succeeded)
    &&& !(sent is Terminated)
    &&& can_return(restored,after.resumed())
    &&& after.chronology() == before.chronology().push(request).push(NativeEvent::ExitDelivery(restored))
}

fn musl_raise<K: Kernel>(io: &mut K, number: i32) -> (r: Result<(), i32>)
    requires old(io).libc() is Musl, abi::admitted(old(io).libc(),number),
    ensures fixed(old(io),final(io)), final(io).state(number).blocked == old(io).state(number).blocked,
        final(io).state(number).disposition == old(io).state(number).disposition,
        final(io).chronology().len() == old(io).chronology().len() + 2,
        musl_sends(old(io),final(io),number,r is Ok),
        !old(io).state(number).blocked.contains(number) ==> !final(io).state(number).pending,
        r is Ok && !old(io).state(number).blocked.contains(number) ==>
            !(action(old(io).state(number),number,old(io).job_control()) is Terminated),
{
    let opcode = match io.linux_target().architecture() {
        Abi::Arm => include!(concat!(env!("NATIVE_DELIVERY"), "/aarch64-tkill.rs")),
        Abi::X86 => include!(concat!(env!("NATIVE_DELIVERY"), "/x86_64-tkill.rs")),
    };
    include!(concat!(env!("NATIVE_DELIVERY"), "/musl-raise.rs"))
}

pub(super) struct Exit<K: Kernel> {
    native: K,
    stage: Ghost<ExitPhase>,
}

impl<K: Kernel> Exit<K> {
    pub(super) closed spec fn thread(&self) -> K { self.native }

    pub(super) fn from_return(mut native: K, status: WaitStatus) -> (exit: Self)
        ensures exit.phase() is Ready, returning_cut(&native,&exit.thread(),status),
    {
        native.observe_return(status);
        Self { native, stage:Ghost(ExitPhase::Ready) }
    }

    pub(super) fn into_thread(self) -> (native: K)
        ensures native == self.thread(),
    { self.native }

    fn native_unblock(&mut self, signal: i32) -> (admitted: bool)
        requires 1 <= signal < 127,
        ensures final(self).stage@ == old(self).stage@, fixed(&old(self).native,&final(self).native),
            admitted == abi::admitted(old(self).native.libc(),signal),
            !admitted ==> final(self).native == old(self).native,
            admitted ==> returning_unblock(&old(self).native,&final(self).native,signal),
    {
        include!(concat!(env!("NATIVE_DELIVERY"), "/exit-unblock.rs"))
    }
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
            ExitPhase::Reset(n) => reset_effect(a,b,n,false) || reset_effect(a,b,n,true),
            ExitPhase::Refused(n) => !abi::admitted(a.libc(),n) && unchanged(a,b,n),
            ExitPhase::Unblocked(n) => abi::admitted(a.libc(),n) && fixed(a,b) && returning_unblock(a,b,n),
            ExitPhase::Raised(n) => raise_effect(a,b,n,false) || raise_effect(a,b,n,true),
        }
    }

    fn reset(&mut self, signal: i32) {
        let r = include!(concat!(env!("NATIVE_DELIVERY"), "/exit-reset.rs"));
        self.stage = Ghost(ExitPhase::Reset(signal));
        assert(reset_effect(&old(self).native,&self.native,signal,r));
        assert(self.step(old(self)));
    }

    fn unblock(&mut self, signal: i32) -> (admitted: bool) {
        let admitted = self.native_unblock(signal);
        self.stage = Ghost(if admitted { ExitPhase::Unblocked(signal) } else { ExitPhase::Refused(signal) });
        admitted
    }

    fn raise(&mut self, signal: i32) {
        let r = include!(concat!(env!("NATIVE_DELIVERY"), "/exit-raise.rs"));
        self.stage = Ghost(ExitPhase::Raised(signal));
        assert(raise_effect(&old(self).native,&self.native,signal,r is Ok));
        assert(self.step(old(self)));
    }
}

pub(super) open spec fn raise_effect<K: StateView>(before: &K, after: &K, n: i32, succeeded: bool) -> bool {
    &&& fixed(before,after)
    &&& if before.libc() is Gnu { sends(before,after,n,succeeded) } else { musl_sends(before,after,n,succeeded) }
}

fn raise<K: Kernel>(io: &mut K, signal: i32) -> (r: Result<(),i32>)
    requires abi::admitted(old(io).libc(),signal),
    ensures raise_effect(old(io),final(io),signal,r is Ok),
{
    match io.exit_libc() {
        Libc::Gnu => gnu_raise(io,signal),
        Libc::Musl => musl_raise(io,signal),
    }
}

pub(super) fn exit_status<K: Kernel>(io: &mut Exit<K>, status: WaitStatus) -> (r: i32)
    requires old(io).phase() is Ready,
    ensures completion::exit_phase(status, final(io).phase()), completion::exit_path(status,old(io),final(io)),
        r == completion::returning_code(status), 0 <= r <= 255,
{
    let low = status.0 as u8;
    assert((low & 127u8) <= 127u8) by (bit_vector);
    include!(concat!(env!("NATIVE_DELIVERY"), "/exit.rs"))
}

} // verus!
