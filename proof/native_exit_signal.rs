//! Effects of the public wait-status signal path on the participating thread.

use crate::child::{Termination, WaitStatus};
use crate::completion::{self, ExitIo, ExitPhase};
use crate::native_delivery::{self as abi, Libc, Mask};
use crate::native_stop;
use crate::wake::{self, Observation as NativeEvent};
use vstd::prelude::*;

include!(concat!(env!("NATIVE_DELIVERY"), "/mask-operations.rs"));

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

pub(super) open spec fn default_ignores(n: i32) -> bool { matches!(n, 17 | 18 | 23 | 28) }
pub(super) open spec fn immutable(n: i32) -> bool { n == 9 || n == 19 }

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

pub(super) open spec fn reset_state(state: State, n: i32, succeeded: bool) -> State {
    if succeeded { State { disposition: 0, pending: state.pending && !default_ignores(n), ..state } }
    else { state }
}

pub(super) open spec fn remove(set: ISet<i32>, one: ISet<i32>) -> ISet<i32> { set.difference(one) }
pub(super) open spec fn blockable(set: ISet<i32>) -> ISet<i32> { set.remove(9).remove(19) }

// The raw operations below are scoped to a valid calling thread, a stable
// process disposition, and the selected signal. A disposition change by a
// handler, ptracer, or another actor lies outside this selected-signal law.
pub(super) trait StateView: native_stop::Kernel {
    spec fn job_control(&self) -> bool;
    spec fn resumed(&self) -> bool;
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

    fn exit_sigaction(&mut self, number: i32, handler: usize, with_old: bool) -> (r: bool)
        requires handler == 0, with_old, abi::admitted(old(self).libc(),number),
        ensures fixed(old(self),final(self)), final(self).chronology() == old(self).chronology(),
            r ==> !immutable(number),
            final(self).state(number) == reset_state(old(self).state(number),number,r);

    fn abort_lock(&mut self) ensures unchanged(old(self),final(self),SIGABRT);
    fn abort_unlock(&mut self) ensures unchanged(old(self),final(self),SIGABRT);

    fn unblock(&mut self, how: i32, only: &Mask, no_output: bool, Ghost(number): Ghost<i32>) -> (r: bool)
        requires how == 1, no_output, only.members() == ISet::<i32>::empty().insert(number),
        ensures fixed(old(self),final(self)), changes_mask(old(self),final(self),number,
            if r { remove(old(self).state(number).blocked,only.members()) } else { old(self).state(number).blocked });

    fn tgkill(&mut self, pid: i32, tid: i32, number: i32) -> (r: Result<(), i32>)
        requires pid as i64 == old(self).pid(), tid as i64 == old(self).tid(), abi::admitted(old(self).libc(),number),
        ensures fixed(old(self),final(self)), sends(old(self),final(self),number,r is Ok);

    fn tkill(&mut self, tid: i32, number: i32) -> (r: Result<(), i32>)
        requires tid as i64 == old(self).tid(), abi::admitted(old(self).libc(),number),
        ensures fixed(old(self),final(self)), sends(old(self),final(self),number,r is Ok);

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

pub(super) open spec fn sends<K: StateView + ?Sized>(before: &K, after: &K, n: i32, succeeded: bool) -> bool {
    let step = send(before.state(n),n,before.job_control(),succeeded);
    &&& after.state(n) == step.0
    &&& after.chronology() == before.chronology().push(NativeEvent::ExitDelivery(step.1))
    &&& can_return(step.1, after.resumed())
}

pub(super) open spec fn send(state: State, n: i32, job_control: bool, succeeded: bool) -> (State, Observation) {
    if succeeded { settled(State { pending: true, ..state },n,job_control) }
    else { (state,Observation::None) }
}

pub(super) open spec fn returning_unblock<K: StateView>(before: &K, after: &K, n: i32) -> bool {
    let blocked = before.state(n).blocked;
    changes_mask(before,after,n,blocked.remove(n)) || changes_mask(before,after,n,blocked)
}

pub(super) open spec fn reset_effect<K: StateView>(before: &K, after: &K, n: i32, succeeded: bool) -> bool {
    let state = before.state(n);
    let updated = reset_state(state,n,succeeded);
    &&& fixed(before,after)
    &&& (succeeded ==> abi::admitted(before.libc(),n) && !immutable(n))
    &&& if n == SIGABRT {
        let (value,event) = settled(updated,n,before.job_control());
        after.state(n) == value && after.chronology() == before.chronology().push(NativeEvent::ExitDelivery(event))
            && can_return(event,after.resumed())
    } else {
        after.state(n) == updated && before.chronology() == after.chronology()
    }
}

fn protected_sigaction<K: Kernel>(io: &mut K, number: i32, selected: usize, with_old: bool) -> (r: bool)
    requires abi::admitted(old(io).libc(),number), selected == 0, with_old,
    ensures reset_effect(old(io),final(io),number,r),
{ include!(concat!(env!("NATIVE_DELIVERY"), "/protected-sigaction.rs")) }

fn musl_sigaction<K: Kernel>(io: &mut K, number: i32, selected: usize, with_old: bool) -> (r: bool)
    requires old(io).libc() is Musl, 1 <= number < 127, selected == 0, with_old,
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
    requires before.state(n).pending, action(before.state(n),n,before.job_control()) is Terminated,
    ensures !changes_mask(before,after,n,before.state(n).blocked.remove(n)),
{}

fn gnu_raise<K: Kernel>(io: &mut K, number: i32) -> (r: Result<(), i32>)
    requires old(io).libc() is Gnu, abi::admitted(old(io).libc(),number),
    ensures fixed(old(io),final(io)), sends(old(io),final(io),number,r is Ok),
{ include!(concat!(env!("NATIVE_DELIVERY"), "/gnu-raise.rs")) }

pub(super) open spec fn musl_sends<K: StateView>(before: &K, after: &K, n: i32, succeeded: bool) -> bool {
    let initial = before.state(n);
    let start = State { blocked: blockable(initial.blocked.union((Mask { word: APP_MASK }).members())), ..initial };
    let (pending, sent) = send(start,n,before.job_control(),succeeded);
    let (settled, restored) = settled(State { blocked: initial.blocked, ..pending },n,before.job_control());
    &&& after.state(n) == settled
    &&& after.chronology() == before.chronology().push(NativeEvent::ExitDelivery(sent)).push(NativeEvent::ExitDelivery(restored))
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
{ include!(concat!(env!("NATIVE_DELIVERY"), "/musl-raise.rs")) }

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
        proof {
            let blocked = self.native.state(signal).blocked;
            assert(remove(blocked,ISet::<i32>::empty().insert(signal)) =~= blocked.remove(signal));
        }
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
