//! Effects of the public wait-status signal path on the participating thread.

use crate::child::{Termination, WaitStatus};
use crate::completion::{self, ExitIo, ExitPhase};
use crate::native_delivery::{self as abi, Libc, Mask};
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
pub(super) trait StateView {
    spec fn libc(&self) -> Libc;
    spec fn state(&self, number: i32) -> State;
    spec fn pid(&self) -> i32;
    spec fn tid(&self) -> i32;
    spec fn job_control(&self) -> bool;
    spec fn resumed(&self) -> bool;
    spec fn observations(&self) -> Seq<Observation>;
}

pub(super) trait Kernel: StateView {
    fn target(&self) -> (r: Libc) ensures r == self.libc();
    fn getpid(&self) -> (r: i32) ensures r == self.pid();
    fn gettid(&self) -> (r: i32) ensures r == self.tid();
    fn thread_tid(&self) -> (r: i32) ensures r == self.tid();

    fn reset(&mut self, number: i32, handler: usize) -> (r: bool)
        requires handler == 0, 1 <= number < 127,
        ensures fixed(old(self),final(self)), final(self).observations() == old(self).observations(),
            r ==> abi::admitted(old(self).libc(),number) && !immutable(number),
            final(self).state(number) == reset_state(old(self).state(number),number,r);

    fn unblock(&mut self, how: i32, only: &Mask, no_output: bool, Ghost(number): Ghost<i32>) -> (r: bool)
        requires how == 1, no_output, only.members() == ISet::<i32>::empty().insert(number),
        ensures fixed(old(self),final(self)), changes_mask(old(self),final(self),number,
            if r { remove(old(self).state(number).blocked,only.members()) } else { old(self).state(number).blocked });

    fn tgkill(&mut self, pid: i32, tid: i32, number: i32) -> (r: Result<(), i32>)
        requires pid == old(self).pid(), tid == old(self).tid(), abi::admitted(old(self).libc(),number),
        ensures fixed(old(self),final(self)), sends(old(self),final(self),number,r);

    fn tkill(&mut self, tid: i32, number: i32) -> (r: Result<(), i32>)
        requires tid == old(self).tid(), abi::admitted(old(self).libc(),number),
        ensures fixed(old(self),final(self)), sends(old(self),final(self),number,r);

    fn block_app(&mut self, set: u64, Ghost(number): Ghost<i32>) -> (saved: Mask)
        requires set == APP_MASK,
        ensures fixed(old(self),final(self)), saved.members() == old(self).state(number).blocked,
            final(self).observations() == old(self).observations(),
            final(self).state(number) == (State {
                blocked: blockable(saved.members().union((Mask { word: set }).members())),
                ..old(self).state(number)
            });

    fn restore_mask(&mut self, set: Mask, Ghost(number): Ghost<i32>)
        ensures fixed(old(self),final(self)), changes_mask(old(self),final(self),number,set.members());
}

pub(super) open spec fn fixed<K: StateView + ?Sized>(before: &K, after: &K) -> bool {
    before.pid() == after.pid() && before.tid() == after.tid()
        && before.libc() == after.libc() && before.job_control() == after.job_control()
}

pub(super) open spec fn can_return(observation: Observation, resumed: bool) -> bool {
    !(observation is Terminated) && (observation is Stopped ==> resumed)
}

pub(super) open spec fn changes_mask<K: StateView + ?Sized>(before: &K, after: &K, n: i32, blocked: ISet<i32>) -> bool {
    let event = settled(State { blocked, ..before.state(n) },n,before.job_control());
    &&& after.state(n) == event.0
    &&& after.observations() == before.observations().push(event.1)
    &&& can_return(event.1, after.resumed())
}

pub(super) open spec fn sends<K: StateView + ?Sized>(before: &K, after: &K, n: i32, r: Result<(), i32>) -> bool {
    let step = if r is Ok { settled(State { pending: true, ..before.state(n) },n,before.job_control()) }
        else { (before.state(n),Observation::None) };
    &&& after.state(n) == step.0
    &&& after.observations() == before.observations().push(step.1)
    &&& can_return(step.1, after.resumed())
}

pub(super) open spec fn returning_unblock<K: StateView>(before: &K, after: &K, n: i32) -> bool {
    let blocked = before.state(n).blocked;
    changes_mask(before,after,n,blocked.remove(n)) || changes_mask(before,after,n,blocked)
}

// On success the selected pending signal has to be considered at the
// unmask boundary. A terminating action leaves no returning mask receipt.
pub(super) proof fn terminal_at_unblock<K: StateView>(before: &K, after: &K, n: i32)
    requires before.state(n).pending, action(before.state(n),n,before.job_control()) is Terminated,
    ensures !changes_mask(before,after,n,before.state(n).blocked.remove(n)),
{}

fn gnu_raise<K: Kernel>(io: &mut K, number: i32) -> (r: Result<(), i32>)
    requires old(io).libc() is Gnu, abi::admitted(old(io).libc(),number),
    ensures fixed(old(io),final(io)), sends(old(io),final(io),number,r),
{ include!(concat!(env!("NATIVE_DELIVERY"), "/gnu-raise.rs")) }

fn musl_raise<K: Kernel>(io: &mut K, number: i32) -> (r: Result<(), i32>)
    requires old(io).libc() is Musl, abi::admitted(old(io).libc(),number),
    ensures fixed(old(io),final(io)), final(io).state(number).blocked == old(io).state(number).blocked,
        final(io).state(number).disposition == old(io).state(number).disposition,
        final(io).observations().len() == old(io).observations().len() + 2,
        !old(io).state(number).blocked.contains(number) ==> !final(io).state(number).pending,
        r is Ok && !old(io).state(number).blocked.contains(number) ==>
            !(action(old(io).state(number),number,old(io).job_control()) is Terminated),
{ include!(concat!(env!("NATIVE_DELIVERY"), "/musl-raise.rs")) }

pub(super) struct Exit<K: Kernel> {
    native: K,
    stage: Ghost<ExitPhase>,
}

impl<K: Kernel> Exit<K> {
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

    fn reset(&mut self, signal: i32) {
        include!(concat!(env!("NATIVE_DELIVERY"), "/exit-reset.rs"));
        self.stage = Ghost(ExitPhase::Reset(signal));
    }

    fn unblock(&mut self, signal: i32) -> (admitted: bool) {
        let admitted = self.native_unblock(signal);
        self.stage = Ghost(if admitted { ExitPhase::Unblocked(signal) } else { ExitPhase::Refused(signal) });
        admitted
    }

    fn raise(&mut self, signal: i32) {
        include!(concat!(env!("NATIVE_DELIVERY"), "/exit-raise.rs"));
        self.stage = Ghost(ExitPhase::Raised(signal));
    }
}

fn raise<K: Kernel>(io: &mut K, signal: i32)
    requires abi::admitted(old(io).libc(),signal),
    ensures fixed(old(io),final(io)), final(io).state(signal).blocked == old(io).state(signal).blocked,
        final(io).state(signal).disposition == old(io).state(signal).disposition,
{
    match io.target() {
        Libc::Gnu => { let _ = gnu_raise(io,signal); }
        Libc::Musl => { let _ = musl_raise(io,signal); }
    }
}

pub(super) fn exit_status<K: Kernel>(io: &mut Exit<K>, status: WaitStatus) -> (r: i32)
    requires old(io).phase() is Ready,
    ensures completion::exit_phase(status, final(io).phase()),
        r == completion::returning_code(status), 0 <= r <= 255,
{
    let low = status.0 as u8;
    assert((low & 127u8) <= 127u8) by (bit_vector);
    include!(concat!(env!("NATIVE_DELIVERY"), "/exit.rs"))
}

} // verus!
