//! SIGCHLD wakes the waiter. Only waitpid on the owned child establishes exit.

#[cfg(verus_keep_ghost)]
use super::{
    child::WaitStatus,
    signals::{self, SignalState},
};
#[cfg(verus_keep_ghost)]
use vstd::{iset::ISet, prelude::*};

use super::supervision::{Delivery, WatchedSignals};

pub(super) enum Notice<D> {
    ChildChanged,
    Retry,
    Signal(D),
}

// Linux signal numbers shared by the blocked set and receipt decoder.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const WATCHED: WatchedSignals = WatchedSignals {
    child: 17,
    cont: 18,
    stop: [20, 21, 22],
    interrupt_quit: [2, 3],
    ordinary: [1, 15, 10, 12],
};
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const INTERRUPTED: i32 = 4;

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == match sample {
    Ok(Some((number, signal, from_kernel))) => Ok(WATCHED.classified(number,signal,from_kernel)),
    Ok(None) | Err(INTERRUPTED) => Ok(Notice::Retry),
    Err(error) => Err(error),
},))]
pub(super) fn received<S>(
    sample: Result<Option<(i32, S, bool)>, i32>,
) -> Result<Notice<Delivery<S>>, i32> {
    match sample {
        Ok(Some((number, signal, from_kernel))) => {
            Ok(WATCHED.classify(number, signal, from_kernel))
        }
        Ok(None) | Err(INTERRUPTED) => Ok(Notice::Retry),
        Err(error) => Err(error),
    }
}

verus! {
    /// Positions in a fair execution. At waitable_at the direct child's
    /// terminal status is available to this parent, including any delay for
    /// other threads in the child's group or a tracer. Exclusive reaping keeps
    /// the status available. Notification can lag waitability. The pending bit
    /// can also come from another child or a stop.
    pub(super) struct Schedule {
        pub now: nat,
        pub waitable_at: nat,
        pub terminal: WaitStatus,
        pub notify_delay: nat,
        pub pending: bool,
    }

    pub(super) struct Clock {
        pub now: nat,
        pub waitable_at: nat,
        pub terminal: WaitStatus,
        pub notify_delay: nat,
    }

    /// Membership in the pending queues visible to the calling thread,
    /// sampled at a native operation's effect.
    pub(super) struct PendingSample {
        pub at: nat,
        pub signals: ISet<i32>,
    }

    pub(super) enum Observation {
        Wait(crate::native_wait::Attempt),
        Receive(crate::native_delivery::Attempt),
        ReadErrno(i32),
        Kill(crate::native_forward::Kill),
        ExitCut(WaitStatus),
        PrivateMask(crate::raw_signals::MaskCall,PendingSample,i32,i64),
        ExitSend(crate::native_stop::Syscall),
        Mask(crate::raw_signals::MaskCall,i64,PendingSample),
        Action(crate::raw_sigaction::ActionCall,i64,PendingSample),
        StopSyscall(crate::native_stop::Syscall),
    }

    // The supervised child has one observation order, separate from the
    // environmental clock used to state conditional progress.
    pub(super) trait Timeline: SignalState {
        spec fn clock(&self) -> Clock;
        spec fn pending(&self) -> ISet<i32>;
        spec fn owner(&self) -> (int,i32);
        spec fn chronology(&self) -> Seq<Observation>;
    }

    impl Clock {
        pub(super) open spec fn observed(self, pending: ISet<i32>) -> Schedule {
            Schedule { now:self.now, waitable_at:self.waitable_at,
                terminal:self.terminal, notify_delay:self.notify_delay,
                pending:pending.contains(17) }
        }
    }

    pub(super) trait Scheduled {
        spec fn schedule(&self) -> Schedule;
    }

    impl<T: Timeline + ?Sized> Scheduled for T {
        open spec fn schedule(&self) -> Schedule {
            self.clock().observed(self.pending())
        }
    }

    pub(super) open spec fn prefix(prior: Seq<Observation>, log: Seq<Observation>) -> bool {
        &&& prior.len() <= log.len()
        &&& forall|i: int| 0 <= i < prior.len() ==> #[trigger] log[i] == prior[i]
    }

    pub(super) proof fn prefix_push(log: Seq<Observation>, event: Observation)
        ensures prefix(log,log.push(event)),
    {}

    pub(super) proof fn prefix_transitive(a: Seq<Observation>, b: Seq<Observation>, c: Seq<Observation>)
        requires prefix(a,b), prefix(b,c),
        ensures prefix(a,c),
    {
        assert forall|i: int| 0 <= i < a.len() implies #[trigger] c[i] == a[i] by {
            assert(c[i] == b[i]);
        }
    }

    pub(super) open spec fn guarded<T:Timeline+?Sized>(state:&T) -> bool {
        signals::can_wait(signals::child_observation(state))
    }

    pub(super) open spec fn child_guard<T:Timeline+?Sized>(state:&T) -> (bool,signals::KernelAction) {
        (state.blocked().members().contains(17),state.disposition(17))
    }

    pub(super) open spec fn same_guard<T:Timeline+?Sized>(before:&T,after:&T) -> bool {
        child_guard(before) == child_guard(after)
    }

    pub(super) open spec fn same_configuration<T:SignalState+?Sized>(before:&T,after:&T) -> bool {
        &&& before.blocked() == after.blocked()
        &&& forall|signal:i32| #[trigger] after.disposition(signal) == before.disposition(signal)
    }

    pub(super) open spec fn undisturbed<T: Timeline + ?Sized>(before: &T, after: &T) -> bool {
        before.owner() == after.owner() && same_guard(before,after) && undrained(before.schedule(), after.schedule())
    }

    impl Schedule {
        pub(super) open spec fn notify_at(self) -> nat { self.waitable_at + self.notify_delay }

        pub(super) open spec fn wake_at(self) -> nat {
            if self.pending { self.now } else { self.notify_at() }
        }

        pub(super) open spec fn to_exit(self) -> nat {
            if self.now < self.waitable_at { (self.waitable_at - self.now) as nat } else { 0 }
        }
    }

    pub(super) open spec fn advances(a: Schedule, b: Schedule) -> bool {
        &&& a.now <= b.now
        &&& a.waitable_at == b.waitable_at
        &&& a.terminal == b.terminal
        &&& a.notify_delay == b.notify_delay
    }

    /// SIGCHLD remains blocked with its default disposition. Only the
    /// wrapper's synchronous wait may consume it. Coalescing retains an
    /// existing pending bit.
    pub(super) open spec fn undrained(a: Schedule, b: Schedule) -> bool {
        &&& advances(a, b)
        &&& a.pending || a.now < a.notify_at() <= b.now ==> b.pending
    }

    pub(super) open spec fn at_effect(s: Schedule, at: nat, pending: ISet<i32>) -> Schedule {
        Schedule { now:at, pending:pending.contains(17), ..s }
    }

    // The installing action can purge SIGCHLD. The incoming sample
    // still observes every outstanding notification until that effect.
    pub(super) open spec fn at_action(start:Schedule, step:Observation) -> bool {
        step matches Observation::Action(call,_,sample) && call.signal == 17
            && undrained(start,at_effect(start,sample.at,sample.signals))
    }

    /// A disposition may purge or a mask may make a signal eligible at the
    /// effect. Availability is preserved on each continuously guarded side.
    pub(super) open spec fn pending_effect(
        before: Schedule, after: Schedule, sample: PendingSample, remaining: ISet<i32>,
        guarded_before: bool, guarded_after: bool,
    ) -> bool {
        &&& before.now <= sample.at <= after.now
        &&& guarded_before ==> undrained(before,at_effect(before,sample.at,sample.signals))
        &&& guarded_after ==> undrained(at_effect(after,sample.at,remaining),after)
        &&& guarded_before && guarded_after ==> advances(before,after)
    }

    /// An unrelated action neither requires the calling thread's set to stay
    /// unchanged nor permits it to omit a due notification. The signal can
    /// arrive on either side of the action's effect.
    pub(super) proof fn guarded_arrival(terminal: WaitStatus)
        ensures ({
            let empty = ISet::<i32>::empty();
            let pending = empty.insert(17);
            let before = Clock { now:1, waitable_at:2, terminal, notify_delay:1 };
            let returned = Clock { now:3, ..before };
            let early = PendingSample { at:2, signals:empty };
            let late = PendingSample { at:3, signals:pending };
            &&& pending_effect(before.observed(empty),returned.observed(pending),early,empty,true,true)
            &&& pending_effect(before.observed(empty),returned.observed(pending),late,pending,true,true)
            &&& !pending_effect(before.observed(empty),returned.observed(empty),early,empty,true,true)
            &&& !pending_effect(before.observed(empty),returned.observed(pending),
                PendingSample { at:3, signals:empty },empty,true,true)
        }),
    {}

    pub(super) proof fn unpurged(
        before: Schedule, after: Schedule, sample: PendingSample, remaining: ISet<i32>,
    )
        requires pending_effect(before,after,sample,remaining,true,true),
            sample.signals.contains(17) == remaining.contains(17),
        ensures undrained(before,after),
    {
        let at = at_effect(before,sample.at,sample.signals);
        assert(at == at_effect(after,sample.at,remaining));
        undrained_chain(before,at,after);
    }

    pub(super) proof fn undrained_chain(a: Schedule, b: Schedule, c: Schedule)
        requires undrained(a,b), undrained(b,c),
        ensures undrained(a,c),
    {}

    // The parent observes a common elapsed clock but admits a fresh child epoch
    // only when spawn returns a handle. A failed launch can add a notification.
    pub(super) open spec fn pending_after_spawn(before:Schedule,after:Schedule,admitted:bool) -> bool {
        &&& before.now <= after.now
        &&& before.pending ==> after.pending
        &&& if admitted { after.notify_at() <= after.now ==> after.pending }
            else { advances(before,after) }
    }

    /// A pending SIGCHLD, or a notification still to come. A drained
    /// notification at this exact position cannot justify sleeping again.
    pub(super) open spec fn offered(s: Schedule) -> bool {
        s.pending || s.now < s.notify_at()
    }

    /// The kernel can make the child waitable during or after a poll that
    /// observed it live. Check all interleavings up to the next receive.
    pub(super) proof fn poll_to_receive(before: Schedule, after: Schedule, waiting: Schedule)
        requires before.now < before.waitable_at, undrained(before, after), undrained(after, waiting),
        ensures offered(waiting),
    {}

    /// Before the receiver dequeues a signal, the kernel schedule can pass
    /// the notification point without another consumer clearing SIGCHLD.
    pub(super) open spec fn still_waiting(s: Schedule, run: spec_fn(nat) -> Schedule) -> bool {
        forall|at: nat| s.now <= at ==> (#[trigger] run(at)).now == at && undrained(s, run(at))
    }

    pub(super) proof fn offered_later(before: Schedule, after: Schedule)
        requires offered(before), undrained(before,after),
        ensures offered(after),
    {}

    /// Weak scheduling fairness for a blocked receiver: a continuously
    /// available signal permits at least one service of that receiver.
    pub(super) open spec fn weak_fairness(
        from: nat, run: spec_fn(nat) -> Schedule, serviced: spec_fn(nat) -> bool,
    ) -> bool {
        (forall|at: nat| from <= at ==> (#[trigger] run(at)).pending)
            ==> (exists|at: nat| from <= at && #[trigger] serviced(at))
    }

    /// If a receive has not already returned, every fair continuation of
    /// the blocked call reaches a point with service and a pending signal.
    pub(super) closed spec fn serviceable(s: Schedule) -> bool {
        &&& s.now <= s.wake_at()
        &&& forall|run: spec_fn(nat) -> Schedule, serviced: spec_fn(nat) -> bool|
            still_waiting(s,run) && #[trigger] weak_fairness(s.wake_at(), run, serviced)
            ==> exists|at: nat| s.wake_at() <= at && #[trigger] serviced(at) && run(at).pending
    }

    pub(super) proof fn waiting_gets_serviced(s: Schedule)
        ensures serviceable(s) == offered(s),
    {
        if !offered(s) { drained_needs_poll(s); return; }
        assert forall|run: spec_fn(nat) -> Schedule, serviced: spec_fn(nat) -> bool|
            still_waiting(s,run) && #[trigger] weak_fairness(s.wake_at(), run, serviced)
            implies exists|at: nat| s.wake_at() <= at && #[trigger] serviced(at) && run(at).pending by {
            assert forall|at: nat| s.wake_at() <= at implies (#[trigger] run(at)).pending by {
                assert(undrained(s,run(at)));
            }
            let at = choose|at: nat| s.wake_at() <= at && #[trigger] serviced(at);
            assert(serviced(at) && run(at).pending);
        }
    }

    // After the sole coalesced wake is consumed, a fresh poll matters.
    // Continued sleep with no further service can now be fair.
    proof fn drained_needs_poll(s: Schedule)
        requires s.now >= s.notify_at(), !s.pending,
        ensures !serviceable(s),
    {
        let idle = |at:nat| false;
        let asleep = |at:nat| Schedule { now:at, ..s };
        assert(still_waiting(s,asleep));
        assert(!asleep(s.now).pending);
        assert(weak_fairness(s.wake_at(),asleep,idle));
    }

    // A failed receive other than EINTR leaves consumption uncertain.
    // Every other operation must explain any missing bit by a real dequeue.
    pub(super) open spec fn possible_dequeue(step:Observation) -> bool {
        step matches Observation::Receive(r) && (r.raw == 17 || r.raw < 0 && r.raw != -4)
    }

    #[verifier::opaque]
    pub(super) open spec fn may_drain(first:nat,log:Seq<Observation>) -> bool {
        exists|i:int| first <= i < log.len() && possible_dequeue(#[trigger] log[i])
    }

    pub(super) proof fn retain_dequeue(first:nat,prior:Seq<Observation>,log:Seq<Observation>)
        requires prefix(prior,log), first<=prior.len(),
        ensures may_drain(first,prior) || may_drain(prior.len(),log) ==> may_drain(first,log),
    {
        reveal(may_drain);
        if may_drain(first,prior) {
            let i = choose|i:int| first <= i < prior.len() && possible_dequeue(#[trigger] prior[i]);
            assert(prior[i] == log[i]);
        }
    }

    /// Only a successful synchronous receipt of SIGCHLD can clear the bit.
    /// Another queue may still hold it, or a new notification may arrive
    /// before the system call returns.
    pub(super) open spec fn consumed_at(a: Schedule, at: Schedule, b: Schedule) -> bool {
        undrained(a, at) && at.pending && undrained(Schedule { pending: false, ..at }, b)
    }

    pub(super) open spec fn consumed(a: Schedule, b: Schedule) -> bool {
        advances(a, b) && exists|at: Schedule| #[trigger] consumed_at(a, at, b)
    }

    /// An older notification can clear while the target is live, or stay
    /// pending through the target notification and then clear. Both histories
    /// are admitted for every finite notification lag.
    pub(super) proof fn receipt_orders(terminal: WaitStatus, waitable_at: nat, notify_delay: nat)
        requires waitable_at > 0,
        ensures {
            let sibling = Schedule { now: 0, waitable_at, terminal, notify_delay, pending: true };
            let coalesced = Schedule { now: sibling.notify_at(), ..sibling };
            &&& consumed_at(sibling, sibling, Schedule { pending: false, ..sibling })
            &&& consumed_at(sibling, sibling, coalesced)
            &&& consumed_at(sibling, coalesced, Schedule { pending: false, ..coalesced })
        },
    {}

    /// An older SIGCHLD either clears before the target notification (which
    /// then leaves a new pending bit) or clears late enough for the next poll
    /// to see the terminal child, even if that signal carried a sibling PID.
    pub(super) proof fn coalesced_or_new(a: Schedule, at: Schedule, b: Schedule)
        requires consumed_at(a, at, b),
        ensures at.now < a.notify_at() <= b.now ==> b.pending,
            at.now >= a.notify_at() ==> b.now >= a.waitable_at,
    {}
}
