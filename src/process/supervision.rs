//! Supervise a child using the observations and effects supplied by the OS.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use super::child::{self, Child, WaitError, WaitStatus};
#[cfg(verus_keep_ghost)]
use super::reap::{Cleanup, before_cleanup};
#[cfg(verus_keep_ghost)]
use super::wake;
use super::wake::Notice;

pub(super) enum SignalKind {
    Stop(i32),
    Continue,
    InterruptOrQuit,
    Other,
}

pub(super) struct Delivery<Signal> {
    pub(super) signal: Signal,
    pub(super) kind: SignalKind,
    pub(super) from_kernel: bool,
}

verus! {
    impl<S> Delivery<S> {
        pub(super) open spec fn tty_group_signal(&self) -> bool {
            self.from_kernel && (self.kind is Stop || self.kind is InterruptOrQuit)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S> Delivery<S> {
    /// Linux sends terminal key signals and background-I/O stops to the job
    /// group. A tty hangup can send HUP and CONT to the session leader alone.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.tty_group_signal(),))]
    fn kernel_tty_group_signal(&self) -> bool {
        self.from_kernel && matches!(self.kind, SignalKind::Stop(_) | SignalKind::InterruptOrQuit)
    }
}

/// The same Linux ABI numbers drive the blocked set and the receive policy.
pub(super) struct WatchedSignals {
    pub(super) child: i32,
    pub(super) cont: i32,
    pub(super) stop: [i32; 3],
    pub(super) interrupt_quit: [i32; 2],
    pub(super) ordinary: [i32; 4],
}

proof_trait! {
    trait SignalReceipt {
        spec {
            spec fn raw(&self) -> i32;
            spec fn failure(&self) -> Self::Error;
            spec fn os_errno(error: &Self::Error) -> Option<i32>;
            spec fn named(number: i32) -> Option<Self::Signal>;
            spec fn origin(&self) -> i32;
        }
        type Error;
        type Signal;
        fn number(&self) -> (n: i32) { ensures n == self.raw(), }
        fn last_error(&self) -> (e: Self::Error) {
            requires self.raw() < 0, ensures e == self.failure(),
        }
        fn errno(error: &Self::Error) -> (n: Option<i32>) { ensures n == Self::os_errno(error), }
        fn named_signal(number: i32) -> (s: Option<Self::Signal>) {
            requires number >= 0, ensures s == Self::named(number),
        }
        fn code(&self) -> (c: i32) { requires self.raw() >= 0, ensures c == self.origin(), }
    }
}

verus! {
    impl WatchedSignals {
        pub(super) open spec fn classified<S>(&self, raw: i32, signal: S, from_kernel: bool) -> Notice<Delivery<S>> {
            if raw == self.child { Notice::ChildChanged }
            else if self.stop@.contains(raw) { Notice::Signal(Delivery { signal, kind: SignalKind::Stop(raw), from_kernel }) }
            else if raw == self.cont { Notice::Signal(Delivery { signal, kind: SignalKind::Continue, from_kernel }) }
            else if self.interrupt_quit@.contains(raw) { Notice::Signal(Delivery { signal, kind: SignalKind::InterruptOrQuit, from_kernel }) }
            else if self.ordinary@.contains(raw) { Notice::Signal(Delivery { signal, kind: SignalKind::Other, from_kernel }) }
            else { Notice::Retry }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl WatchedSignals {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r@ == self.ordinary@ + self.interrupt_quit@ + self.stop@ + seq![self.cont, self.child],
    ))]
    pub(super) fn members(&self) -> [i32; 11] {
        let [hup, term, usr1, usr2] = self.ordinary;
        let [interrupt, quit] = self.interrupt_quit;
        let [tstp, ttin, ttou] = self.stop;
        [
            hup, term, usr1, usr2, interrupt, quit, tstp, ttin, ttou, self.cont, self.child,
        ]
    }

    /// A negative sigwaitinfo result owns errno. Only a successful result
    /// supplies an initialized siginfo_t and a signal number to interpret.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == if receipt.raw() < 0 {
            let error = receipt.failure();
            if I::os_errno(&error) == Some(interrupted) { Ok(Notice::Retry) } else { Err(error) }
        } else {
            match I::named(receipt.raw()) {
                Some(s) => Ok(self.classified(receipt.raw(), s, receipt.origin() == kernel)),
                None => Ok(Notice::Retry),
            }
        },
    ))]
    pub(super) fn received<I: SignalReceipt>(
        &self,
        receipt: &I,
        interrupted: i32,
        kernel: i32,
    ) -> Result<Notice<Delivery<I::Signal>>, I::Error> {
        let number = receipt.number();
        if number < 0 {
            let error = receipt.last_error();
            return if I::errno(&error) == Some(interrupted) {
                Ok(Notice::Retry)
            } else {
                Err(error)
            };
        }
        let Some(signal) = I::named_signal(number) else {
            return Ok(Notice::Retry);
        };
        Ok(self.classify(number, signal, receipt.code() == kernel))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == self.classified(raw, signal, from_kernel),
    ))]
    pub(super) fn classify<S>(
        &self,
        raw: i32,
        signal: S,
        from_kernel: bool,
    ) -> Notice<Delivery<S>> {
        let kind = if raw == self.child {
            return Notice::ChildChanged;
        } else if self.stop.contains(&raw) {
            SignalKind::Stop(raw)
        } else if raw == self.cont {
            SignalKind::Continue
        } else if self.interrupt_quit.contains(&raw) {
            SignalKind::InterruptOrQuit
        } else if self.ordinary.contains(&raw) {
            SignalKind::Other
        } else {
            return Notice::Retry;
        };
        Notice::Signal(Delivery {
            signal,
            kind,
            from_kernel,
        })
    }
}

/// Address the session's child or the group established at spawn.
#[derive(Clone, Copy)]
pub(super) enum Target {
    Process,
    Group,
}

verus! {
    pub(super) enum Phase<E> {
        Initial,
        Blocked,
        Polled,
        Forwarded,
        Failed(E),
        Reaped(WaitStatus),
        Cleaning(E, Cleanup<E>),
    }

    impl<E> Phase<E> {
        pub(super) open spec fn supervising(self) -> bool {
            self is Initial || self is Polled || self is Forwarded
        }

        pub(super) open spec fn outcome(self, result: Result<WaitStatus,E>) -> bool {
            match result { Ok(status) => self == Self::Reaped(status), Err(error) => self == Self::Failed(error) }
        }
    }

    pub(super) struct Observations<S, E> {
        pub pid: i32,
        pub shared: bool,
        pub phase: Phase<E>,
        // Whether a nonterminal poll followed this receipt.
        pub pending: Option<(Delivery<S>, bool)>,
        pub job: JobControl,
        pub suspended: Option<i32>,
        pub unrestored_stop: Option<super::signals::UnrestoredStop<E>>,
    }

    pub(super) open spec fn address(shared: bool) -> Target {
        if shared { Target::Process } else { Target::Group }
    }

    pub(super) open spec fn polled<S,E>(old: Observations<S,E>, new: Observations<S,E>, before: wake::Schedule,
        after: wake::Schedule, result: Result<Child,E>) -> bool {
        &&& new == Observations {
            phase: match result {
                Ok(Child::Exited(status)) => Phase::Reaped(status),
                Err(error) => Phase::Failed(error),
                _ => Phase::Polled,
            },
            pending: match old.pending { Some((d,_)) => Some((d,true)), None => None },
            job: match result { Ok(state) => old.job.observed(state), Err(_) => old.job },
            suspended: None, ..old
        }
        &&& wake::undrained(before, after)
        &&& match result {
            Ok(Child::Exited(_)) | Err(_) => true,
            _ => before.now < before.waitable_at && before.now < after.now,
        }
    }

    pub(super) open spec fn ready<S,E>(state: Observations<S,E>, rejected: bool) -> bool {
        state.phase == (if rejected { Phase::Blocked } else { Phase::Initial }) && state.unrestored_stop is None && state.pending is None
            && state.job.stopped_by is None && state.job.requested is None
    }
}

proof_trait! {
    trait DirectChild {
        spec {
            spec fn state(&self) -> Observations<Self::Signal, Self::Error>;
            spec fn schedule(&self) -> wake::Schedule;
            spec fn lost(error: Self::Error) -> bool;
            spec fn gone(error: Self::Error) -> bool;
        }

        type Signal;
        type Error: WaitError;

        fn pid(&self) -> (id: i32) { ensures id == self.state().pid, }

        fn wait_raw(&mut self) -> (observed: Result<Option<(i32,i32)>, Self::Error>) {
            requires old(self).state().phase.supervising(),
            ensures polled(old(self).state(), final(self).state(), old(self).schedule(), final(self).schedule(),
                child::interpreted(old(self).state().pid, observed)),
        }

        fn suspend(&mut self, signal: i32) -> (result: Result<(), Self::Error>) {
            requires old(self).state().phase is Polled, old(self).state().suspended is None,
                old(self).state().job.eligible_stop() == Some(signal),
            ensures
                final(self).state().unrestored_stop matches Some(stop) ==> result is Err && stop.signal == signal,
                final(self).state() == (Observations { suspended: Some(signal),
                    unrestored_stop: final(self).state().unrestored_stop,
                    phase: match result { Err(e) => Phase::Failed(e), _ => Phase::Polled }, ..old(self).state() }),
                wake::undrained(old(self).schedule(), final(self).schedule()),
        }

        fn receive(&mut self) -> (result: Result<Notice<Delivery<Self::Signal>>, Self::Error>) {
            requires old(self).state().phase is Polled, old(self).state().suspended == old(self).state().job.eligible_stop(),
                wake::wake_by_notification(old(self).schedule()),
            ensures
                final(self).state() == (Observations {
                    job: {
                        let prior = old(self).state().job.after_matching();
                        match result { Ok(Notice::Signal(d)) => prior.requested_by(d.kind), _ => prior }
                    },
                    pending: match result { Ok(Notice::Signal(d)) => Some((d,false)), _ => None },
                    phase: match result { Err(e) => Phase::Failed(e), _ => Phase::Polled }, ..old(self).state()
                }),
                if result matches Ok(Notice::ChildChanged) { wake::consumed(old(self).schedule(), final(self).schedule()) }
                else { wake::undrained(old(self).schedule(), final(self).schedule()) },
        }

        fn forward(&mut self, target: Target, delivery: Delivery<Self::Signal>) -> (_result: ()) {
            requires old(self).state().phase is Polled, target == address(old(self).state().shared),
                old(self).state().pending matches Some((seen, repolled)) && seen == delivery
                    && (target is Process ==> !delivery.tty_group_signal() && (delivery.kind is Continue ==> repolled)),
            ensures
                final(self).state() == (Observations { pending: None, phase: Phase::Forwarded, ..old(self).state() }),
                wake::undrained(old(self).schedule(), final(self).schedule()),
        }

        fn lost_child(error: &Self::Error) -> (lost: bool) { ensures lost == Self::lost(*error), }
        fn no_such_process(error: &Self::Error) -> (gone: bool) { ensures gone == Self::gone(*error), }
        fn poll(&mut self, error: &Self::Error) -> (r: Result<Option<WaitStatus>, Self::Error>) {
            requires old(self).state().phase == before_cleanup(old(self).state().phase is Blocked,*error), !Self::lost(*error),
            ensures final(self).state() == (Observations {
                phase: Phase::Cleaning(*error, Cleanup::Probed(r)), ..old(self).state()
            }),
        }
        fn terminate(&mut self) -> (r: Result<(), Self::Error>) {
            requires old(self).state().phase matches Phase::Cleaning(_,Cleanup::Probed(Ok(None))),
            ensures final(self).state() == (Observations {
                phase: Phase::Cleaning(old(self).state().phase->Cleaning_0, Cleanup::Signaled(r)), ..old(self).state()
            }),
        }
        fn reap(&mut self) -> (r: Result<WaitStatus,Self::Error>) {
            requires old(self).state().phase matches Phase::Cleaning(_,Cleanup::Signaled(r))
                && (r is Ok || Self::gone(r->Err_0)),
            ensures final(self).state() == (Observations {
                phase: Phase::Cleaning(old(self).state().phase->Cleaning_0, Cleanup::Waited(r)), ..old(self).state()
            }),
        }
    }
}

pub(super) struct JobControl {
    pub stopped_by: Option<i32>,
    pub requested: Option<i32>,
}

verus! {
    impl JobControl {
        pub(super) open spec fn observed(self, child: Child) -> Self {
            match child {
                Child::Stopped(n) => Self { stopped_by: Some(n), ..self },
                Child::Continued => Self { stopped_by: None, requested: None },
                _ => self,
            }
        }

        pub(super) open spec fn after_matching(self) -> Self {
            Self { requested: if self.stopped_by is Some { None } else { self.requested }, ..self }
        }

        pub(super) open spec fn requested_by(self, kind: SignalKind) -> Self {
            Self { requested: match kind { SignalKind::Stop(n) => Some(n), SignalKind::Continue => None, _ => self.requested }, ..self }
        }

        pub(super) open spec fn eligible_stop(&self) -> Option<i32> {
            if self.stopped_by == self.requested { self.requested } else { None }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl JobControl {
    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        ensures *final(self) == old(self).observed(child),
            result == match child { Child::Exited(status) => Some(status), _ => None },
    ))]
    fn observe(&mut self, child: Child) -> Option<WaitStatus> {
        match child {
            Child::Unchanged => (),
            Child::Stopped(signal) => self.stopped_by = Some(signal),
            Child::Continued => {
                self.stopped_by = None;
                self.requested = None;
            }
            Child::Exited(status) => return Some(status),
        }
        None
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        ensures *final(self) == old(self).after_matching(), result == old(self).eligible_stop(),
    ))]
    fn matching_stop(&mut self) -> Option<i32> {
        let stopped = self.stopped_by?;
        let requested = self.requested.take()?;
        if stopped == requested {
            Some(requested)
        } else {
            None
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures *final(self) == old(self).requested_by(*kind),
    ))]
    fn request(&mut self, kind: &SignalKind) {
        match *kind {
            SignalKind::Stop(signal) => self.requested = Some(signal),
            SignalKind::Continue => self.requested = None,
            SignalKind::Other | SignalKind::InterruptOrQuit => (),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).state().phase.supervising(),
    ensures polled(old(io).state(), final(io).state(), old(io).schedule(), final(io).schedule(), r),
        r matches Ok(Child::Exited(status)) ==> child::decoded(status.0) == Some(Child::Exited(status)),
))]
fn poll_child<S: DirectChild>(io: &mut S) -> Result<Child, S::Error> {
    let pid = io.pid();
    child::poll(pid, io.wait_raw())
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires ready(old(effects).state(),false), old(effects).state().shared == shared_group,
    ensures final(effects).state().phase.outcome(result),
        final(effects).state().pid == old(effects).state().pid, final(effects).state().shared == shared_group,
        result matches Ok(status) ==> child::decoded(status.0) == Some(Child::Exited(status))
            && final(effects).state().unrestored_stop is None,
))]
pub(super) fn supervise<S: DirectChild>(
    effects: &mut S,
    shared_group: bool,
) -> Result<WaitStatus, S::Error> {
    let target = if shared_group {
        Target::Process
    } else {
        Target::Group
    };
    let mut job = JobControl {
        stopped_by: None,
        requested: None,
    };
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            effects.state().pid == old(effects).state().pid, effects.state().shared == shared_group, target == address(shared_group),
            effects.state().phase.supervising(), effects.state().unrestored_stop is None, job == effects.state().job,
            // Only these deliveries may remain unforwarded at the next poll.
            match effects.state().pending {
                None => true,
                Some((delivery, repolled)) => shared_group && (delivery.tty_group_signal()
                    || (!delivery.from_kernel && delivery.kind is Continue && job.stopped_by is None && repolled)),
            },
        decreases effects.schedule().to_exit(),
    ))]
    loop {
        if let Some(status) = job.observe(poll_child(effects)?) {
            return Ok(status);
        }
        // A stop signal and the child's wait status can arrive in either order.
        if let Some(signal) = job.matching_stop() {
            effects.suspend(signal)?;
        }
        let Notice::Signal(delivery) = effects.receive()? else {
            continue;
        };
        job.request(&delivery.kind);
        if shared_group && matches!(delivery.kind, SignalKind::Continue) {
            if let Some(status) = job.observe(poll_child(effects)?) {
                return Ok(status);
            }
            // A kernel CONT can target the session leader even when the child
            // is running and has a CONT handler. Forward it after the repoll.
            if !delivery.from_kernel && job.stopped_by.is_none() {
                continue;
            }
        }
        if !shared_group || !delivery.kernel_tty_group_signal() {
            effects.forward(target, delivery);
        }
    }
}
