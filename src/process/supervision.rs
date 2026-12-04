//! Supervise a child using the observations and effects supplied by the OS.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use super::child::{self, Child, WaitError, WaitStatus};
use super::reap::DirectChild;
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

/// A supervised signal addresses the child or its process group.
#[derive(Clone, Copy)]
pub(super) enum Target<C> {
    Process(C),
    Group(C),
}

verus! {
    impl<C> Target<C> {
        pub(super) open spec fn child(self) -> C {
            match self { Self::Process(child) | Self::Group(child) => child }
        }
    }

    pub(super) enum Access<Pid, Status> {
        Poll(Pid),
        Reap(Pid, Status),
        Send(Target<Pid>),
        Cleanup(Pid, super::reap::Action),
    }

    pub(super) open spec fn address<P>(pid: P, shared: bool) -> Target<P> {
        if shared { Target::Process(pid) } else { Target::Group(pid) }
    }

    /// Every effect addresses this child. A terminal wait is the last access.
    pub(super) open spec fn addressed<P,S>(log: Seq<Access<P,S>>, pid: P, shared: bool,
        terminal: Option<S>) -> bool {
        &&& forall|i:int| 0 <= i < log.len() ==> match #[trigger] log[i] {
            Access::Poll(p) => p == pid,
            Access::Send(t) => t == address(pid, shared),
            Access::Reap(p, s) => p == pid && i == log.len()-1 && terminal == Some(s),
            Access::Cleanup(_, _) => false,
        }
        &&& terminal matches Some(s) ==> log.len() > 0 && log.last() == Access::Reap(pid, s)
    }
}

proof_trait! {
    trait Supervision {
        spec {
            spec fn state(&self) -> Observations<Self::Signal, Self::Error>;
            // Kernel event positions for this direct child and its blocked SIGCHLD.
            spec fn schedule(&self, pid: i32) -> wake::Schedule;
        }

        type Child: DirectChild;
        type Signal;
        type Error: WaitError;

        fn wait_raw(&mut self, child: &Self::Child) -> (observed: Result<Option<(i32,i32)>, Self::Error>) {
            requires old(self).state().failure is None, reaped(old(self).state().accesses) is None,
            ensures {
                let pid = child.identity();
                polled(old(self).state(), final(self).state(), old(self).schedule(pid), final(self).schedule(pid),
                    pid, child::interpreted(pid, observed))
            },
        }

        fn suspend(&mut self, signal: i32) -> (result: Result<(), Self::Error>) {
            requires old(self).state().failure is None, old(self).state().suspended is None,
                old(self).state().job.eligible_stop() == Some(signal),
                old(self).state().accesses.len() > 0, old(self).state().accesses.last() is Poll,
            ensures
                final(self).state().unrestored_stop matches Some(stop) ==> result is Err && stop.signal == signal,
                final(self).state() == (Observations { suspended: Some(signal),
                    unrestored_stop: final(self).state().unrestored_stop,
                    failure: match result { Err(e) => Some(e), _ => None }, ..old(self).state() }),
                {
                    let pid = old(self).state().accesses.last()->Poll_0;
                    wake::undrained(old(self).schedule(pid), final(self).schedule(pid))
                },
        }

        fn receive(&mut self) -> (result: Result<Notice<Delivery<Self::Signal>>, Self::Error>) {
            requires old(self).state().failure is None, old(self).state().suspended == old(self).state().job.eligible_stop(),
                old(self).state().accesses.len() > 0, old(self).state().accesses.last() is Poll,
                wake::wake_by_notification(old(self).schedule(old(self).state().accesses.last()->Poll_0)),
            ensures
                final(self).state() == (Observations {
                    job: {
                        let prior = old(self).state().job.after_matching();
                        match result { Ok(Notice::Signal(d)) => prior.requested_by(d.kind), _ => prior }
                    },
                    pending: match result { Ok(Notice::Signal(d)) => Some((d, old(self).state().accesses.len())), _ => None },
                    failure: match result { Err(e) => Some(e), _ => None }, ..old(self).state()
                }),
                {
                    let pid = old(self).state().accesses.last()->Poll_0;
                    let before = old(self).schedule(pid);
                    let after = final(self).schedule(pid);
                    if result matches Ok(Notice::ChildChanged) { wake::consumed(before, after) }
                    else { wake::undrained(before, after) }
                },
        }

        fn forward(&mut self, target: Target<&Self::Child>, delivery: Delivery<Self::Signal>) -> (_result: ()) {
            requires old(self).state().failure is None,
                old(self).state().pending matches Some((seen, at)) && seen == delivery && (target is Process ==>
                    !delivery.tty_group_signal() && (delivery.kind is Continue ==> repolled(old(self).state().accesses, at))),
                reaped(old(self).state().accesses) is None,
            ensures
                final(self).state() == (Observations { pending: None, accesses: old(self).state().accesses.push(
                    Access::Send(address(target.child().identity(), target is Process))), ..old(self).state() }),
                { let pid = target.child().identity();
                  wake::undrained(old(self).schedule(pid), final(self).schedule(pid)) },
        }
    }
}

verus! {
    pub(super) open spec fn reaped<P,S>(log: Seq<Access<P,S>>) -> Option<S> {
        if log.len() > 0 && log.last() is Reap { Some(log.last()->Reap_1) } else { None }
    }

    /// The first access following receipt must be a nonterminal wait.
    pub(super) open spec fn repolled<P,S>(log: Seq<Access<P,S>>, at: nat) -> bool {
        at < log.len() && log[at as int] is Poll
    }

    pub(super) struct Observations<S, E> {
        pub accesses: Seq<Access<i32, WaitStatus>>,
        // The access position at receipt gives a concrete witness for a required repoll.
        pub pending: Option<(Delivery<S>, nat)>,
        // Reconstruct the expected stop from the returned wait status and signal notice.
        pub job: JobControl,
        pub suspended: Option<i32>,
        pub unrestored_stop: Option<super::signals::UnrestoredStop<E>>,
        pub failure: Option<E>,
    }

    pub(super) open spec fn polled<S,E>(old: Observations<S,E>, new: Observations<S,E>, before: wake::Schedule,
        after: wake::Schedule, pid: i32, result: Result<Child<WaitStatus>,E>) -> bool {
        &&& new == Observations {
            accesses: old.accesses.push(match result { Ok(Child::Exited(s)) => Access::Reap(pid,s), _ => Access::Poll(pid) }),
            failure: match result { Err(error) => Some(error), Ok(_) => None },
            job: match result { Ok(state) => old.job.observed(state), Err(_) => old.job },
            suspended: None, ..old
        }
        &&& wake::undrained(before, after)
        // A successful nonterminal poll precedes waitability and advances time.
        &&& match result {
            Ok(Child::Exited(_)) | Err(_) => true,
            _ => before.now < before.waitable_at && before.now < after.now,
        }
    }

    pub(super) open spec fn ready_to_supervise<S: Supervision>(waiter: &S) -> bool {
        &&& waiter.state().unrestored_stop is None && waiter.state().accesses.len() == 0 && waiter.state().failure is None && waiter.state().pending is None
        &&& waiter.state().job.stopped_by is None && waiter.state().job.requested is None
    }

    pub(super) open spec fn wait_outcome<S: Supervision>(waiter: &S, result: Result<WaitStatus,S::Error>) -> bool {
        match result {
            Ok(status) => reaped(waiter.state().accesses) == Some(status) && waiter.state().failure is None && waiter.state().unrestored_stop is None,
            Err(error) => reaped(waiter.state().accesses) is None && waiter.state().failure == Some(error),
        }
    }
}

pub(super) struct JobControl {
    pub stopped_by: Option<i32>,
    pub requested: Option<i32>,
}

verus! {
    impl JobControl {
        pub(super) open spec fn observed<S>(self, child: Child<S>) -> Self {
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
    fn observe<Status>(&mut self, child: Child<Status>) -> Option<Status> {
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
    requires old(io).state().failure is None, reaped(old(io).state().accesses) is None,
    ensures {
        let pid = child.identity();
        &&& polled(old(io).state(), final(io).state(), old(io).schedule(pid), final(io).schedule(pid), pid, r)
        &&& forall|shared: bool| #[trigger] addressed(old(io).state().accesses, pid, shared, None) ==>
            addressed(final(io).state().accesses, pid, shared, reaped(final(io).state().accesses))
    },
    r matches Ok(Child::Exited(status)) ==> child::decoded(status.0) == Some(Child::Exited(status)),
))]
fn poll_child<S: Supervision>(io: &mut S, child: &S::Child) -> Result<Child<WaitStatus>, S::Error> {
    let pid = child.pid();
    let observed = io.wait_raw(child);
    child::poll(pid, observed)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires ready_to_supervise(old(effects)),
    ensures final(effects).state().accesses.len() > 0, addressed(final(effects).state().accesses, child.identity(), shared_group, reaped(final(effects).state().accesses)),
        wait_outcome(final(effects), result),
        result matches Ok(status) ==> child::decoded(status.0) == Some(Child::Exited(status)),
))]
pub(super) fn supervise<S: Supervision>(
    effects: &mut S,
    child: &S::Child,
    shared_group: bool,
) -> Result<WaitStatus, S::Error> {
    proof_decl! { let ghost pid = child.identity(); }
    let target = if shared_group {
        Target::Process(child)
    } else {
        Target::Group(child)
    };
    let mut job = JobControl {
        stopped_by: None,
        requested: None,
    };
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pid == child.identity(), target == address(child, shared_group),
            addressed(effects.state().accesses, pid, shared_group, None),
            effects.state().failure is None, effects.state().unrestored_stop is None, job == effects.state().job,
            // Only these deliveries may remain unforwarded at the next poll.
            match effects.state().pending {
                None => true,
                Some((delivery, at)) => shared_group && (delivery.tty_group_signal()
                    || (!delivery.from_kernel && delivery.kind is Continue && job.stopped_by is None && repolled(effects.state().accesses, at))),
            },
        decreases effects.schedule(pid).to_exit(),
    ))]
    loop {
        if let Some(status) = job.observe(poll_child(effects, child)?) {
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
            if let Some(status) = job.observe(poll_child(effects, child)?) {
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
