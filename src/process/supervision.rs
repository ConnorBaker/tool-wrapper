//! Supervise a child using the observations and effects supplied by the OS.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use super::child::{self, Child, WaitError, WaitStatus};
#[cfg(verus_keep_ghost)]
use super::reap::{self, ChildCleanup};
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S> Delivery<S> {
    /// Linux sends terminal key signals and background-I/O stops to the job
    /// group. A tty hangup can send HUP and CONT to the session leader alone.
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(tty_group_signal), open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.tty_group_signal(),))]
    pub(super) fn kernel_tty_group_signal(&self) -> bool {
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

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(classified), open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == self.classified(raw, signal, from_kernel),
    ))]
    pub(super) fn classify<S>(
        &self,
        raw: i32,
        signal: S,
        from_kernel: bool,
    ) -> Notice<Delivery<S>> {
        if raw == self.child {
            Notice::ChildChanged
        } else {
            let kind = if self.stop.contains(&raw) {
                Some(SignalKind::Stop(raw))
            } else if raw == self.cont {
                Some(SignalKind::Continue)
            } else if self.interrupt_quit.contains(&raw) {
                Some(SignalKind::InterruptOrQuit)
            } else if self.ordinary.contains(&raw) {
                Some(SignalKind::Other)
            } else {
                None
            };
            match kind {
                Some(kind) => Notice::Signal(Delivery {
                    signal,
                    kind,
                    from_kernel,
                }),
                None => Notice::Retry,
            }
        }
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
        Polled,
        Forwarded,
        Failed(E),
        Reaped(WaitStatus),
        Terminate(E),
        FinalWait(E),
        Cleaned(E, ChildCleanup<E>),
    }

    impl<E> Phase<E> {
        pub(super) open spec fn supervising(self) -> bool {
            self is Initial || self is Polled || self is Forwarded
        }

        pub(super) open spec fn outcome(self, result: Result<WaitStatus,E>) -> bool {
            match result { Ok(status) => self == Self::Reaped(status), Err(error) => self == Self::Failed(error) }
        }
    }

    pub(super) struct Admission {
        // The owned handle's identity survives a consuming wait and PID reuse.
        pub handle: int,
        pub pid: i32,
        pub group: super::group::Group,
        pub pipes: (bool, bool),
    }

    pub(super) struct Observations<S, E> {
        pub admission: Admission,
        pub phase: Phase<E>,
        // Whether a nonterminal poll followed this receipt.
        pub pending: Option<(Delivery<S>, bool)>,
        pub job: JobControl,
        pub suspended: Option<i32>,
        pub unrestored_stop: Option<super::signals::UnrestoredStop<E>>,
    }

    impl<S,E> Observations<S,E> {
        pub(super) open spec fn permits_cleanup(self, primary: E) -> bool {
            (self.phase is Initial && self.admission.pipes != (false,false)) || self.phase == Phase::Failed(primary)
        }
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
            job: match result { Ok(state) => old.job.observed(state).0, Err(_) => old.job },
            suspended: None, ..old
        }
        &&& wait_timing(before, after, result)
    }

    pub(super) open spec fn wait_timing<E>(before: wake::Schedule, after: wake::Schedule, result: Result<Child,E>) -> bool {
        &&& wake::undrained(before, after)
        &&& match result {
            Ok(Child::Exited(status)) => after.now >= before.waitable_at && status == before.terminal,
            Err(_) => true,
            _ => before.now < before.waitable_at && before.now < after.now,
        }
    }

    pub(super) open spec fn ready<S,E>(state: Observations<S,E>) -> bool {
        state.phase is Initial
            && state.unrestored_stop is None && state.pending is None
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

        fn pid(&self) -> (id: i32) { ensures id == self.state().admission.pid, }

        fn has_output_pipes(&self) -> (r: bool) { ensures r == (self.state().admission.pipes != (false,false)), }

        fn wait_raw(&mut self) -> (observed: Result<Option<(i32,i32)>, Self::Error>) {
            requires old(self).state().phase.supervising(),
            ensures polled(old(self).state(), final(self).state(), old(self).schedule(), final(self).schedule(),
                child::interpreted(old(self).state().admission.pid, observed)),
        }

        fn suspend(&mut self, signal: i32) -> (result: Result<(), Self::Error>) {
            requires old(self).state().phase is Polled, old(self).state().suspended is None,
                old(self).state().job.matched().1 == Some(signal),
            ensures
                final(self).state().unrestored_stop matches Some(stop) ==> result is Err && stop.signal == signal,
                final(self).state() == (Observations { suspended: Some(signal),
                    unrestored_stop: final(self).state().unrestored_stop,
                    phase: match result { Err(e) => Phase::Failed(e), _ => Phase::Polled }, ..old(self).state() }),
                wake::undrained(old(self).schedule(), final(self).schedule()),
        }

        fn receive(&mut self) -> (result: Result<Notice<Delivery<Self::Signal>>, Self::Error>) {
            requires old(self).state().phase is Polled, old(self).state().suspended == old(self).state().job.matched().1,
                wake::offered(old(self).schedule()),
            ensures
                final(self).state() == (Observations {
                    job: {
                        let prior = old(self).state().job.matched().0;
                        match result { Ok(Notice::Signal(d)) => prior.requested_by(&d.kind), _ => prior }
                    },
                    pending: match result { Ok(Notice::Signal(d)) => Some((d,false)), _ => None },
                    phase: match result { Err(e) => Phase::Failed(e), _ => Phase::Polled }, ..old(self).state()
                }),
                match result {
                    Ok(Notice::ChildChanged) => wake::consumed(old(self).schedule(), final(self).schedule()),
                    Ok(_) => wake::undrained(old(self).schedule(), final(self).schedule()),
                    Err(_) => wake::advances(old(self).schedule(), final(self).schedule()),
                },
        }

        fn forward(&mut self, target: Target, delivery: Delivery<Self::Signal>) -> (_result: ()) {
            requires old(self).state().phase is Polled, target == address(old(self).state().admission.group is Shared),
                old(self).state().pending matches Some((seen, repolled)) && seen == delivery
                    && (target is Process ==> !delivery.tty_group_signal() && (delivery.kind is Continue ==> repolled)),
            ensures
                final(self).state() == (Observations { pending: None, phase: Phase::Forwarded, ..old(self).state() }),
                wake::undrained(old(self).schedule(), final(self).schedule()),
        }

        fn lost_child(error: &Self::Error) -> (lost: bool) { ensures lost == Self::lost(*error), }
        fn no_such_process(error: &Self::Error) -> (gone: bool) { ensures gone == Self::gone(*error), }
        fn poll(&mut self, error: &Self::Error) -> (r: Result<Option<WaitStatus>, Self::Error>) {
            requires old(self).state().permits_cleanup(*error), !Self::lost(*error),
            ensures final(self).state() == (Observations {
                phase: match reap::probed(r) {
                    Some(report) => Phase::Cleaned(*error, report), None => Phase::Terminate(*error),
                }, ..old(self).state()
            }),
        }
        fn terminate(&mut self) -> (r: Result<(), Self::Error>) {
            requires old(self).state().phase is Terminate,
            ensures final(self).state() == (Observations {
                phase: {
                    let primary = old(self).state().phase->Terminate_0;
                    match r {
                        Err(e) if !Self::gone(e) => Phase::Cleaned(primary, ChildCleanup::KillFailed(e)),
                        _ => Phase::FinalWait(primary),
                    }
                }, ..old(self).state()
            }),
        }
        fn reap(&mut self) -> (r: Result<WaitStatus,Self::Error>) {
            requires old(self).state().phase is FinalWait,
            ensures final(self).state() == (Observations {
                phase: Phase::Cleaned(old(self).state().phase->FinalWait_0, reap::waited(r)), ..old(self).state()
            }),
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct JobControl {
    pub stopped_by: Option<i32>,
    pub requested: Option<i32>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl JobControl {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(observed), open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.observed(child),))]
    pub(super) fn observe(self, child: Child) -> (Self, Option<WaitStatus>) {
        match child {
            Child::Stopped(signal) => (
                Self {
                    stopped_by: Some(signal),
                    ..self
                },
                None,
            ),
            Child::Continued => (
                Self {
                    stopped_by: None,
                    requested: None,
                },
                None,
            ),
            Child::Exited(status) => (self, Some(status)),
            Child::Unchanged => (self, None),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(matched), open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == self.matched(),
            r.1 == if self.stopped_by == self.requested { self.requested } else { None },
            r.0.stopped_by == self.stopped_by,
            r.0.requested == if self.stopped_by is Some { None } else { self.requested },
    ))]
    pub(super) fn matching_stop(self) -> (Self, Option<i32>) {
        match (self.stopped_by, self.requested) {
            (Some(stopped), Some(requested)) => (
                Self {
                    requested: None,
                    ..self
                },
                if stopped == requested {
                    Some(requested)
                } else {
                    None
                },
            ),
            _ => (self, None),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(requested_by), open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.requested_by(kind),))]
    pub(super) fn request(self, kind: &SignalKind) -> Self {
        let requested = match kind {
            SignalKind::Stop(signal) => Some(*signal),
            SignalKind::Continue => None,
            _ => self.requested,
        };
        Self { requested, ..self }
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
    requires ready(old(effects).state()), (old(effects).state().admission.group is Shared) == shared_group,
        old(effects).state().admission.pipes == (false,false),
    ensures final(effects).state().phase.outcome(result),
        final(effects).state().admission == old(effects).state().admission,
        wake::advances(old(effects).schedule(), final(effects).schedule()),
        result matches Ok(status) ==> child::decoded(status.0) == Some(Child::Exited(status))
            && status == old(effects).schedule().terminal
            && final(effects).schedule().now >= old(effects).schedule().waitable_at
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
            effects.state().admission == old(effects).state().admission,
            wake::advances(old(effects).schedule(), effects.schedule()),
            (effects.state().admission.group is Shared) == shared_group, target == address(shared_group),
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
        proof_decl! { let ghost before_poll = effects.schedule(); }
        let (observed, exited) = job.observe(poll_child(effects)?);
        job = observed;
        if let Some(status) = exited {
            return Ok(status);
        }
        proof_decl! { let ghost after_poll = effects.schedule(); }
        // A stop signal and the child's wait status can arrive in either order.
        let (matched, stop) = job.matching_stop();
        job = matched;
        if let Some(signal) = stop {
            effects.suspend(signal)?;
        }
        proof! { wake::poll_to_receive(before_poll, after_poll, effects.schedule()); }
        let Notice::Signal(delivery) = effects.receive()? else {
            continue;
        };
        job = job.request(&delivery.kind);
        if shared_group && matches!(delivery.kind, SignalKind::Continue) {
            let (observed, exited) = job.observe(poll_child(effects)?);
            job = observed;
            if let Some(status) = exited {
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
