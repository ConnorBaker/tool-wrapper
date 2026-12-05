//! Supervised launch in the parent, and the hook that returns to exec in the child.

use super::child::{Outcome, WaitStatus};
use super::entry::LAUNCH_FAILED;
use super::group::Group;
use super::reap::{self, ChildCleanup, DirectChild};
use super::signals::{self, SignalIo, SignalRestoration, UnrestoredStop};
use super::supervision::Supervision;
#[cfg(verus_keep_ghost)]
use super::{identity, supervision};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// The installed closure takes ownership of the saved state. Only this module
// constructs or interprets the child's copy.
#[derive(Clone, Copy)]
pub(super) struct ChildSetup<M, A> {
    parent: i32,
    mask: M,
    action: A,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M, A> ChildSetup<M, A> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(signals).phase() == signals::Phase::Ready(self.saved().1,self.saved().2),
        ensures signals::restoration(final(signals).phase(),self.saved().1,self.saved().2) == Some(r),
            r is Attempted, signals::mask_boundary(final(signals),self.saved().1),
    ))]
    pub(super) fn restore<S: SignalIo<Mask = M, Child = A>>(
        &self,
        signals: &mut S,
    ) -> SignalRestoration<S::Error> {
        signals::restore(signals, &self.mask, &self.action)
    }
}

verus! {
    impl<M,A> ChildSetup<M,A> {
        pub(super) closed spec fn saved(&self) -> (i32,M,A) {
            (self.parent,self.mask,self.action)
        }
    }
}

pub(super) enum ChildStep {
    Exec,
    Exit(i32),
}

verus! {
    pub(super) enum ChildPhase<E> {
        BeforeRegistration,
        Registered(Result<(), E>),
        Rechecked(Option<i32>),
    }
}

proof_trait! {
    trait ParentDeath {
        spec {
            spec fn phase(&self) -> ChildPhase<Self::Error>;
        }
        type Error;
        fn arm_kill(&mut self) -> (r: Result<(),Self::Error>) {
            requires old(self).phase() is BeforeRegistration,
            ensures final(self).phase() == ChildPhase::Registered(r),
        }
        fn parent(&mut self) -> (pid: Option<i32>) {
            requires old(self).phase() == ChildPhase::Registered(Ok(())),
            ensures final(self).phase() == ChildPhase::Rechecked(pid),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(death).phase() is BeforeRegistration,
        old(signals).phase() == signals::Phase::Ready(setup.saved().1, setup.saved().2),
    ensures match final(death).phase() {
        ChildPhase::Registered(Err(e)) => r == Err(e) && *final(signals) == *old(signals),
        ChildPhase::Rechecked(pid) if pid != Some(setup.saved().0) =>
            r == Ok(ChildStep::Exit(LAUNCH_FAILED)) && *final(signals) == *old(signals),
        ChildPhase::Rechecked(_) => signals::mask_boundary(final(signals), setup.saved().1) && match signals::restoration(final(signals).phase(), setup.saved().1, setup.saved().2) {
            Some(report) => match report.first() { Ok(()) => r == Ok(ChildStep::Exec), Err(e) => r == Err(e) },
            None => false,
        },
        _ => false,
    }
))]
pub(super) fn before_exec<D: ParentDeath, S: SignalIo<Error = D::Error>>(
    death: &mut D,
    signals: &mut S,
    setup: &ChildSetup<S::Mask, S::Child>,
) -> Result<ChildStep, D::Error> {
    death.arm_kill()?;
    if death.parent() != Some(setup.parent) {
        return Ok(ChildStep::Exit(LAUNCH_FAILED));
    }
    setup.restore(signals).into_result()?;
    Ok(ChildStep::Exec)
}

/// A command's primary outcome and the independent effects on its caller.
#[derive(Debug)]
pub struct Report<E> {
    /// Signal setup or supervision error, launch failure, or the direct child's status.
    pub outcome: Result<Outcome<E>, E>,
    /// A saved job-control signal disposition which the supervisor could not reinstall.
    pub unrestored_stop: Option<UnrestoredStop<E>>,
    /// Evidence from direct-child cleanup after fatal supervision, including
    /// any recovered terminal status. Other command outcomes require no cleanup.
    pub cleanup: Option<ChildCleanup<E>>,
    /// Each attempted restoration retains its own I/O result.
    pub restoration: SignalRestoration<E>,
}

verus! {
    pub(super) struct State<M,A,E> {
        pub saved: Option<ChildSetup<M,A>>,
        pub stage: Stage<M,E>,
    }

    pub(super) enum Stage<M,E> {
        Initial,
        Selected(Group),
        Configured(Group),
        Leased(Group),
        Armed(Group),
        Failed(E),
        Spawned(Group,i32),
        Watching(Group,i32,M,bool),
        Finished(Observation<M,E>),
    }

    pub(super) struct Observation<M,E> {
        pub group: Group,
        pub pid: i32,
        pub watched: M,
        pub rejected: bool,
        pub waits: Seq<supervision::Access<i32,WaitStatus>>,
        pub cleanup: reap::Cleanup<E>,
        pub failure: Option<E>,
        pub stop: Option<UnrestoredStop<E>>,
    }

    impl<E> Report<E> {
        pub open spec fn restored(self) -> Result<(),E> {
            match self.unrestored_stop { Some(stop) => Err(stop.error), None => self.restoration.first() }
        }

        // Exact child success also requires the caller's original signal state.
        pub open spec fn result(self) -> Result<Outcome<E>,E> {
            if self.outcome == Ok(Outcome::Exited(WaitStatus(0))) && self.restored() is Err {
                Err(self.restored()->Err_0)
            } else { self.outcome }
        }
    }

    pub(super) open spec fn reported<P: Parent>(
        stage: Stage<P::Mask,P::Error>, watched: P::Mask, report: Report<P::Error>,
    ) -> bool {
        match stage {
            Stage::Initial => report.outcome is Err && report.cleanup is None && report.unrestored_stop is None,
            Stage::Failed(error) => report.outcome == Ok(Outcome::LaunchFailed(error))
                && report.cleanup is None && report.unrestored_stop is None && report.restoration is Attempted,
            Stage::Finished(seen) => {
                &&& seen.watched == watched && report.restoration is Attempted
                &&& if seen.rejected { seen.waits.len() == 0 && seen.failure == Some(P::pipe_diagnostic()) }
                    else { seen.waits.len() > 0 }
                &&& identity::owned_accesses(seen.waits + seen.cleanup.accesses(seen.pid), seen.pid, seen.group is Shared)
                &&& match (supervision::reaped(seen.waits), seen.failure) {
                    (Some(s), None) => seen.cleanup is Unchecked && seen.stop is None
                        && super::child::decoded(s.0) == Some(super::child::Child::Exited(s))
                        && report.outcome == Ok(Outcome::Exited(s)) && report.cleanup is None,
                    (None, Some(e)) => report.outcome == Err(e) && report.cleanup is Some
                        && report.cleanup == reap::account::<P::Child>(seen.cleanup,e),
                    _ => false,
                }
                &&& report.unrestored_stop == seen.stop
            },
            _ => false,
        }
    }
}

proof_trait! {
    trait Parent {
        spec {
            spec fn state(&self) -> State<Self::Mask,Self::Action,Self::Error>;
            spec fn pipe_diagnostic() -> Self::Error;
        }
        type Mask: Copy;
        type Action: Copy;
        type Child: DirectChild<Error = Self::Error>;
        type Waiter: Supervision<Error = Self::Error, Child = Self::Child>;
        type Error: super::child::WaitError;

        fn protect(&mut self, setup: ChildSetup<Self::Mask,Self::Action>) -> (r: ()) {
            requires old(self).state().saved is None, old(self).state().stage is Initial,
            ensures final(self).state() == (State { saved: Some(setup), ..old(self).state() }),
        }
        fn group(&mut self) -> (group: Group) {
            requires old(self).state().saved is Some, old(self).state().stage is Initial,
            ensures final(self).state() == (State { stage: Stage::Selected(group), ..old(self).state() }),
        }
        fn configure(&mut self, pgid: i32) -> (r: ()) {
            requires old(self).state().stage matches Stage::Selected(group) && pgid == group.configured(),
            ensures final(self).state() == (State { stage: Stage::Configured(old(self).state().stage->Selected_0), ..old(self).state() }),
        }
        fn attach_lease(&mut self) -> (r: Result<(),Self::Error>) {
            requires old(self).state().stage is Configured,
            ensures final(self).state() == (State { stage: match r {
                Ok(()) => Stage::Leased(old(self).state().stage->Configured_0), Err(e) => Stage::Failed(e),
            }, ..old(self).state() }),
        }
        fn install(&mut self, setup: ChildSetup<Self::Mask,Self::Action>) -> (r: ()) {
            requires old(self).state().stage is Leased, old(self).state().saved == Some(setup),
            ensures final(self).state() == (State { stage: Stage::Armed(old(self).state().stage->Leased_0), ..old(self).state() }),
        }
        fn spawn(&mut self) -> (r: Result<Self::Child,Self::Error>) {
            requires old(self).state().stage is Armed,
            ensures final(self).state() == (State { stage: match r {
                Ok(child) => Stage::Spawned(old(self).state().stage->Armed_0,child.identity()), Err(e) => Stage::Failed(e),
            }, ..old(self).state() }), r matches Ok(child) ==> child.cleanup() is Unchecked,
        }
        fn prepare_wait(&mut self, child: &mut Self::Child, watched: &Self::Mask)
            -> (r: (Self::Waiter, bool)) {
            requires old(self).state().stage matches Stage::Spawned(_,pid) && pid == old(child).identity(),
            ensures final(child).identity() == old(child).identity(), final(child).cleanup() == old(child).cleanup(),
                final(self).state() == (State { stage: Stage::Watching(
                    old(self).state().stage->Spawned_0,old(child).identity(),*watched,r.1), ..old(self).state() }),
                supervision::ready_to_supervise(&r.0),
        }
        fn pipe_error() -> (r: Self::Error) { ensures r == Self::pipe_diagnostic(), }
        fn release_child(&mut self, child: Self::Child, waiter: Self::Waiter) -> (r: Option<UnrestoredStop<Self::Error>>) {
            requires old(self).state().stage matches Stage::Watching(_,pid,_,_) && pid == child.identity(),
            ensures r == waiter.state().unrestored_stop, final(self).state() == (State {
                stage: Stage::Finished(Observation {
                    group: old(self).state().stage->Watching_0,
                    pid: child.identity(), watched: old(self).state().stage->Watching_2,
                    rejected: old(self).state().stage->Watching_3,
                    waits: waiter.state().accesses, cleanup: child.cleanup(), stop: r,
                    failure: if old(self).state().stage->Watching_3 { Some(Self::pipe_diagnostic()) } else { waiter.state().failure },
                }), ..old(self).state()
            }),
        }
        fn release(&mut self, signals: &impl SignalIo<Mask = Self::Mask, Child = Self::Action, Error = Self::Error>) -> (r: ()) {
            requires old(self).state().saved matches Some(setup) &&
                signals::restoration(signals.phase(), setup.saved().1, setup.saved().2) is Some,
            ensures final(self).state() == (State { saved: None, ..old(self).state() }),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).state().stage is Initial, old(io).state().saved == Some(setup),
    ensures final(io).state().saved == old(io).state().saved, match r {
        Err(error) => final(io).state().stage == Stage::Failed(error),
        Ok((group,child)) => final(io).state().stage == Stage::Spawned(group,child.identity()) && child.cleanup() is Unchecked,
    },
))]
fn spawn<P: Parent>(
    io: &mut P,
    setup: ChildSetup<P::Mask, P::Action>,
) -> Result<(Group, P::Child), P::Error> {
    let group = io.group();
    io.configure(group.argument());
    io.attach_lease()?;
    io.install(setup);
    Ok((group, io.spawn()?))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).state() == (State { saved: None, stage: Stage::Initial }),
        old(signals).phase() == signals::Phase::Setup(*watched),
    ensures final(io).state().saved is None, reported::<P>(final(io).state().stage,*watched,r),
        if final(io).state().stage is Initial {
            r.outcome matches Err(e) && match r.restoration {
                SignalRestoration::Unchanged => final(signals).phase() == signals::Phase::BlockFailed(e),
                SignalRestoration::Rollback { mask } => final(signals).phase() matches signals::Phase::RollbackAttempted(saved, original, rollback)
                    && original == e && rollback == mask && signals::mask_boundary(final(signals), saved),
                _ => false,
            }
        } else {
            exists|mask:P::Mask, action:P::Action| #[trigger] signals::restoration(final(signals).phase(), mask, action) == Some(r.restoration)
                && signals::mask_boundary(final(signals), mask)
        },
))]
pub(super) fn run<P: Parent, S: SignalIo<Mask = P::Mask, Child = P::Action, Error = P::Error>>(
    io: &mut P,
    signals: &mut S,
    parent: i32,
    watched: &P::Mask,
) -> Report<P::Error> {
    let (mask, action) = match signals::block(signals, watched) {
        Ok(saved) => saved,
        Err((e, restoration)) => {
            return Report {
                outcome: Err(e),
                cleanup: None,
                unrestored_stop: None,
                restoration,
            };
        }
    };
    let setup = ChildSetup {
        parent,
        mask,
        action,
    };
    io.protect(setup);
    let (outcome, cleanup, unrestored_stop) = match spawn(io, setup) {
        Err(error) => (Ok(Outcome::LaunchFailed(error)), None, None),
        Ok((group, mut child)) => {
            let (mut waiter, rejected) = io.prepare_wait(&mut child, watched);
            let rejection = if rejected {
                Some(P::pipe_error())
            } else {
                None
            };
            let (result, cleanup) = reap::run(&mut waiter, &mut child, group.shared(), rejection);
            let stop = io.release_child(child, waiter);
            (
                match result {
                    Ok(status) => Ok(Outcome::Exited(status)),
                    Err(error) => Err(error),
                },
                cleanup,
                stop,
            )
        }
    };
    let restoration = setup.restore(signals);
    io.release(signals);
    proof! { assert(signals::restoration(signals.phase(), mask, action) == Some(restoration)); }
    Report {
        outcome,
        cleanup,
        unrestored_stop,
        restoration,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<E> Report<E> {
    /// First failure to restore the original mask or a saved disposition,
    /// including a job-control disposition changed during supervision.
    /// A caller that will continue with its original signal state checks this
    /// independently of the primary command outcome.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures match self.restored() {
        Err(e) => r matches Some(observed) && *observed == e,
        Ok(()) => r is None,
    },))]
    pub fn restoration_error(&self) -> Option<&E> {
        if let Some(stop) = &self.unrestored_stop {
            return Some(&stop.error);
        }
        self.restoration.error()
    }

    /// Project the command outcome for a returning CLI, requiring signal
    /// restoration after exact child success.
    ///
    /// # Errors
    /// Returns the primary error, or the first restoration error after success.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.result(),))]
    pub fn into_outcome(self) -> Result<Outcome<E>, E> {
        if matches!(&self.outcome, Ok(Outcome::Exited(WaitStatus(0)))) {
            if let Some(stop) = self.unrestored_stop {
                return Err(stop.error);
            }
            self.restoration.into_result()?;
        }
        self.outcome
    }
}
