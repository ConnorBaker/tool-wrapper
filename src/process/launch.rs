//! Supervised launch in the parent, and the hook that returns to exec in the child.

use super::child::{Outcome, WaitStatus};
use super::entry::LAUNCH_FAILED;
use super::group::Group;
use super::reap::{self, ChildCleanup};
use super::signals::{self, SignalIo, SignalRestoration, UnrestoredStop};
use super::supervision::{self, DirectChild};
#[cfg(verus_keep_ghost)]
use super::{identity, supervision::Phase};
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

/// The result of attempting a supervised command, including evidence from cleanup.
#[derive(Debug)]
pub enum CommandResult<E> {
    /// The original signal state could not be prepared for supervision.
    SetupFailed(E),
    /// Lease setup, spawn, or a child hook failed.
    LaunchFailed(E),
    /// A child was launched, but supervision failed before its terminal status was observed.
    SupervisionFailed {
        /// The original supervision error.
        error: E,
        /// What cleanup established about the direct child after the error.
        cleanup: ChildCleanup<E>,
        /// A job-control disposition that the wrapper could not restore.
        unrestored_stop: Option<UnrestoredStop<E>>,
    },
    /// The direct child terminated with this complete wait status.
    Exited(WaitStatus),
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(command_result), open))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == command_result(completed, unrestored_stop),))]
pub(super) fn after_supervision<E>(
    completed: reap::Completed<E>,
    unrestored_stop: Option<UnrestoredStop<E>>,
) -> CommandResult<E> {
    match completed {
        Ok(status) => CommandResult::Exited(status),
        Err((error, cleanup)) => CommandResult::SupervisionFailed {
            error,
            cleanup,
            unrestored_stop,
        },
    }
}

/// A command's primary result and the independent effects on its caller.
#[derive(Debug)]
pub struct Report<E> {
    /// The primary command result, including cleanup when supervision failed.
    pub outcome: CommandResult<E>,
    /// Each attempted restoration retains its own I/O result.
    pub restoration: SignalRestoration<E>,
}

pub(super) type SpawnResult<C, E> = Result<(C, Option<E>), E>;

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
        Spawned(Group,i32,M,Option<E>),
        Finished(Observation<M,E>),
    }

    pub(super) struct Observation<M,E> {
        pub group: Group,
        pub pid: i32,
        pub watched: M,
        pub rejection: Option<E>,
        pub phase: Phase<E>,
        pub stop: Option<UnrestoredStop<E>>,
    }

    impl<E> Report<E> {
        pub open spec fn restored(self) -> Result<(),E> {
            match self.outcome {
                CommandResult::SupervisionFailed { unrestored_stop: Some(stop), .. } => Err(stop.error),
                _ => self.restoration.first(),
            }
        }

        pub open spec fn result(self) -> Result<Outcome<E>,E> {
            match self.outcome {
                CommandResult::SetupFailed(error) | CommandResult::SupervisionFailed { error, .. } => Err(error),
                CommandResult::LaunchFailed(error) => Ok(Outcome::LaunchFailed(error)),
                CommandResult::Exited(status) if status.0 == 0 && self.restored() is Err => Err(self.restored()->Err_0),
                CommandResult::Exited(status) => Ok(Outcome::Exited(status)),
            }
        }
    }

    pub(super) open spec fn reported<P: Parent>(
        stage: Stage<P::Mask,P::Error>, watched: P::Mask, report: Report<P::Error>,
    ) -> bool {
        match stage {
            Stage::Initial => report.outcome is SetupFailed,
            Stage::Failed(error) => report.outcome == CommandResult::LaunchFailed(error) && report.restoration is Attempted,
            Stage::Finished(seen) => {
                &&& seen.watched == watched && report.restoration is Attempted
                &&& identity::protected(seen.pid, seen.group is Shared)
                &&& match reap::completed::<P::Child>(seen.phase) {
                    Some(completed) => {
                        &&& report.outcome == command_result(completed,seen.stop)
                        &&& match completed {
                            Ok(status) => seen.phase == Phase::Reaped(status) && seen.rejection is None && seen.stop is None
                                && super::child::decoded(status.0) == Some(super::child::Child::Exited(status)),
                            Err((error,_)) => seen.rejection is Some ==> seen.rejection == Some(error) && error == P::pipe_diagnostic(),
                        }
                    },
                    None => false,
                }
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
        fn spawn(&mut self, watched: &Self::Mask) -> (r: SpawnResult<Self::Child,Self::Error>) {
            requires old(self).state().stage is Armed,
            ensures final(self).state() == (State { stage: match r {
                Ok((child,rejection)) => Stage::Spawned(old(self).state().stage->Armed_0,child.state().pid,*watched,rejection), Err(e) => Stage::Failed(e),
            }, ..old(self).state() }),
                r matches Ok((child,rejection)) ==> supervision::ready(child.state(),rejection)
                    && child.state().shared == (old(self).state().stage->Armed_0 is Shared)
                    && (rejection is Some ==> rejection == Some(Self::pipe_diagnostic())),
        }
        fn release_child(&mut self, child: Self::Child) -> (r: Option<UnrestoredStop<Self::Error>>) {
            requires old(self).state().stage matches Stage::Spawned(group,pid,_,_)
                && pid == child.state().pid && child.state().shared == (group is Shared),
            ensures r == child.state().unrestored_stop, final(self).state() == (State {
                stage: Stage::Finished(Observation {
                    group: old(self).state().stage->Spawned_0, pid: child.state().pid,
                    watched: old(self).state().stage->Spawned_2, rejection: old(self).state().stage->Spawned_3,
                    phase: child.state().phase, stop: r,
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
    requires old(io).state() == (State { saved: None, stage: Stage::Initial }),
        old(signals).phase() == signals::Phase::Setup(*watched),
    ensures final(io).state().saved is None, reported::<P>(final(io).state().stage,*watched,r),
        if final(io).state().stage is Initial {
            r.outcome matches CommandResult::SetupFailed(e) && match r.restoration {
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
                outcome: CommandResult::SetupFailed(e),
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
    let group = io.group();
    io.configure(group.argument());
    let started = match io.attach_lease() {
        Ok(()) => {
            io.install(setup);
            io.spawn(watched)
        }
        Err(error) => Err(error),
    };
    let outcome = match started {
        Err(error) => CommandResult::LaunchFailed(error),
        Ok((mut child, rejection)) => {
            proof! { identity::protect(child.state().pid, group is Shared); }
            let result = match rejection {
                Some(error) => Err(error),
                None => supervision::supervise(&mut child, group.shared()),
            };
            let completed = match result {
                Ok(status) => Ok(status),
                Err(error) => {
                    let cleanup = reap::finish(&mut child, &error);
                    Err((error, cleanup))
                }
            };
            let stop = io.release_child(child);
            after_supervision(completed, stop)
        }
    };
    let restoration = setup.restore(signals);
    io.release(signals);
    proof! { assert(signals::restoration(signals.phase(), mask, action) == Some(restoration)); }
    Report {
        outcome,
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
        match &self.outcome {
            CommandResult::SupervisionFailed {
                unrestored_stop: Some(stop),
                ..
            } => Some(&stop.error),
            _ => self.restoration.error(),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.result(),))]
    pub(super) fn project(self) -> Result<Outcome<E>, E> {
        match self.outcome {
            CommandResult::SetupFailed(error) | CommandResult::SupervisionFailed { error, .. } => {
                Err(error)
            }
            CommandResult::LaunchFailed(error) => Ok(Outcome::LaunchFailed(error)),
            CommandResult::Exited(status) => {
                if status.0 == 0 {
                    self.restoration.into_result()?;
                }
                Ok(Outcome::Exited(status))
            }
        }
    }
}
