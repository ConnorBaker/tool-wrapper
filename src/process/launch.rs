//! Supervised launch in the parent, and the hook that returns to exec in the child.

use super::child::{Outcome, WaitStatus};
use super::entry::LAUNCH_FAILED;
use super::group::{self, Terminal};
use super::reap::{self, ChildCleanup};
use super::signals::{self, SignalIo, SignalRestoration, UnrestoredStop};
use super::supervision::{self, DirectChild};
#[cfg(not(verus_keep_ghost))]
use crate::files::inheritance;
#[cfg(verus_keep_ghost)]
use crate::inheritance;
use crate::staged::Duplicate;
use inheritance::HookTarget;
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

    pub(super) open spec fn child_reply<M,A,E>(
        setup: &ChildSetup<M,A>, death: ChildPhase<E>, signals: signals::Phase<M,A,E>,
    ) -> Option<Result<ChildStep,E>> {
        match death {
            ChildPhase::Registered(Err(error)) => Some(Err(error)),
            ChildPhase::Rechecked(pid) if pid != Some(setup.saved().0) =>
                Some(Ok(ChildStep::Exit(LAUNCH_FAILED))),
            ChildPhase::Rechecked(_) => match signals::restoration(signals, setup.saved().1, setup.saved().2) {
                Some(report) => Some(match report.first() {
                    Ok(()) => Ok(ChildStep::Exec),
                    Err(error) => Err(error),
                }),
                None => None,
            },
            _ => None,
        }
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
    ensures child_reply(setup, final(death).phase(), final(signals).phase()) == Some(r),
        match final(death).phase() {
            ChildPhase::Rechecked(pid) if pid == Some(setup.saved().0) =>
                signals::mask_boundary(final(signals), setup.saved().1),
            _ => *final(signals) == *old(signals),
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
    /// Lease setup, standard descriptor reservation, spawn, or a child hook failed.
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

verus! {
    pub(super) struct State<M,A,E> {
        pub saved: Option<ChildSetup<M,A>>,
        pub stage: Stage<M,E>,
    }

    pub(super) enum Stage<M,E> {
        Initial,
        Configured(group::Group),
        Armed(group::Group),
        Failed(E),
        Spawned(supervision::Admission, M, Option<(reap::Completed<E>, Option<UnrestoredStop<E>>)>),
    }

    impl<E> Report<E> {
        pub open spec fn restored(self) -> Result<(),E> {
            match self.outcome {
                CommandResult::SupervisionFailed { unrestored_stop: Some(stop), .. } => Err(stop.error),
                _ => self.restoration.first(),
            }
        }

    }

    pub(super) open spec fn reported<P: Parent>(
        stage: Stage<P::Mask,P::Error>, watched: P::Mask, report: Report<P::Error>,
    ) -> bool {
        match stage {
            Stage::Initial => report.outcome is SetupFailed,
            Stage::Configured(_) => report.outcome is LaunchFailed && report.restoration is Attempted,
            Stage::Failed(error) => report.outcome == CommandResult::LaunchFailed(error) && report.restoration is Attempted,
            Stage::Spawned(admission, mask, Some((completed, stop))) => {
                &&& mask == watched && report.restoration is Attempted
                &&& admission.pid > 0
                &&& report.outcome == command_result(completed, stop)
                &&& match completed {
                    Ok(status) => admission.pipes() == (false,false) && stop is None
                        && super::child::decoded(status.0) == Some(super::child::Child::Exited(status)),
                    Err((error,_)) => admission.pipes() != (false,false) ==> error == P::pipe_diagnostic() && stop is None,
                }
            },
            _ => false,
        }
    }
    pub(super) open spec fn signal_reported<S: SignalIo>(
        stage: Stage<S::Mask,S::Error>, io: &S, r: Report<S::Error>,
    ) -> bool {
        if stage is Initial {
            r.outcome matches CommandResult::SetupFailed(e) && match r.restoration {
                SignalRestoration::Unchanged => io.phase() == signals::Phase::BlockFailed(e),
                SignalRestoration::Rollback { mask } => io.phase() matches signals::Phase::RollbackAttempted(saved, original, rollback)
                    && original == e && rollback == mask && signals::mask_boundary(io, saved),
                _ => false,
            }
        } else {
            exists|mask:S::Mask, action:S::Child| #[trigger] signals::restoration(io.phase(), mask, action) == Some(r.restoration)
                && signals::mask_boundary(io, mask)
        }
    }
}

proof_trait! {
    trait Parent: Terminal {
        spec {
            spec fn state(&self) -> State<Self::Mask,Self::Action,Self::Error>;
            spec fn pipe_diagnostic() -> Self::Error;
            spec fn watches(mask: Self::Mask) -> bool;
            spec fn holds(&self, admission: supervision::Admission) -> bool;
            spec fn invoked(&self) -> Option<(int,Option<i32>)>;
            spec fn registered(command: &Self::Command, setup: ChildSetup<Self::Mask,Self::Action>) -> bool;
        }
        type Mask: Copy;
        type Action: Copy;
        type Child: DirectChild<Error = Self::Error>;
        type Command: HookTarget;
        type Error: super::child::WaitError;

        fn protect(&mut self, setup: ChildSetup<Self::Mask,Self::Action>) -> (r: ()) {
            requires old(self).state().saved is None, old(self).state().stage is Initial,
            ensures final(self).state() == (State { saved: Some(setup), ..old(self).state() }),
        }
        fn configure(&mut self, command: &mut Self::Command, pgid: i32) -> (r: ()) {
            requires old(self).state().saved is Some, old(self).state().stage is Initial,
                pgid == group::chosen(old(self)).configured(),
            ensures final(command).invocation() == (old(command).invocation().0,Some(pgid)),
                final(command).captures() == old(command).captures(),
                final(self).state() == (State { stage: Stage::Configured(group::chosen(old(self))), ..old(self).state() }),
        }
        fn install(&mut self, command: &mut Self::Command, setup: ChildSetup<Self::Mask,Self::Action>) -> (r: ()) {
            requires old(self).state().stage matches Stage::Configured(group)
                    && old(command).invocation().1 == Some(group.configured()),
                old(self).state().saved == Some(setup),
            ensures final(command).invocation() == old(command).invocation(),
                final(command).captures() == old(command).captures(),
                Self::registered(final(command),setup),
                final(self).state() == (State { stage: Stage::Armed(old(self).state().stage->Configured_0), ..old(self).state() }),
        }
        fn spawn(&mut self, command: &mut Self::Command, watched: &Self::Mask,
            signals: &impl SignalIo<Mask = Self::Mask, Child = Self::Action, Error = Self::Error>,
        ) -> (r: Result<Self::Child,Self::Error>) {
            requires old(self).state().stage matches Stage::Armed(group)
                    && old(command).invocation().1 == Some(group.configured()),
                old(self).state().saved matches Some(setup) && Self::registered(old(command),setup)
                    && signals.phase() == signals::Phase::Ready(setup.saved().1,setup.saved().2),
                Self::watches(*watched), signals::can_wait(signals.child_observation()),
            ensures final(command).invocation() == old(command).invocation(),
                final(command).captures() == old(command).captures(),
                final(self).state() == (State { stage: match r {
                Ok(child) => Stage::Spawned(child.state().admission, *watched, None),
                Err(e) => Stage::Failed(e),
            }, ..old(self).state() }),
                r matches Ok(child) ==> child.state().admission.pid > 0
                    && child.state().admission.group == old(self).state().stage->Armed_0
                    && final(self).invoked() == Some(old(command).invocation())
                    && final(self).holds(child.state().admission)
                    && child.consistent() && supervision::ready(child.state()),
        }
        fn pipe_error() -> (r: Self::Error) {
            ensures r == Self::pipe_diagnostic(), !Self::Child::lost(r),
        }
        fn release_child(&mut self, child: Self::Child, signals: &impl SignalIo<Mask = Self::Mask, Child = Self::Action, Error = Self::Error>) -> (r: Option<UnrestoredStop<Self::Error>>) {
            requires old(self).state().stage matches Stage::Spawned(admission, _, None) && admission == child.state().admission,
                old(self).state().saved matches Some(setup) && signals.phase() == signals::Phase::Ready(setup.saved().1,setup.saved().2),
                old(self).holds(child.state().admission), child.consistent(),
                reap::completed::<Self::Child>(child.state().phase) is Some,
            ensures r == child.state().unrestored_stop, final(self).invoked() == old(self).invoked(),
                final(self).state() == (State {
                stage: Stage::Spawned(child.state().admission, old(self).state().stage->Spawned_1,
                    Some((reap::completed::<Self::Child>(child.state().phase)->Some_0, r))),
                ..old(self).state()
            }),
        }
        fn release(&mut self, signals: &impl SignalIo<Mask = Self::Mask, Child = Self::Action, Error = Self::Error>) -> (r: ()) {
            requires old(self).state().saved matches Some(setup) &&
                signals::restoration(signals.phase(), setup.saved().1, setup.saved().2) is Some,
            ensures final(self).invoked() == old(self).invoked(),
                final(self).state() == (State { saved: None, ..old(self).state() }),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).state() == (State { saved: None, stage: Stage::Initial }),
        old(signals).phase() == signals::Phase::Setup(*watched), P::watches(*watched),
        S::members(*watched).contains(17),
    ensures final(io).state().saved is None, reported::<P>(final(io).state().stage,*watched,r),
        final(command).invocation().0 == old(command).invocation().0,
        final(io).state().stage matches Stage::Spawned(admission,_,_) ==>
            final(io).invoked() == Some((old(command).invocation().0,Some(admission.group.configured()))),
        match final(io).state().stage {
            Stage::Initial => final(command).captures() == old(command).captures(),
            Stage::Configured(_) => {
                &&& final(command).captures() == old(command).captures()
                &&& lease matches Some(file) && r.outcome matches CommandResult::LaunchFailed(error)
                    && duplicate.duplicates(*file, Err(error))
            },
            _ => match lease {
                Some(file) => inheritance::lease_capture(duplicate, *file, old(command).captures(), final(command).captures()),
                None => final(command).captures() == old(command).captures(),
            },
        },
        signal_reported(final(io).state().stage,final(signals),r),
))]
pub(super) fn run<P, S, D>(
    io: &mut P,
    command: &mut P::Command,
    duplicate: &D,
    lease: Option<&D::File>,
    signals: &mut S,
    parent: i32,
    watched: &P::Mask,
) -> Report<P::Error>
where
    P: Parent,
    S: SignalIo<Mask = P::Mask, Child = P::Action, Error = P::Error>,
    D: Duplicate<File = <P::Command as HookTarget>::File, Error = P::Error>,
{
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
    let group = group::choose(io);
    io.configure(command, group.argument());
    let attached = match lease {
        Some(file) => inheritance::attach_lease(duplicate, command, file),
        None => Ok(()),
    };
    let started = match attached {
        Ok(()) => {
            io.install(command, setup);
            io.spawn(command, watched, signals)
        }
        Err(error) => Err(error),
    };
    let outcome = match started {
        Err(error) => CommandResult::LaunchFailed(error),
        Ok(mut child) => {
            let completed = supervision::account(&mut child, group.shared(), P::pipe_error);
            let stop = io.release_child(child, signals);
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

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(result), open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == self.result(), (r == Ok(Outcome::Exited(WaitStatus(0)))) ==
            (self.outcome == CommandResult::Exited(WaitStatus(0)) && self.restored() is Ok),
    ))]
    pub(super) fn project(self) -> Result<Outcome<E>, E> {
        match self.outcome {
            CommandResult::SetupFailed(error) | CommandResult::SupervisionFailed { error, .. } => {
                Err(error)
            }
            CommandResult::LaunchFailed(error) => Ok(Outcome::LaunchFailed(error)),
            CommandResult::Exited(WaitStatus(0)) => match self.restoration.into_result() {
                Ok(()) => Ok(Outcome::Exited(WaitStatus(0))),
                Err(error) => Err(error),
            },
            CommandResult::Exited(status) => Ok(Outcome::Exited(status)),
        }
    }
}
