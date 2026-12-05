//! Finish a supervised operation while its single-threaded caller still owns reaping.

use super::child::WaitStatus;
use super::supervision::{self, DirectChild};
#[cfg(verus_keep_ghost)]
use super::supervision::{Observations, Phase};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// What the wrapper established about its direct child after supervision failed.
#[derive(Debug)]
pub enum ChildCleanup<E> {
    /// A consuming wait returned the complete terminal status.
    Reaped(WaitStatus),
    /// The primary error was ECHILD. No further probe or signal was issued.
    OwnershipLost,
    /// The ownership probe failed, so the wrapper did not signal the child.
    ProbeFailed(E),
    /// The child was outstanding and the termination request failed.
    KillFailed(E),
    /// The final wait after a successful termination request or ESRCH failed.
    WaitFailed(E),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<E> super::launch::Report<E> {
    /// Whether this invocation has no outstanding direct child to account for.
    /// A terminal status obtained during error cleanup counts. This says
    /// nothing about descendants or other effects of the command.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (self.cleanup is None || self.cleanup matches Some(ChildCleanup::Reaped(_))),))]
    pub fn child_accounted_for(&self) -> bool {
        matches!(self.cleanup, None | Some(ChildCleanup::Reaped(_)))
    }
}

verus! {
    pub(super) enum Cleanup<E> {
        Probed(Result<Option<WaitStatus>, E>),
        Signaled(Result<(), E>),
        Waited(Result<WaitStatus, E>),
    }

    pub(super) open spec fn account<C: DirectChild>(phase: Phase<C::Error>, rejected: bool, error: C::Error)
        -> Option<ChildCleanup<C::Error>> {
        if C::lost(error) && phase == before_cleanup(rejected,error) {
            Some(ChildCleanup::OwnershipLost)
        } else {
            match phase {
                Phase::Cleaning(primary, step) if primary == error && !C::lost(error) => match step {
                    Cleanup::Probed(Ok(Some(s))) | Cleanup::Waited(Ok(s)) => Some(ChildCleanup::Reaped(s)),
                    Cleanup::Probed(Err(e)) => Some(ChildCleanup::ProbeFailed(e)),
                    Cleanup::Signaled(Err(e)) if !C::gone(e) => Some(ChildCleanup::KillFailed(e)),
                    Cleanup::Waited(Err(e)) => Some(ChildCleanup::WaitFailed(e)),
                    _ => None,
                },
                _ => None,
            }
        }
    }

    pub(super) open spec fn before_cleanup<E>(rejected: bool, error: E) -> Phase<E> {
        if rejected { Phase::Blocked } else { Phase::Failed(error) }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(child).state().phase == before_cleanup(old(child).state().phase is Blocked,*error),
    ensures Some(r) == account::<C>(final(child).state().phase,old(child).state().phase is Blocked,*error),
        final(child).state() == (Observations { phase: final(child).state().phase, ..old(child).state() }),
))]
pub(super) fn finish<C: DirectChild>(child: &mut C, error: &C::Error) -> ChildCleanup<C::Error> {
    if C::lost_child(error) {
        return ChildCleanup::OwnershipLost;
    }
    match child.poll(error) {
        Ok(Some(status)) => ChildCleanup::Reaped(status),
        Err(error) => ChildCleanup::ProbeFailed(error),
        Ok(None) => {
            match child.terminate() {
                Err(error) if !C::no_such_process(&error) => {
                    return ChildCleanup::KillFailed(error);
                }
                _ => (),
            }
            match child.reap() {
                Ok(status) => ChildCleanup::Reaped(status),
                Err(error) => ChildCleanup::WaitFailed(error),
            }
        }
    }
}

type Completed<E> = (Result<WaitStatus, E>, Option<ChildCleanup<E>>);

/// Pipe rejection and supervision failure may only clean up the same child.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires supervision::ready(old(child).state(),rejection is Some), old(child).state().shared == shared_group,
    ensures final(child).state().pid == old(child).state().pid, final(child).state().shared == shared_group,
        match result.0 {
            Ok(status) => rejection is None && result.1 is None && final(child).state().phase == Phase::Reaped(status)
                && final(child).state().unrestored_stop is None
                && super::child::decoded(status.0) == Some(super::child::Child::Exited(status)),
            Err(error) => (rejection is Some ==> rejection == Some(error))
                && result.1 is Some && result.1 == account::<C>(final(child).state().phase,rejection is Some,error),
        },
))]
pub(super) fn run<C: DirectChild>(
    child: &mut C,
    shared_group: bool,
    rejection: Option<C::Error>,
) -> Completed<C::Error> {
    let result = match rejection {
        Some(error) => Err(error),
        None => supervision::supervise(child, shared_group),
    };
    let cleanup = match &result {
        Ok(_) => None,
        Err(error) => Some(finish(child, error)),
    };
    (result, cleanup)
}
