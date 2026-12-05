//! Finish a supervised operation while its single-threaded caller still owns reaping.

use super::child::WaitStatus;
#[cfg(verus_keep_ghost)]
use super::supervision::Access;
use super::supervision::{self, Supervision};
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
    // A later observation certifies every transition that admitted it.
    pub(super) enum Cleanup<E> {
        Unchecked,
        Probed(Result<Option<WaitStatus>, E>),
        Signaled(Result<(), E>),
        Waited(Result<WaitStatus, E>),
    }

    impl<E> Cleanup<E> {
        pub(super) open spec fn accesses(self, pid: i32) -> Seq<Access<i32, WaitStatus>> {
            let poll = Access::Poll(pid);
            let kill = Access::Send(supervision::Target::Process(pid));
            match self {
                Self::Unchecked => seq![],
                Self::Probed(Ok(Some(s))) => seq![Access::Reap(pid, s)],
                Self::Probed(_) => seq![poll],
                Self::Signaled(_) => seq![poll, kill],
                Self::Waited(Ok(s)) => seq![poll, kill, Access::Reap(pid, s)],
                Self::Waited(Err(_)) => seq![poll, kill, Access::UncertainWait(pid)],
            }
        }
    }

    pub(super) open spec fn account<C: DirectChild>(cleanup: Cleanup<C::Error>, error: C::Error)
        -> Option<ChildCleanup<C::Error>> {
        if C::lost(error) { Some(ChildCleanup::OwnershipLost) } else {
            match cleanup {
                Cleanup::Probed(Ok(Some(s))) | Cleanup::Waited(Ok(s)) => Some(ChildCleanup::Reaped(s)),
                Cleanup::Probed(Err(e)) => Some(ChildCleanup::ProbeFailed(e)),
                Cleanup::Signaled(Err(e)) if !C::gone(e) => Some(ChildCleanup::KillFailed(e)),
                Cleanup::Waited(Err(e)) => Some(ChildCleanup::WaitFailed(e)),
                _ => None,
            }
        }
    }

}

proof_trait! {
    trait DirectChild {
        spec {
            spec fn identity(&self) -> i32;
            spec fn cleanup(&self) -> Cleanup<Self::Error>;
            spec fn lost(error: Self::Error) -> bool;
            spec fn gone(error: Self::Error) -> bool;
        }
        type Error;
        fn pid(&self) -> (id: i32) { ensures id == self.identity(), }
        fn lost_child(error: &Self::Error) -> (lost: bool) { ensures lost == Self::lost(*error), }
        fn no_such_process(error: &Self::Error) -> (gone: bool) { ensures gone == Self::gone(*error), }
        fn poll(&mut self) -> (r: Result<Option<WaitStatus>, Self::Error>) {
            requires old(self).cleanup() is Unchecked,
            ensures final(self).identity() == old(self).identity(), final(self).cleanup() == Cleanup::Probed(r),
        }
        fn terminate(&mut self) -> (r: Result<(), Self::Error>) {
            requires old(self).cleanup() == Cleanup::Probed(Ok(None)),
            ensures final(self).identity() == old(self).identity(), final(self).cleanup() == Cleanup::Signaled(r),
        }
        fn reap(&mut self) -> (r: Result<WaitStatus,Self::Error>) {
            requires old(self).cleanup() matches Cleanup::Signaled(r) && (r is Ok || Self::gone(r->Err_0)),
            ensures final(self).identity() == old(self).identity(), final(self).cleanup() == Cleanup::Waited(r),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(child).cleanup() is Unchecked,
    ensures Some(r) == account::<C>(final(child).cleanup(),*error),
        final(child).identity() == old(child).identity(),
        (final(child).cleanup() is Unchecked) == C::lost(*error),
))]
pub(super) fn finish<C: DirectChild>(child: &mut C, error: &C::Error) -> ChildCleanup<C::Error> {
    if C::lost_child(error) {
        return ChildCleanup::OwnershipLost;
    }
    match child.poll() {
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

/// After spawn, both rejected redirections and supervision errors follow the
/// same direct-child cleanup policy while the caller still owns reaping.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(child).cleanup() is Unchecked, supervision::ready_to_supervise(old(effects)),
    ensures final(child).identity() == old(child).identity(),
        match result.0 {
            Ok(_) => result.1 is None,
            Err(e) => result.1 is Some && result.1 == account::<C>(final(child).cleanup(),e),
        },
        result.0 matches Ok(s) ==> super::child::decoded(s.0) == Some(super::child::Child::Exited(s))
            && final(child).cleanup() is Unchecked,
        supervision::addressed(final(effects).state().accesses, old(child).identity(), shared_group, supervision::reaped(final(effects).state().accesses)),
        super::identity::owned_accesses(final(effects).state().accesses + final(child).cleanup().accesses(old(child).identity()),
            old(child).identity(), shared_group),
        match rejection {
            Some(error) => result.0 == Err(error) && *final(effects) == *old(effects),
            None => final(effects).state().accesses.len() > 0 && supervision::wait_outcome(final(effects), result.0),
        },
))]
pub(super) fn run<S: Supervision<Child = C>, C: DirectChild<Error = S::Error>>(
    effects: &mut S,
    child: &mut C,
    shared_group: bool,
    rejection: Option<S::Error>,
) -> Completed<S::Error> {
    let result = match rejection {
        Some(error) => Err(error),
        None => supervision::supervise(effects, child, shared_group),
    };
    let cleanup = match &result {
        Ok(_) => None,
        Err(error) => Some(finish(child, error)),
    };
    proof! { super::identity::compose(effects.state().accesses, child.cleanup(), child.identity(), shared_group, result); }
    (result, cleanup)
}
