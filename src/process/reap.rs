//! Finish a supervised operation while its single-threaded caller still owns reaping.

use super::child::WaitStatus;
#[cfg(verus_keep_ghost)]
use super::supervision::Access;
use super::supervision::{self, Supervision};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// What the wrapper established about its direct child after supervision failed.
#[derive(Debug)]
pub enum ChildCleanup<S, E> {
    /// A consuming wait returned the complete terminal status.
    Reaped(S),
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
impl<S, E> super::launch::Report<S, E> {
    /// Whether this invocation has no outstanding direct child to account for.
    /// A terminal status obtained during error cleanup counts. This says
    /// nothing about descendants or other effects of the command.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (self.cleanup is None || self.cleanup matches Some(ChildCleanup::Reaped(_))),))]
    pub fn child_accounted_for(&self) -> bool {
        matches!(self.cleanup, None | Some(ChildCleanup::Reaped(_)))
    }
}

pub(super) type Completed<T, E> = (Result<T, E>, Option<ChildCleanup<WaitStatus, E>>);

verus! {
    pub(super) enum Action { ProbeFailed, AlreadyReaped, Outstanding, Killed, Gone, KillFailed, Wait(bool) }

    pub(super) open spec fn probe<S, E>(result: Result<Option<S>, E>) -> Action {
        match result {
            Err(_) => Action::ProbeFailed,
            Ok(Some(_)) => Action::AlreadyReaped,
            Ok(None) => Action::Outstanding,
        }
    }
}

proof_trait! {
    trait DirectChild {
        spec {
            spec fn identity(&self) -> i32;
            spec fn actions(&self) -> Seq<Access<i32, WaitStatus>>;
            spec fn observed(&self) -> Option<ChildCleanup<WaitStatus,Self::Error>>;
            spec fn lost(error: Self::Error) -> bool;
            spec fn gone(error: Self::Error) -> bool;
        }
        type Error;
        fn pid(&self) -> (id: i32) { ensures id == self.identity(), }
        fn lost_child(error: &Self::Error) -> (lost: bool) { ensures lost == Self::lost(*error), }
        fn no_such_process(error: &Self::Error) -> (gone: bool) { ensures gone == Self::gone(*error), }
        fn poll(&mut self) -> (r: Result<Option<WaitStatus>, Self::Error>) {
            ensures final(self).identity() == old(self).identity(),
                final(self).observed() == match r {
                    Err(e) => Some(ChildCleanup::ProbeFailed(e)), Ok(Some(s)) => Some(ChildCleanup::Reaped(s)), Ok(None) => None,
                }, final(self).actions() == old(self).actions().push(Access::Cleanup(old(self).identity(), probe(r))),
        }
        fn terminate(&mut self) -> (r: Result<(), Self::Error>) {
            requires old(self).actions().len() > 0, old(self).actions().last() == Access::Cleanup(old(self).identity(), Action::Outstanding),
            ensures final(self).identity() == old(self).identity(),
                final(self).observed() == match r {
                    Err(e) if !Self::gone(e) => Some(ChildCleanup::KillFailed(e)), _ => None,
                }, final(self).actions() == old(self).actions().push(Access::Cleanup(old(self).identity(), match r {
                Ok(()) => Action::Killed,
                Err(e) => if Self::gone(e) { Action::Gone } else { Action::KillFailed },
            })),
        }
        fn reap(&mut self) -> (r: Result<WaitStatus,Self::Error>) {
            requires old(self).actions().len() > 0, old(self).actions().last() == Access::Cleanup(old(self).identity(), Action::Killed)
                || old(self).actions().last() == Access::Cleanup(old(self).identity(), Action::Gone),
            ensures final(self).identity() == old(self).identity(),
                final(self).observed() == Some(match r { Ok(s) => ChildCleanup::Reaped(s), Err(e) => ChildCleanup::WaitFailed(e) }),
                final(self).actions() == old(self).actions().push(Access::Cleanup(old(self).identity(), Action::Wait(r is Ok))),
        }
    }
}

verus! {
    pub(super) open spec fn cleanup<C: DirectChild, S>(
        pid: i32, before: Seq<Access<i32, WaitStatus>>, after: Seq<Access<i32, WaitStatus>>, result: Result<S, C::Error>,
    ) -> bool {
        match result {
            Ok(_) => after == before,
            Err(error) if C::lost(error) => after == before,
            Err(_) => {
                let owned = before.push(Access::Cleanup(pid, Action::Outstanding));
                ||| after == before.push(Access::Cleanup(pid, Action::ProbeFailed))
                ||| after == before.push(Access::Cleanup(pid, Action::AlreadyReaped))
                ||| after == owned.push(Access::Cleanup(pid, Action::KillFailed))
                ||| after == owned.push(Access::Cleanup(pid, Action::Killed)).push(Access::Cleanup(pid, Action::Wait(true)))
                ||| after == owned.push(Access::Cleanup(pid, Action::Killed)).push(Access::Cleanup(pid, Action::Wait(false)))
                ||| after == owned.push(Access::Cleanup(pid, Action::Gone)).push(Access::Cleanup(pid, Action::Wait(true)))
                ||| after == owned.push(Access::Cleanup(pid, Action::Gone)).push(Access::Cleanup(pid, Action::Wait(false)))
            }
        }
    }

    pub(super) open spec fn terminal<P,S>(actions: Seq<Access<P,S>>, start: int) -> bool {
        actions.len() > start && actions.last() matches Access::Cleanup(_,Action::AlreadyReaped | Action::Wait(true))
    }

    /// An errno from the primary operation carries no terminal status. After
    /// another fatal error, only the last actual cleanup observation can do so.
    pub(super) open spec fn account<C: DirectChild,S>(child: &C, primary: Result<S,C::Error>) -> Option<ChildCleanup<WaitStatus,C::Error>> {
        match primary {
            Ok(_) => None,
            Err(e) if C::lost(e) => Some(ChildCleanup::OwnershipLost),
            Err(_) => child.observed(),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.0 == result, r.1 == account(final(child),result), (r.1 is Some) == (result is Err),
        (r.1 matches Some(ChildCleanup::Reaped(_))) == terminal(final(child).actions(),old(child).actions().len() as int),
        final(child).identity() == old(child).identity(),
        cleanup::<C, S>(old(child).identity(), old(child).actions(), final(child).actions(), result),
))]
pub(super) fn finish<C: DirectChild, S>(
    child: &mut C,
    result: Result<S, C::Error>,
) -> Completed<S, C::Error> {
    let Err(error) = &result else {
        return (result, None);
    };
    let state = if C::lost_child(error) {
        ChildCleanup::OwnershipLost
    } else {
        match child.poll() {
            Ok(Some(status)) => ChildCleanup::Reaped(status),
            Err(error) => ChildCleanup::ProbeFailed(error),
            Ok(None) => {
                match child.terminate() {
                    Err(error) if !C::no_such_process(&error) => {
                        return (result, Some(ChildCleanup::KillFailed(error)));
                    }
                    _ => {}
                }
                match child.reap() {
                    Ok(status) => ChildCleanup::Reaped(status),
                    Err(error) => ChildCleanup::WaitFailed(error),
                }
            }
        }
    };
    (result, Some(state))
}

/// After spawn, both rejected redirections and supervision errors follow the
/// same direct-child cleanup policy while the caller still owns reaping.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires supervision::ready_to_supervise(old(effects)),
    ensures final(child).identity() == old(child).identity(),
        result.1 == account(final(child),result.0), (result.1 is Some) == (result.0 is Err),
        (result.1 matches Some(ChildCleanup::Reaped(_))) == terminal(final(child).actions(),old(child).actions().len() as int),
        result.0 matches Ok(s) ==> super::child::decoded(s.0) == Some(super::child::Child::Exited(s)) && final(child).actions() == old(child).actions(),
        supervision::addressed(final(effects).state().accesses, old(child).identity(), shared_group, supervision::reaped(final(effects).state().accesses)),
        cleanup::<C, WaitStatus>(old(child).identity(), old(child).actions(), final(child).actions(), result.0),
        super::identity::owned_accesses(final(effects).state().accesses, final(child).actions().skip(old(child).actions().len() as int),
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
) -> Completed<WaitStatus, S::Error> {
    proof_decl! { let ghost before = child.actions(); }
    let result = match rejection {
        Some(error) => Err(error),
        None => supervision::supervise(effects, child, shared_group),
    };
    let result = finish(child, result);
    proof! { super::identity::compose::<C>(effects.state().accesses, before, child.actions(), child.identity(), shared_group, result.0); }
    result
}
