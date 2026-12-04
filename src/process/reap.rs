//! Finish a supervised operation while its single-threaded caller still owns reaping.

use super::child::WaitStatus;
#[cfg(verus_keep_ghost)]
use super::supervision::Access;
use super::supervision::{self, Supervision};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
    pub(super) enum Action { ProbeFailed, AlreadyReaped, Outstanding, Killed, Gone, KillFailed, Wait }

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
            spec fn lost(error: Self::Error) -> bool;
            spec fn gone(error: Self::Error) -> bool;
        }
        type Error;
        type Status;
        fn pid(&self) -> (id: i32) { ensures id == self.identity(), }
        fn lost_child(error: &Self::Error) -> (lost: bool) { ensures lost == Self::lost(*error), }
        fn no_such_process(error: &Self::Error) -> (gone: bool) { ensures gone == Self::gone(*error), }
        fn poll(&mut self) -> (r: Result<Option<Self::Status>, Self::Error>) {
            ensures final(self).identity() == old(self).identity(),
                final(self).actions() == old(self).actions().push(Access::Cleanup(old(self).identity(), probe(r))),
        }
        fn terminate(&mut self) -> (r: Result<(), Self::Error>) {
            requires old(self).actions().len() > 0, old(self).actions().last() == Access::Cleanup(old(self).identity(), Action::Outstanding),
            ensures final(self).identity() == old(self).identity(),
                final(self).actions() == old(self).actions().push(Access::Cleanup(old(self).identity(), match r {
                Ok(()) => Action::Killed,
                Err(e) => if Self::gone(e) { Action::Gone } else { Action::KillFailed },
            })),
        }
        fn reap(&mut self) -> (r: ()) {
            requires old(self).actions().len() > 0, old(self).actions().last() == Access::Cleanup(old(self).identity(), Action::Killed)
                || old(self).actions().last() == Access::Cleanup(old(self).identity(), Action::Gone),
            ensures final(self).identity() == old(self).identity(),
                final(self).actions() == old(self).actions().push(Access::Cleanup(old(self).identity(), Action::Wait)),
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
                ||| after == owned.push(Access::Cleanup(pid, Action::Killed)).push(Access::Cleanup(pid, Action::Wait))
                ||| after == owned.push(Access::Cleanup(pid, Action::Gone)).push(Access::Cleanup(pid, Action::Wait))
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == result, final(child).identity() == old(child).identity(),
        cleanup::<C, S>(old(child).identity(), old(child).actions(), final(child).actions(), result),
))]
pub(super) fn finish<C: DirectChild, S>(
    child: &mut C,
    result: Result<S, C::Error>,
) -> Result<S, C::Error> {
    let Err(error) = &result else { return result };
    if !C::lost_child(error) && matches!(child.poll(), Ok(None)) {
        match child.terminate() {
            Ok(()) => child.reap(),
            Err(error) if C::no_such_process(&error) => child.reap(),
            Err(_) => (),
        }
    }
    result
}

/// After spawn, both rejected redirections and supervision errors follow the
/// same direct-child cleanup policy while the caller still owns reaping.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires supervision::ready_to_supervise(old(effects)),
    ensures final(child).identity() == old(child).identity(),
        result matches Ok(s) ==> super::child::decoded(s.0) == Some(super::child::Child::Exited(s)) && final(child).actions() == old(child).actions(),
        supervision::addressed(final(effects).state().accesses, old(child).identity(), shared_group, supervision::reaped(final(effects).state().accesses)),
        cleanup::<C, WaitStatus>(old(child).identity(), old(child).actions(), final(child).actions(), result),
        super::identity::owned_accesses(final(effects).state().accesses, final(child).actions().skip(old(child).actions().len() as int),
            old(child).identity(), shared_group),
        match rejection {
            Some(error) => result == Err(error) && *final(effects) == *old(effects),
            None => final(effects).state().accesses.len() > 0 && supervision::wait_outcome(final(effects), result),
        },
))]
pub(super) fn run<S: Supervision<Child = C>, C: DirectChild<Error = S::Error>>(
    effects: &mut S,
    child: &mut C,
    shared_group: bool,
    rejection: Option<S::Error>,
) -> Result<WaitStatus, S::Error> {
    proof_decl! { let ghost before = child.actions(); }
    let result = match rejection {
        Some(error) => Err(error),
        None => supervision::supervise(effects, child, shared_group),
    };
    let result = finish(child, result);
    proof! { super::identity::compose::<C>(effects.state().accesses, before, child.actions(), child.identity(), shared_group, result); }
    result
}
