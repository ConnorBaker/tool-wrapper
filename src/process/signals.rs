//! Save and restore the signal state shared by the supervisor and its child.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
    // One successful SIG_SETMASK observation. Linux samples these sets at the
    // mask change, after the disposition restore. Handlers may run before
    // userspace regains control; the sample does not predict their return.
    pub(super) struct MaskChange {
        pub pending: Set<i32>,
        pub before: Set<i32>,
        pub after: Set<i32>,
    }

    pub(super) open spec fn newly_eligible(change: MaskChange) -> Set<i32> {
        change.pending.difference(change.after).difference(change.pending.difference(change.before))
    }

    pub(super) enum Phase<Mask, Child, Error> {
        Setup(Mask),
        BlockFailed(Error),
        Blocked(Mask),
        SetupFailed(Mask, Error),
        // The parent saved this pair before spawn. The child inherits a copy.
        Ready(Mask, Child),
        RollbackAttempted(Mask, Error, Result<(),Error>),
        ChildRestoreAttempted(Mask, Child, Result<(), Error>),
        RestoreAttempted(Mask, Child, Result<(), Error>, Result<(), Error>),
    }
}

proof_trait! {
    trait SignalIo {
        spec {
            spec fn phase(&self) -> Phase<Self::Mask, Self::Child, Self::Error>;
            // Effective mask bits, as interpreted by the calling thread's ABI.
            spec fn members(mask: Self::Mask) -> Set<i32>;
            spec fn mask_change(&self) -> Option<MaskChange>;
        }

        type Mask;
        type Child;
        type Error;

        fn block(&mut self, watched: &Self::Mask) -> (result: Result<Self::Mask, Self::Error>) {
            requires old(self).phase() == Phase::Setup(*watched),
            ensures final(self).phase() == match result {
                Ok(mask) => Phase::Blocked(mask),
                Err(error) => Phase::BlockFailed(error),
            },
        }

        fn default_child(&mut self) -> (result: Result<Self::Child, Self::Error>) {
            requires old(self).phase() is Blocked,
            ensures final(self).phase() == match result {
                Ok(child) => Phase::Ready(old(self).phase()->Blocked_0, child),
                Err(error) => Phase::SetupFailed(old(self).phase()->Blocked_0, error),
            },
        }

        fn restore_child(&mut self, child: &Self::Child) -> (result: Result<(), Self::Error>) {
            requires old(self).phase() matches Phase::Ready(_, saved) && saved == *child,
            ensures final(self).phase() == Phase::ChildRestoreAttempted(old(self).phase()->Ready_0, *child, result),
        }

        fn restore_mask(&mut self, mask: &Self::Mask) -> (result: Result<(), Self::Error>) {
            requires match old(self).phase() {
                Phase::SetupFailed(saved, _) | Phase::ChildRestoreAttempted(saved, _, _) => saved == *mask,
                _ => false,
            },
            ensures final(self).mask_change() matches Some(change) ==> change.after == Self::members(*mask),
                final(self).mask_change() is Some <==> result is Ok,
                final(self).phase() == match old(self).phase() {
                Phase::SetupFailed(saved, error) => Phase::RollbackAttempted(saved, error, result),
                Phase::ChildRestoreAttempted(mask, saved, child) => Phase::RestoreAttempted(mask, saved, child, result),
                _ => old(self).phase(),
            },
        }
    }
}

verus! {
    pub(super) open spec fn restoration<M, A, E>(phase: Phase<M,A,E>, mask: M, action: A) -> Option<Result<(),E>> {
        match phase {
            Phase::RestoreAttempted(m, a, Ok(()), r) if m == mask && a == action => Some(r),
            Phase::RestoreAttempted(m, a, Err(e), _) if m == mask && a == action => Some(Err(e)),
            _ => None,
        }
    }

    pub(super) open spec fn mask_boundary<S: SignalIo>(io: &S, saved: S::Mask) -> bool {
        let set = S::members(saved);
        let result = match io.phase() {
            Phase::RestoreAttempted(mask, _, _, result) if mask == saved => Some(result),
            Phase::RollbackAttempted(mask, _, result) if mask == saved => Some(result),
            _ => None,
        };
        &&& result is Some
        &&& match io.mask_change() {
            None => result->Some_0 is Err,
            Some(change) => result->Some_0 is Ok && change.after == set &&
                forall|signal: i32| #[trigger] newly_eligible(change).contains(signal) ==
                    (change.pending.contains(signal) && change.before.contains(signal) && !set.contains(signal)),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(io).phase() == Phase::Setup(*watched),
    ensures match result {
        Ok((mask, child)) => final(io).phase() == Phase::Ready(mask, child),
        Err(error) => final(io).phase() == Phase::BlockFailed(error)
            || (final(io).phase() matches Phase::RollbackAttempted(saved, original, _) &&
                original == error && mask_boundary(final(io), saved)),
    },
))]
pub(super) fn block<S: SignalIo>(
    io: &mut S,
    watched: &S::Mask,
) -> Result<(S::Mask, S::Child), S::Error> {
    let mask = io.block(watched)?;
    match io.default_child() {
        Ok(child) => Ok((mask, child)),
        Err(error) => {
            let _ = io.restore_mask(&mask);
            Err(error)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(io).phase() == Phase::Ready(*mask, *child),
    ensures mask_boundary(final(io), *mask), restoration(final(io).phase(), *mask, *child) == Some(result),
))]
pub(super) fn restore<S: SignalIo>(
    io: &mut S,
    mask: &S::Mask,
    child: &S::Child,
) -> Result<(), S::Error> {
    let action = io.restore_child(child);
    let mask = io.restore_mask(mask);
    action.and(mask)
}

// One suspension uses a single signal and its singleton mask throughout.
verus! {
    pub(super) enum StopPhase<Action, Error> {
        Ready,
        InstallFailed(Error),
        Installed(Action),
        Raised(Action, Result<(), Error>),
        Unblocked(Action, Result<(), Error>),
        Reblocked(Action, Result<(), Error>, Result<(), Error>),
        Restored(Result<(), Error>, Result<(), Error>, Result<(), Error>),
    }
}

proof_trait! {
    trait StopIo {
        spec { spec fn phase(&self) -> StopPhase<Self::Action, Self::Error>; }

        type Action;
        type Error;

        fn install_default(&mut self) -> (result: Result<Self::Action, Self::Error>) {
            requires old(self).phase() is Ready,
            ensures final(self).phase() == match result {
                Ok(saved) => StopPhase::Installed(saved),
                Err(error) => StopPhase::InstallFailed(error),
            },
        }

        fn raise(&mut self) -> (result: Result<(), Self::Error>) {
            requires old(self).phase() is Installed,
            ensures final(self).phase() == StopPhase::Raised(old(self).phase()->Installed_0, result),
        }

        fn unblock(&mut self) -> (result: Result<(), Self::Error>) {
            requires old(self).phase() matches StopPhase::Raised(_, Ok(())),
            ensures final(self).phase() == StopPhase::Unblocked(old(self).phase()->Raised_0, result),
        }

        fn reblock(&mut self) -> (result: Result<(), Self::Error>) {
            requires old(self).phase() matches StopPhase::Raised(_, Err(_)) || old(self).phase() is Unblocked,
            ensures match old(self).phase() {
                StopPhase::Raised(saved, stopped) | StopPhase::Unblocked(saved, stopped) =>
                    final(self).phase() == StopPhase::Reblocked(saved, stopped, result),
                _ => false,
            },
        }

        fn restore(&mut self, action: &Self::Action) -> (result: Result<(), Self::Error>) {
            requires old(self).phase() matches StopPhase::Reblocked(saved, _, _) && saved == *action,
            ensures final(self).phase() == StopPhase::Restored(old(self).phase()->Reblocked_1,
                old(self).phase()->Reblocked_2, result),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(io).phase() is Ready,
    ensures match final(io).phase() {
        StopPhase::InstallFailed(error) => result == Err(error),
        StopPhase::Restored(Err(error), _, _) | StopPhase::Restored(Ok(()), Err(error), _) =>
            result == Err(error),
        StopPhase::Restored(Ok(()), Ok(()), restored) => result == restored,
        _ => false,
    },
))]
pub(super) fn suspend<S: StopIo>(io: &mut S) -> Result<(), S::Error> {
    let saved = io.install_default()?;
    let stopped = match io.raise() {
        Ok(()) => io.unblock(),
        Err(error) => Err(error),
    };
    let blocked = io.reblock();
    let restored = io.restore(&saved);
    stopped.and(blocked).and(restored)
}
