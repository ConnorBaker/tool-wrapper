//! Release resources and finish a supervised run before propagating its status.

use super::child::{Outcome, Termination, WaitStatus};
use super::entry::LAUNCH_FAILED;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
    pub(super) enum CompletionState<Error> {
        Pending,
        ScratchReleased,
        Completed(Result<(), Error>),
        Discarded,
        CallbackDroppedOnError,
        ReleasedOnError,
    }
}

proof_trait! {
    pub(crate) trait Resources<Callback> {
        spec {
            spec fn state(&self) -> CompletionState<Self::Error>;
            spec fn invocation(&self) -> Option<Callback>;
        }

        type Scratch;
        type Error;

        fn release_scratch(&mut self, scratch: Self::Scratch) -> (_result: ()) {
            requires old(self).state() is Pending || old(self).state() is CallbackDroppedOnError,
            ensures final(self).invocation() == old(self).invocation(),
                final(self).state() == if old(self).state() is Pending {
                CompletionState::ScratchReleased
            } else { CompletionState::ReleasedOnError },
        }

        fn discard(&mut self, callback: Callback) -> (_result: ()) {
            requires old(self).state() is Pending || old(self).state() is ScratchReleased,
            ensures final(self).invocation() == old(self).invocation(),
                final(self).state() == if old(self).state() is Pending {
                CompletionState::CallbackDroppedOnError
            } else { CompletionState::Discarded },
        }
    }
}

proof_trait! {
    trait Completion<Callback>: Resources<Callback> {
        spec {}
        fn complete(&mut self, callback: Callback) -> (result: Result<(), Self::Error>) {
            requires old(self).state() is ScratchReleased,
            ensures final(self).state() == CompletionState::Completed(result), final(self).invocation() == Some(callback),
        }
    }
}

proof_trait! {
    pub(crate) trait LaunchDiagnostic {
        spec { spec fn reports(&self) -> Seq<Self::Error>; }
        type Error;
        fn report(&mut self, error: Self::Error) -> (_result: ()) {
            ensures final(self).reports() == old(self).reports().push(error),
        }
    }
}

// Re-raising can terminate the caller. The postconditions below describe
// executions in which each attempt returned to the wrapper.
verus! {
    pub(super) enum ExitPhase {
        Ready,
        Reset(i32),
        Unblocked(i32),
        Raised(i32),
    }
}

proof_trait! {
    pub(crate) trait ExitIo {
        spec { spec fn phase(&self) -> ExitPhase; }

        fn reset(&mut self, signal: i32) -> (_result: ()) {
            requires old(self).phase() is Ready,
            ensures final(self).phase() == ExitPhase::Reset(signal),
        }

        fn unblock(&mut self, signal: i32) -> (_result: ()) {
            requires old(self).phase() == ExitPhase::Reset(signal),
            ensures final(self).phase() == ExitPhase::Unblocked(signal),
        }

        fn raise(&mut self, signal: i32) -> (_result: ()) {
            requires old(self).phase() == ExitPhase::Unblocked(signal),
            ensures final(self).phase() == ExitPhase::Raised(signal),
        }
    }
}

verus! {
    pub(super) open spec fn returning_code(status: WaitStatus) -> i32 {
        match status.cause() {
            Termination::Signal(s) => (128 + s) as i32,
            Termination::Code(c) => c as i32,
            Termination::Other => 1,
        }
    }

    pub(super) open spec fn exit_phase(status: WaitStatus) -> ExitPhase {
        match status.cause() {
            Termination::Signal(s) => ExitPhase::Raised(s),
            _ => ExitPhase::Ready,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(io).phase() is Ready,
    ensures final(io).phase() == exit_phase(status), result == returning_code(status),
))]
pub(super) fn propagate<I: ExitIo>(io: &mut I, status: WaitStatus) -> i32 {
    match status.termination() {
        Termination::Signal(signal) => {
            io.reset(signal);
            io.unblock(signal);
            io.raise(signal);
            128 + signal
        }
        Termination::Code(code) => i32::from(code),
        Termination::Other => 1,
    }
}

verus! {
    pub(super) open spec fn completed<E>(outcome: Result<Outcome<WaitStatus, E>, E>, state: CompletionState<E>,
        phase: ExitPhase, result: Result<i32,E>) -> bool {
        match outcome {
            Err(error) => state is ReleasedOnError && phase is Ready && result == Err(error),
            Ok(Outcome::LaunchFailed(_)) => state is Discarded && phase is Ready && result == Ok(LAUNCH_FAILED),
            Ok(Outcome::Exited(status)) => {
                &&& if status.0 == 0 { state is Completed } else { state is Discarded }
                &&& match state {
                    CompletionState::Completed(Err(error)) => phase is Ready && result == Err(error),
                    _ => phase == exit_phase(status) && result == Ok(returning_code(status)),
                }
            },
        }
    }
}

/// A successful child returns the still-owned callback after releasing scratch.
pub(crate) enum Step<C> {
    Ready(C),
    Returned(i32),
}

verus! {
    pub(crate) open spec fn gated<C,E>(outcome: Result<Outcome<WaitStatus,E>,E>, callback:C,
        state:CompletionState<E>, phase:ExitPhase, step:Result<Step<C>,E>) -> bool {
        if outcome == Ok(Outcome::Exited(WaitStatus(0))) {
            state is ScratchReleased && phase is Ready && step == Ok(Step::Ready(callback))
        } else {
            match step {
                Ok(Step::Returned(code)) => completed(outcome,state,phase,Ok(code)),
                Err(error) => completed(outcome,state,phase,Err(error)),
                _ => false,
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(effects).state() is Pending, old(exit).phase() is Ready,
    ensures gated(outcome, callback, final(effects).state(), final(exit).phase(), r),
        final(effects).invocation() == old(effects).invocation(),
))]
pub(super) fn gate<
    Callback,
    C: Resources<Callback>,
    D: LaunchDiagnostic<Error = C::Error>,
    I: ExitIo,
>(
    effects: &mut C,
    exit: &mut I,
    diag: D,
    outcome: Result<Outcome<WaitStatus, C::Error>, C::Error>,
    scratch: C::Scratch,
    callback: Callback,
) -> Result<Step<Callback>, C::Error> {
    let child = {
        // The command owns its descriptor hooks. Release them before the scratch lease.
        let mut diagnostic = diag;
        proof_decl! { let ghost reports = diagnostic.reports(); }
        let child = match outcome {
            Err(error) => Err(error),
            Ok(Outcome::Exited(status)) => Ok(Some(status)),
            Ok(Outcome::LaunchFailed(error)) => {
                diagnostic.report(error);
                Ok(None)
            }
        };
        proof! { assert(diagnostic.reports() == match outcome {
            Ok(Outcome::LaunchFailed(e)) => reports.push(e), _ => reports,
        }); }
        child
    };
    let status = match child {
        Ok(status) => status,
        Err(error) => {
            effects.discard(callback);
            effects.release_scratch(scratch);
            return Err(error);
        }
    };
    effects.release_scratch(scratch);
    // Only the complete zero wait word is a successful child exit.
    if matches!(status, Some(WaitStatus(0))) {
        return Ok(Step::Ready(callback));
    }
    effects.discard(callback);
    Ok(Step::Returned(match status {
        Some(status) => propagate(exit, status),
        None => LAUNCH_FAILED,
    }))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(effects).state() is Pending, old(exit).phase() is Ready,
    ensures completed(outcome, final(effects).state(), final(exit).phase(), r),
        final(effects).invocation() == if outcome == Ok(Outcome::Exited(WaitStatus(0))) {
            Some(callback)
        } else { old(effects).invocation() },
))]
pub(super) fn finish<
    Callback,
    C: Completion<Callback>,
    D: LaunchDiagnostic<Error = C::Error>,
    I: ExitIo,
>(
    effects: &mut C,
    exit: &mut I,
    diag: D,
    outcome: Result<Outcome<WaitStatus, C::Error>, C::Error>,
    scratch: C::Scratch,
    callback: Callback,
) -> Result<i32, C::Error> {
    match gate(effects, exit, diag, outcome, scratch, callback)? {
        Step::Ready(callback) => {
            proof! { assert(WaitStatus(0).cause() == Termination::Code(0)) by(compute_only); }
            effects.complete(callback)?;
            Ok(0)
        }
        Step::Returned(code) => Ok(code),
    }
}
