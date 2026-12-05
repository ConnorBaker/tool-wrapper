//! Release resources and finish a supervised run before propagating its status.

use super::child::{Termination, WaitStatus};
#[cfg(verus_keep_ghost)]
use super::{child::Outcome, entry::LAUNCH_FAILED};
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
        fn report(&mut self, error: &Self::Error) -> (_result: ()) {
            ensures final(self).reports() == old(self).reports().push(*error),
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
