//! Release resources and finish a supervised run before propagating its status.

use super::{
    child::{Outcome, Termination, WaitStatus},
    entry::LAUNCH_FAILED,
    launch::Report,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
    pub(super) enum CompletionState<Callback,Error> {
        Unavailable,
        Pending,
        ScratchReleased,
        Completed(Callback, Result<(), Error>),
        Discarded(Callback),
        CallbackDroppedOnError(Callback),
        ReleasedOnError(Callback),
    }
}

proof_trait! {
    pub(crate) trait Resources<Callback> {
        spec {
            type Origin;
            spec fn origin(&self) -> Self::Origin;
            spec fn state(&self) -> CompletionState<Callback,Self::Error>;
            spec fn discarded(callback:Callback, result:Self::Discarded) -> bool;
        }

        type Scratch;
        type Error;
        type Discarded;

        fn release_scratch(&mut self, scratch: Self::Scratch) -> (_result: ()) {
            requires old(self).state() is Pending || old(self).state() is CallbackDroppedOnError,
            ensures final(self).state() == match old(self).state() {
                CompletionState::CallbackDroppedOnError(callback) => CompletionState::ReleasedOnError(callback),
                _ => CompletionState::ScratchReleased,
            }, final(self).origin() == old(self).origin(),
        }

        fn discard(&mut self, callback: Callback) -> (result: Self::Discarded) {
            requires old(self).state() is Pending || old(self).state() is ScratchReleased,
            ensures final(self).state() == if old(self).state() is Pending {
                CompletionState::CallbackDroppedOnError(callback)
            } else { CompletionState::Discarded(callback) }, Self::discarded(callback,result),
                final(self).origin() == old(self).origin(),
        }
    }
}

proof_trait! {
    trait Completion<Callback>: Resources<Callback> {
        spec {
            #[verifier::prophetic]
            spec fn callable(callback:Callback) -> bool;
        }
        fn complete(&mut self, callback: Callback) -> (result: Result<(), Self::Error>) {
            requires old(self).state() is ScratchReleased, Self::callable(callback),
            ensures final(self).state() == CompletionState::Completed(callback,result),
                final(self).origin() == old(self).origin(),
        }
    }
}

proof_trait! {
    pub(crate) trait LaunchDiagnostic {
        spec {
            spec fn ready(&self) -> bool;
            spec fn reported(&self, before:&Self, error:Self::Error) -> bool;
        }
        type Error;
        fn report(&mut self, error: &Self::Error) -> (_result: ()) {
            requires old(self).ready(),
            ensures final(self).reported(old(self),*error),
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
        Refused(i32),
        Raised(i32),
    }
}

proof_trait! {
    pub(crate) trait ExitIo {
        spec {
            spec fn phase(&self) -> ExitPhase;
            spec fn step(&self, before: &Self) -> bool;
        }

        fn reset(&mut self, signal: i32) -> (_result: ()) {
            requires 1 <= signal < 127, old(self).phase() is Ready,
            ensures final(self).phase() == ExitPhase::Reset(signal), final(self).step(old(self)),
        }

        fn unblock(&mut self, signal: i32) -> (admitted: bool) {
            requires 1 <= signal < 127, old(self).phase() == ExitPhase::Reset(signal),
            ensures final(self).phase() == if admitted { ExitPhase::Unblocked(signal) } else { ExitPhase::Refused(signal) },
                final(self).step(old(self)),
        }

        fn raise(&mut self, signal: i32) -> (_result: ()) {
            requires 1 <= signal < 127, old(self).phase() == ExitPhase::Unblocked(signal),
            ensures final(self).phase() == ExitPhase::Raised(signal), final(self).step(old(self)),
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

    pub(super) open spec fn exit_phase(status: WaitStatus, phase: ExitPhase) -> bool {
        match status.cause() {
            Termination::Signal(s) => phase == ExitPhase::Raised(s) || phase == ExitPhase::Refused(s),
            _ => phase is Ready,
        }
    }

    pub(super) open spec fn signal_path<I: ExitIo>(before: &I, reset: &I, mask: &I, after: &I, n: i32) -> bool {
        &&& reset.phase() == ExitPhase::Reset(n) && reset.step(before)
        &&& mask.step(reset)
        &&& (mask.phase() == ExitPhase::Refused(n) && *mask == *after
            || mask.phase() == ExitPhase::Unblocked(n) && after.phase() == ExitPhase::Raised(n) && after.step(mask))
    }

    pub(super) open spec fn exit_path<I: ExitIo>(status: WaitStatus, before: &I, after: &I) -> bool {
        match status.cause() {
            Termination::Signal(n) => exists|reset: I, mask: I| signal_path(before,&reset,&mask,after,n),
            _ => *before == *after,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(io).phase() is Ready,
    ensures exit_phase(status, final(io).phase()), exit_path(status,old(io),final(io)),
        result == returning_code(status),
))]
pub(super) fn propagate<I: ExitIo>(io: &mut I, status: WaitStatus) -> i32 {
    match status.termination() {
        Termination::Signal(signal) => {
            proof_decl! { let ghost beginning = *io; }
            io.reset(signal);
            proof_decl! { let ghost reset = *io; }
            let admitted = io.unblock(signal);
            proof_decl! { let ghost mask = *io; }
            if admitted {
                io.raise(signal);
            }
            proof! { assert(signal_path(&beginning,&reset,&mask,io,signal)); }
            128 + signal
        }
        Termination::Code(code) => i32::from(code),
        Termination::Other => 1,
    }
}

verus! {
    pub(super) open spec fn cli_projection<E,I: ExitIo,D:LaunchDiagnostic<Error=E>>(primary: Result<Outcome<E>,E>, initial: &I, exit: &I,
        before:&D, after:&D, result: Result<i32,E>) -> bool {
        match primary {
            Err(error) => result == Err(error) && *exit == *initial && after == before,
            Ok(Outcome::LaunchFailed(error)) => result == Ok(LAUNCH_FAILED)
                && *exit == *initial && after.reported(before,error),
            Ok(Outcome::Exited(status)) => result == Ok(returning_code(status))
                && exit_path(status,initial,exit) && after == before,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(io).phase() is Ready, old(diagnostic).ready(),
    ensures cli_projection(report.result(), old(io), final(io), old(diagnostic), final(diagnostic), result),
))]
pub(super) fn cli_status<I: ExitIo, D: LaunchDiagnostic>(
    report: Report<D::Error>,
    io: &mut I,
    diagnostic: &mut D,
) -> Result<i32, D::Error> {
    match report.project()? {
        Outcome::Exited(status) => Ok(propagate(io, status)),
        Outcome::LaunchFailed(error) => {
            diagnostic.report(&error);
            Ok(LAUNCH_FAILED)
        }
    }
}

verus! {
    pub(super) open spec fn completed_exit<E,I: ExitIo>(outcome: Result<Outcome<E>,E>, before: &I, after: &I) -> bool {
        match outcome {
            Ok(Outcome::Exited(status)) if status.0 != 0 => exit_path(status,before,after),
            _ => *before == *after,
        }
    }

    pub(super) open spec fn completed<C,E>(outcome: Result<Outcome<E>, E>, state: CompletionState<C,E>,
        callback: C, phase: ExitPhase, result: Result<i32,E>) -> bool {
        match outcome {
            Err(error) => state == CompletionState::ReleasedOnError(callback) && phase is Ready && result == Err(error),
            Ok(Outcome::LaunchFailed(_)) => state == CompletionState::Discarded(callback) && phase is Ready && result == Ok(LAUNCH_FAILED),
            Ok(Outcome::Exited(status)) => {
                &&& if status.0 == 0 { state matches CompletionState::Completed(invoked,_) && invoked == callback } else { state == CompletionState::Discarded(callback) }
                &&& match state {
                    CompletionState::Completed(_,Err(error)) => phase is Ready && result == Err(error),
                    _ => exit_phase(status, phase) && result == Ok(returning_code(status)),
                }
            },
        }
    }
}
