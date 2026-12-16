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

// A returning libc call cannot carry a receipt of termination.
pub(super) use std::convert::Infallible as Returned;

proof_trait! {
    pub(crate) trait TerminalReceipt {
        spec {
            spec fn possible() -> bool;
        }
    }
}

verus! {
    impl TerminalReceipt for Returned {
        open spec fn possible() -> bool { false }
    }

    impl TerminalReceipt for () {
        open spec fn possible() -> bool { true }
    }
}

#[cfg(not(verus_keep_ghost))]
impl TerminalReceipt for Returned {}
verus! {
    pub(super) enum ExitPhase {
        Ready,
        Reset(i32),
        Unblocked(i32),
        Refused(i32),
        Raised(i32),
        TerminatedOnReset(i32),
        TerminatedOnUnblock(i32),
        TerminatedOnRaise(i32),
    }
}

proof_trait! {
    pub(crate) trait ExitIo {
        spec {
            spec fn phase(&self) -> ExitPhase;
            spec fn step(&self, before: &Self) -> bool;
        }

        type Terminated: TerminalReceipt;

        fn reset(&mut self, signal: i32) -> (r: Result<(),Self::Terminated>) {
            requires 1 <= signal < 127, old(self).phase() is Ready,
            ensures final(self).phase() == if r is Ok { ExitPhase::Reset(signal) } else { ExitPhase::TerminatedOnReset(signal) },
                final(self).step(old(self)), r is Err ==> Self::Terminated::possible(),
        }

        fn unblock(&mut self, signal: i32) -> (r: Result<bool,Self::Terminated>) {
            requires 1 <= signal < 127, old(self).phase() == ExitPhase::Reset(signal),
            ensures final(self).phase() == match r {
                    Ok(true) => ExitPhase::Unblocked(signal),
                    Ok(false) => ExitPhase::Refused(signal),
                    Err(_) => ExitPhase::TerminatedOnUnblock(signal),
                },
                final(self).step(old(self)), r is Err ==> Self::Terminated::possible(),
        }

        fn raise(&mut self, signal: i32) -> (r: Result<(),Self::Terminated>) {
            requires 1 <= signal < 127, old(self).phase() == ExitPhase::Unblocked(signal),
            ensures final(self).phase() == if r is Ok { ExitPhase::Raised(signal) } else { ExitPhase::TerminatedOnRaise(signal) },
                final(self).step(old(self)), r is Err ==> Self::Terminated::possible(),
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
    pub(super) open spec fn terminal_path<I: ExitIo>(before: &I, reset: &I, mask: &I, after: &I, n: i32) -> bool {
        match after.phase() {
            ExitPhase::TerminatedOnReset(s) => s == n && after.step(before),
            ExitPhase::TerminatedOnUnblock(s) => s == n && reset.phase() == ExitPhase::Reset(n)
                && reset.step(before) && after.step(reset),
            ExitPhase::TerminatedOnRaise(s) => s == n && reset.phase() == ExitPhase::Reset(n)
                && reset.step(before) && mask.phase() == ExitPhase::Unblocked(n)
                && mask.step(reset) && after.step(mask),
            _ => false,
        }
    }

    pub(super) open spec fn terminal_exit_path<I:ExitIo>(status:WaitStatus,before:&I,after:&I)->bool {
        status.cause() matches Termination::Signal(n) &&
            exists|reset:I,mask:I| #[trigger] terminal_path(before,&reset,&mask,after,n)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(io).phase() is Ready,
    ensures match result {
        Ok(code) => exit_phase(status,final(io).phase()) && exit_path(status,old(io),final(io)) && code == returning_code(status),
        Err(_) => terminal_exit_path(status,old(io),final(io)) && I::Terminated::possible(),
    },
))]
pub(super) fn attempt<I: ExitIo>(io: &mut I, status: WaitStatus) -> Result<i32, I::Terminated> {
    match status.termination() {
        Termination::Signal(signal) => {
            proof_decl! { let ghost beginning = *io; }
            let reset = io.reset(signal);
            proof! {
                if reset is Err { assert(terminal_path(&beginning,io,io,io,signal)); }
            }
            reset?;
            proof_decl! { let ghost reset_done = *io; }
            let admitted = io.unblock(signal);
            proof! {
                if admitted is Err { assert(terminal_path(&beginning,&reset_done,io,io,signal)); }
            }
            let admitted = admitted?;
            proof_decl! { let ghost mask = *io; }
            if admitted {
                let raised = io.raise(signal);
                proof! {
                    if raised is Err { assert(terminal_path(&beginning,&reset_done,&mask,io,signal)); }
                }
                raised?;
            }
            proof! { assert(signal_path(&beginning,&reset_done,&mask,io,signal)); }
            Ok(128 + signal)
        }
        Termination::Code(code) => Ok(i32::from(code)),
        Termination::Other => Ok(1),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(io).phase() is Ready,
    ensures exit_phase(status, final(io).phase()), exit_path(status,old(io),final(io)),
        result == returning_code(status),
))]
pub(super) fn propagate<I: ExitIo<Terminated = Returned>>(io: &mut I, status: WaitStatus) -> i32 {
    match attempt(io, status) {
        Ok(code) => code,
        Err(_) => {
            proof! { assert(false); }
            unreachable!("the return path has no terminal receipt")
        }
    }
}

proof_trait! {
    trait ReportExit {
        spec {
            spec fn exit_ready(&self) -> bool;
            spec fn failure_code() -> Self::Code;
            spec fn propagated(status: WaitStatus, before: &Self, after: &Self, result: Self::Code) -> bool;
        }
        type Code;
        fn launch_failure() -> (code: Self::Code) { ensures code == Self::failure_code(), }
        fn finish_status(&mut self, status: WaitStatus) -> (code: Self::Code) {
            requires old(self).exit_ready(),
            ensures Self::propagated(status,old(self),final(self),code),
        }
    }
}

verus! {
    impl<I: ExitIo<Terminated = Returned>> ReportExit for I {
        type Code = i32;

        closed spec fn exit_ready(&self) -> bool { self.phase() is Ready }
        closed spec fn failure_code() -> i32 { LAUNCH_FAILED }
        closed spec fn propagated(status: WaitStatus, before: &Self, after: &Self, result: i32) -> bool {
            exit_path(status,before,after) && result == returning_code(status)
        }

        fn launch_failure() -> i32 {
            LAUNCH_FAILED
        }

        fn finish_status(&mut self, status: WaitStatus) -> i32 {
            propagate(self, status)
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl<I: ExitIo<Terminated = Returned>> ReportExit for I {
    type Code = i32;

    fn launch_failure() -> i32 {
        LAUNCH_FAILED
    }

    fn finish_status(&mut self, status: WaitStatus) -> i32 {
        propagate(self, status)
    }
}

verus! {
    pub(super) open spec fn cli_projection<E,I: ReportExit,D:LaunchDiagnostic<Error=E>>(
        primary: Result<Outcome<E>,E>, initial: &I, exit: &I, before:&D, after:&D, result: Result<I::Code,E>,
    ) -> bool {
        match primary {
            Err(error) => result == Err(error) && *exit == *initial && after == before,
            Ok(Outcome::LaunchFailed(error)) => result == Ok(I::failure_code())
                && *exit == *initial && after.reported(before,error),
            Ok(Outcome::Exited(status)) => result matches Ok(code)
                && I::propagated(status,initial,exit,code) && after == before,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(io).exit_ready(), old(diagnostic).ready(),
    ensures cli_projection(report.result(), old(io), final(io), old(diagnostic), final(diagnostic), result),
))]
pub(super) fn cli_status<I: ReportExit, D: LaunchDiagnostic>(
    report: Report<D::Error>,
    io: &mut I,
    diagnostic: &mut D,
) -> Result<I::Code, D::Error> {
    match report.project()? {
        Outcome::Exited(status) => Ok(io.finish_status(status)),
        Outcome::LaunchFailed(error) => {
            diagnostic.report(&error);
            Ok(I::launch_failure())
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
