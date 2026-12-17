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
    trait Completion<Callback>: Resources<Callback, Discarded = ()> {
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

// A returning libc call cannot carry a receipt of termination.
pub(super) use std::convert::Infallible as Returned;

proof_trait! {
    pub(crate) trait TerminalReceipt {
        spec {
            spec fn possible() -> bool;
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl TerminalReceipt for Returned {
    #[cfg(verus_keep_ghost)]
    verus_trait_impl! {
        open spec fn possible() -> bool { false }
    }
}

verus! {
    impl TerminalReceipt for () {
        open spec fn possible() -> bool { true }
    }
}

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

// Decide the returning code before entry into the signal boundary. A
// rejected launch describes status 127 without fabricating a wait word.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) enum ExitDirective {
    Code(i32),
    Wait(WaitStatus),
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).phase() is Ready,
    ensures match directive {
        ExitDirective::Code(code) => r == Ok(code) && *final(io) == *old(io),
        ExitDirective::Wait(status) => match r {
            Ok(code) => code == returning_code(status) && exit_phase(status,final(io).phase())
                && exit_path(status,old(io),final(io)),
            Err(_) => terminal_exit_path(status,old(io),final(io)) && I::Terminated::possible(),
        },
    },
))]
pub(super) fn apply<I: ExitIo>(io: &mut I, directive: ExitDirective) -> Result<i32, I::Terminated> {
    match directive {
        ExitDirective::Code(code) => Ok(code),
        ExitDirective::Wait(status) => attempt(io, status),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).phase() is Ready,
    ensures match directive {
        ExitDirective::Code(code) => r == code && *final(io) == *old(io),
        ExitDirective::Wait(status) => r == returning_code(status)
            && exit_phase(status,final(io).phase()) && exit_path(status,old(io),final(io)),
    },
))]
pub(super) fn returning<I: ExitIo<Terminated = Returned>>(
    io: &mut I,
    directive: ExitDirective,
) -> i32 {
    match apply(io, directive) {
        Ok(code) => code,
        Err(_) => {
            proof! { assert(false); }
            unreachable!("the return path has no terminal receipt")
        }
    }
}

verus! {
    pub(super) open spec fn directive_result<E>(outcome:Result<Outcome<E>,E>) -> Result<ExitDirective,E> {
        match outcome {
            Err(error) => Err(error),
            Ok(Outcome::LaunchFailed(_)) => Ok(ExitDirective::Code(LAUNCH_FAILED)),
            Ok(Outcome::Exited(status)) => Ok(ExitDirective::Wait(status)),
        }
    }

    #[verifier::prophetic]
    pub(super) open spec fn diagnosed<E,D,F:FnOnce(&mut D,&E)>(
        write:F,before:&D,after:&D,error:E,
    ) -> bool {
        exists|d:&mut D| *d == *before && *final(d) == *after && #[trigger] write.ensures((d,&error),())
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires report.result() matches Ok(Outcome::LaunchFailed(error)) ==>
        forall|d:&mut D| *d == *old(diagnostic) ==> #[trigger] write.requires((d,&error)),
    ensures r == directive_result(report.result()), match report.result() {
        Ok(Outcome::LaunchFailed(error)) => diagnosed(write,old(diagnostic),final(diagnostic),error),
        _ => *final(diagnostic) == *old(diagnostic),
    },
))]
pub(super) fn directive<E, D>(
    report: Report<E>,
    diagnostic: &mut D,
    write: impl FnOnce(&mut D, &E),
) -> Result<ExitDirective, E> {
    Ok(match report.project()? {
        Outcome::Exited(status) => ExitDirective::Wait(status),
        Outcome::LaunchFailed(error) => {
            write(diagnostic, &error);
            proof! { assert(diagnosed(write,old(diagnostic),diagnostic,error)); }
            ExitDirective::Code(LAUNCH_FAILED)
        }
    })
}
