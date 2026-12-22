//! Release resources and finish a supervised run before propagating its status.

#[cfg(verus_keep_ghost)]
use super::child::Outcome;
use super::{
    child::{Termination, WaitStatus},
    entry::LAUNCH_FAILED,
    launch::{CommandResult, Report},
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
    pub(super) enum CompletionState<Callback,Error> {
        Completed(Callback, Result<(), Error>),
        Discarded(Callback),
    }
}

// A returning libc call cannot carry a receipt of termination.
pub(super) use std::convert::Infallible as Returned;

// The verifier treats Infallible as opaque. Keep the returning and
// terminating cases distinct even when their status codes would agree.
proof_trait! {
    pub(crate) trait TerminalReceipt {
        spec { spec fn possible() -> bool; }
    }
}

#[cfg(not(verus_keep_ghost))]
impl TerminalReceipt for Returned {}

verus! {
    impl TerminalReceipt for Returned {
        open spec fn possible() -> bool { false }
    }

    impl TerminalReceipt for () {
        open spec fn possible() -> bool { true }
    }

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
    let status = match directive {
        ExitDirective::Code(code) => return Ok(code),
        ExitDirective::Wait(status) => status,
    };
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
    let Ok(code) = apply(io, directive);
    code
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
    requires report.outcome matches CommandResult::LaunchFailed(error) ==>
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
    Ok(match report.outcome {
        CommandResult::SetupFailed(error) | CommandResult::SupervisionFailed { error, .. } => {
            return Err(error);
        }
        CommandResult::Exited(status) => {
            if status.0 == 0 {
                report.restoration.into_result()?;
            }
            ExitDirective::Wait(status)
        }
        CommandResult::LaunchFailed(error) => {
            drop(report.restoration);
            write(diagnostic, &error);
            proof! { assert(diagnosed(write,old(diagnostic),diagnostic,error)); }
            ExitDirective::Code(LAUNCH_FAILED)
        }
    })
}
