//! Release resources and finish a supervised run before propagating its status.

#[cfg(verus_keep_ghost)]
use super::child::Outcome;
use super::{
    child::{Termination, WaitStatus},
    entry::LAUNCH_FAILED,
    launch::{CommandResult, Report},
};
#[cfg(verus_keep_ghost)]
use crate::{
    native_delivery::admitted,
    native_exit_signal::{self as exit, Selected},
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

}

// Each call either returns or cuts off this thread's history at delivery.
// The return path must establish the native history, including any libc
// mask changes, directly from these observations.
proof_trait! {
    pub(crate) trait ExitIo {
        spec {
            type Native: exit::Boundary;
            spec fn native(&self) -> Self::Native;
        }
        type Terminated: TerminalReceipt;

        fn reset(&mut self, signal: i32) -> (r: Result<(),Self::Terminated>) {
            requires 1 <= signal < 127,
            ensures r is Err ==> Self::Terminated::possible(),
                r is Err ==> admitted(old(self).native().libc(),signal),
                if r is Ok {
                    exit::reset_effect(&old(self).native(),&final(self).native(),signal,true,true)
                    || exit::reset_effect(&old(self).native(),&final(self).native(),signal,false,true)
                } else { exit::reset_reply(&old(self).native(),&final(self).native(),signal,None) },
        }

        fn unblock(&mut self, signal: i32) -> (r: Result<bool,Self::Terminated>) {
            requires 1 <= signal < 127,
            ensures r is Err ==> Self::Terminated::possible(),
                if admitted(old(self).native().libc(),signal) {
                    &&& r != Ok(false) && exit::fixed(&old(self).native(),&final(self).native())
                    &&& exit::unblock_effect(&old(self).native(),&final(self).native(),signal,r is Ok)
                } else { r == Ok(false) && old(self).native() == final(self).native() },
        }

        fn raise(&mut self, signal: i32) -> (r: Result<(),Self::Terminated>) {
            requires admitted(old(self).native().libc(),signal),
            ensures r is Err ==> Self::Terminated::possible(),
                exit::raise_effect(&old(self).native(),&final(self).native(),signal,true,r is Ok)
                    || exit::raise_effect(&old(self).native(),&final(self).native(),signal,false,r is Ok),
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

}

// Decide the returning code before entry into the signal boundary. A
// rejected launch describes status 127 without fabricating a wait word.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) enum ExitDirective {
    Code(i32),
    Wait(WaitStatus),
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r is Err ==> I::Terminated::possible(),
        match directive {
            ExitDirective::Code(code) => r == Ok(code) && *final(io) == *old(io),
            ExitDirective::Wait(status) => exit::projection(&old(io).native(),&final(io).native(),status,r.ok()),
        },
))]
pub(super) fn apply<I: ExitIo>(io: &mut I, directive: ExitDirective) -> Result<i32, I::Terminated> {
    let status = match directive {
        ExitDirective::Code(code) => return Ok(code),
        ExitDirective::Wait(status) => status,
    };
    match status.termination() {
        Termination::Signal(signal) => {
            proof_decl! { let ghost beginning = io.native(); }
            let reset = io.reset(signal);
            proof! {
                if reset is Err { exit::conclude(&beginning,&io.native(),&io.native(),&io.native(),status,signal,false); }
            }
            reset?;
            proof_decl! { let ghost reset_done = io.native(); }
            let admitted = io.unblock(signal);
            proof! {
                if admitted is Err { exit::conclude(&beginning,&reset_done,&io.native(),&io.native(),status,signal,false); }
            }
            let admitted = admitted?;
            proof_decl! { let ghost mask = io.native(); }
            if admitted {
                let raised = io.raise(signal);
                proof! {
                    if raised is Err { exit::conclude(&beginning,&reset_done,&mask,&io.native(),status,signal,false); }
                }
                raised?;
            }
            proof! { exit::conclude(&beginning,&reset_done,&mask,&io.native(),status,signal,true); }
            Ok(128 + signal)
        }
        Termination::Code(code) => Ok(i32::from(code)),
        Termination::Other => Ok(1),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match directive {
        ExitDirective::Code(code) => r == code && *final(io) == *old(io),
        ExitDirective::Wait(status) => r == returning_code(status)
            && exit::projection(&old(io).native(),&final(io).native(),status,Some(r)),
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
