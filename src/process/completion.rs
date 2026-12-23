//! Release resources and finish a supervised run before propagating its status.

#[cfg(verus_keep_ghost)]
use super::child::Outcome;
#[cfg(not(verus_keep_ghost))]
use super::linux as exit;
use super::{
    child::{Termination, WaitStatus},
    entry::LAUNCH_FAILED,
    launch::{CommandResult, Report},
};
#[cfg(verus_keep_ghost)]
use crate::native_exit_signal as exit;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
    pub(super) enum CompletionState<Callback,Error> {
        Completed(Callback, Result<(), Error>),
        Discarded(Callback),
    }
}

// Only the verifier can observe a thread that never returned from libc.
#[cfg(not(verus_keep_ghost))]
pub(super) type Terminated = std::convert::Infallible;
#[cfg(verus_keep_ghost)]
pub(super) type Terminated = ();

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
    ensures match directive {
        ExitDirective::Code(code) => r == Ok(code) && *final(io) == *old(io),
        ExitDirective::Wait(status) =>
            exit::projection(old(io),final(io),status,r.ok())
            && (r matches Ok(code) ==> code == returning_code(status)),
    },
))]
pub(super) fn apply<#[cfg(verus_keep_ghost)] I: exit::Boundary>(
    #[cfg(verus_keep_ghost)] io: &mut I,
    directive: ExitDirective,
) -> Result<i32, Terminated> {
    let status = match directive {
        ExitDirective::Code(code) => return Ok(code),
        ExitDirective::Wait(status) => status,
    };
    match status.termination() {
        Termination::Signal(signal) => {
            proof_decl! { let ghost beginning = *io; }
            let reset = with_actor!(io, exit::reset(signal));
            proof! {
                if reset is Err { exit::conclude(&beginning,io,io,io,status,signal,false); }
            }
            reset?;
            proof_decl! { let ghost reset_done = *io; }
            let admitted = with_actor!(io, exit::unblock(signal));
            proof! {
                if admitted is Err { exit::conclude(&beginning,&reset_done,io,io,status,signal,false); }
            }
            let admitted = admitted?;
            proof_decl! { let ghost mask = *io; }
            if admitted {
                let raised = with_actor!(io, exit::raise(signal));
                proof! {
                    if raised is Err { exit::conclude(&beginning,&reset_done,&mask,io,status,signal,false); }
                }
                raised?;
            }
            proof! { exit::conclude(&beginning,&reset_done,&mask,io,status,signal,true); }
            Ok(128 + signal)
        }
        Termination::Code(code) => Ok(i32::from(code)),
        Termination::Other => Ok(1),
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
