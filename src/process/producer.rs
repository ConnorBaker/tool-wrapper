//! Build a command for a prepared output and gate its editor on the producer's exact wait status.

use super::child::{Outcome, WaitStatus};
use super::completion::{self, Completion, ExitIo, Resources};
use super::entry::LAUNCH_FAILED;
use super::launch::{CommandResult, Report};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(crate) type RunResult<E> = Report<E>;
pub(crate) type GateResult<C, E, D> = Result<C, (RunResult<E>, D)>;

#[cfg(any(feature = "publish", verus_keep_ghost))]
proof_trait! {
    pub(crate) trait Builder<Output>: Sized {
        spec {
            // An individual caller-supplied builder observes this prepared output.
            spec fn prepared(&self, output: Output) -> Result<Self::Command, Self::Error>;
        }
        type Command;
        type Error;
        fn command(self, output: &Output) -> (r: Result<Self::Command, Self::Error>) {
            ensures r == self.prepared(*output),
        }
    }
}

proof_trait! {
    pub(crate) trait Runner {
        spec {
            spec fn run(&self) -> Option<(Self::Command, Self::Scratch, RunResult<Self::Error>)>;
        }
        type Command;
        type Error;
        type Scratch;
        fn supervise(&mut self, command: Self::Command, scratch: &Self::Scratch, diagnose_launch: bool) -> (r: RunResult<Self::Error>) {
            requires old(self).run() is None,
            ensures final(self).run() == Some((command, *scratch, r)),
        }
    }
}

verus! {
    pub(crate) open spec fn primary<C,E,D>(r:GateResult<C,E,D>) -> Result<C,RunResult<E>> {
        match r { Ok(c) => Ok(c), Err((report,_)) => Err(report) }
    }

    pub(crate) open spec fn before_scratch<C,E>(report:RunResult<E>, callback:C) -> completion::CompletionState<C,E> {
        if report.result() is Err { completion::CompletionState::CallbackDroppedOnError(callback) }
        else { completion::CompletionState::Pending }
    }

    pub(crate) open spec fn gated<C,E>(report:RunResult<E>, callback:C,
        state:completion::CompletionState<C,E>, step:Result<C,RunResult<E>>) -> bool {
        match report.result() {
            Err(_) => state == completion::CompletionState::ReleasedOnError(callback) && step == Err(report),
            Ok(Outcome::Exited(WaitStatus(0))) => state is ScratchReleased && step == Ok(callback),
            _ => state == completion::CompletionState::Discarded(callback) && step == Err(report),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).run() is None, old(effects).state() is Pending,
    ensures final(io).run() matches Some((cmd,lease,report)) && cmd == command && lease == scratch &&
        gated(report,callback,final(effects).state(),primary(r)),
        r matches Err((_,discarded)) ==> G::discarded(callback,discarded),
        final(effects).origin() == old(effects).origin(),
))]
/// Authorize the callback or return the original report, releasing the command before its lease.
pub(crate) fn gate<R: Runner, G: Resources<C, Scratch = R::Scratch, Error = R::Error>, C>(
    io: &mut R,
    effects: &mut G,
    command: R::Command,
    scratch: R::Scratch,
    callback: C,
    diagnose_launch: bool,
) -> GateResult<C, R::Error, G::Discarded> {
    let report = io.supervise(command, &scratch, diagnose_launch);
    finish_gate(effects, report, scratch, callback)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(effects).state() is Pending,
    ensures gated(report,callback,final(effects).state(),primary(r)),
        r matches Err((_,discarded)) ==> G::discarded(callback,discarded),
        final(effects).origin() == old(effects).origin(),
))]
pub(crate) fn finish_gate<G: Resources<C, Error = E>, C, E>(
    effects: &mut G,
    report: RunResult<E>,
    scratch: G::Scratch,
    callback: C,
) -> GateResult<C, E, G::Discarded> {
    proof_decl! { let ghost original = callback; }
    let zero = matches!(&report.outcome, CommandResult::Exited(WaitStatus(0)));
    let discarded = if matches!(
        &report.outcome,
        CommandResult::SetupFailed(_) | CommandResult::SupervisionFailed { .. }
    ) || (zero && report.restoration_error().is_some())
    {
        let discarded = effects.discard(callback);
        proof! { assert(effects.state() == before_scratch(report,original)); }
        effects.release_scratch(scratch);
        discarded
    } else {
        proof! { assert(effects.state() == before_scratch(report,original)); }
        effects.release_scratch(scratch);
        if zero {
            return Ok(callback);
        }
        effects.discard(callback)
    };
    Err((report, discarded))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).run() is None, old(effects).state() is Pending, old(exit).phase() is Ready, G::callable(callback),
    ensures final(io).run() matches Some((cmd,lease,outcome)) && cmd == command && lease == scratch && {
        completion::completed(outcome.result(),final(effects).state(),callback,final(exit).phase(),r)
    },
))]
pub(super) fn run<
    R: Runner,
    G: Completion<C, Scratch = R::Scratch, Error = R::Error>,
    I: ExitIo,
    C,
>(
    io: &mut R,
    effects: &mut G,
    exit: &mut I,
    command: R::Command,
    scratch: R::Scratch,
    callback: C,
) -> Result<i32, R::Error> {
    let report = io.supervise(command, &scratch, true);
    finish(effects, exit, report, scratch, callback)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(effects).state() is Pending, old(exit).phase() is Ready, G::callable(callback),
    ensures completion::completed(report.result(),final(effects).state(),callback,final(exit).phase(),r),
        completion::completed_exit(report.result(),old(exit),final(exit)),
        final(effects).origin() == old(effects).origin(),
))]
pub(super) fn finish<G: Completion<C, Error = E>, I: ExitIo, C, E>(
    effects: &mut G,
    exit: &mut I,
    report: RunResult<E>,
    scratch: G::Scratch,
    callback: C,
) -> Result<i32, E> {
    match finish_gate(effects, report, scratch, callback) {
        Ok(callback) => {
            proof! { assert(WaitStatus(0).cause() == super::child::Termination::Code(0)) by(compute_only); }
            effects.complete(callback)?;
            Ok(0)
        }
        Err((report, _)) => match report.project()? {
            Outcome::Exited(status) => Ok(completion::propagate(exit, status)),
            Outcome::LaunchFailed(_) => Ok(LAUNCH_FAILED),
        },
    }
}
