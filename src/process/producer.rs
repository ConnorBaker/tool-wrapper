//! Build a command for a prepared output and gate its editor on the producer's exact wait status.

#[cfg(verus_keep_ghost)]
use super::child::Outcome;
use super::child::WaitStatus;
use super::completion::{self, Completion, ExitDirective, Resources};
use super::launch::{CommandResult, Report};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(crate) type RunResult<E> = Report<E>;
pub(crate) type GateResult<C, E, D> = Result<C, (RunResult<E>, D)>;

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires callback.requires(()),
    ensures callback.ensures((), result),
))]
pub(super) fn call_completion<E, C: FnOnce() -> Result<(), E>>(callback: C) -> Result<(), E> {
    callback()
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == Ok(()),))]
pub(super) fn no_completion<E>() -> Result<(), E> {
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(selected => ensures selected == if enabled { Some(name) } else { None },))]
pub(super) fn launch_diagnostic<T>(name: T, enabled: bool) -> Option<T> {
    if enabled { Some(name) } else { None }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires forall|at: A| retire.requires((at,command)),
        match (name,&report.outcome) {
            (Some(name), CommandResult::LaunchFailed(error)) => write.requires((actor,&command,name,error)),
            _ => true,
        },
    ensures retire.ensures((final(retiring)@,command),r.1),
        match (name,&report.outcome) {
            (Some(name), CommandResult::LaunchFailed(error)) => r.0 matches Some(receipt)
                && write.ensures((actor,&command,name,error),(final(retiring)@,receipt)),
            _ => r.0 is None && final(retiring)@ == actor,
        },
))]
pub(super) fn retire_command<A, C, N, E, W, R>(
    actor: A,
    command: C,
    name: Option<N>,
    report: &Report<E>,
    write: impl FnOnce(A, &C, N, &E) -> (A, W),
    retire: impl FnOnce(A, C) -> R,
    #[cfg(verus_keep_ghost)] retiring: &mut Ghost<A>,
) -> (Option<W>, R) {
    let (actor, written) = match (name, &report.outcome) {
        (Some(name), CommandResult::LaunchFailed(error)) => {
            let (actor, receipt) = write(actor, &command, name, error);
            (actor, Some(receipt))
        }
        _ => (actor, None),
    };
    proof! { *retiring = Ghost(actor); }
    (written, retire(actor, command))
}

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
    let zero = matches!(&report.outcome, CommandResult::Exited(WaitStatus(0)));
    let pending = if matches!(
        &report.outcome,
        CommandResult::SetupFailed(_) | CommandResult::SupervisionFailed { .. }
    ) || (zero && report.restoration_error().is_some())
    {
        Err(effects.discard(callback))
    } else {
        Ok(callback)
    };
    effects.release_scratch(scratch);
    match pending {
        Ok(callback) if zero => Ok(callback),
        Ok(callback) => Err((report, effects.discard(callback))),
        Err(discarded) => Err((report, discarded)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).run() is None, old(effects).state() is Pending, G::callable(callback),
    ensures final(io).run() matches Some((cmd,lease,outcome)) && cmd == command && lease == scratch &&
        finished(outcome.result(),final(effects).state(),callback,r),
))]
pub(super) fn run<R: Runner, G: Completion<C, Scratch = R::Scratch, Error = R::Error>, C>(
    io: &mut R,
    effects: &mut G,
    command: R::Command,
    scratch: R::Scratch,
    callback: C,
) -> Result<ExitDirective, R::Error> {
    let report = io.supervise(command, &scratch, true);
    finish(effects, report, scratch, callback)
}

verus! {
    pub(super) open spec fn finished<C,E>(
        primary:Result<Outcome<E>,E>, state:completion::CompletionState<C,E>, callback:C,
        result:Result<ExitDirective,E>,
    )->bool {
        use completion::CompletionState as State;
        match primary {
            Err(error) => state==State::ReleasedOnError(callback) && result==Err(error),
            Ok(Outcome::LaunchFailed(_)) => state==State::Discarded(callback)
                && result==Ok(ExitDirective::Code(super::entry::LAUNCH_FAILED)),
            Ok(Outcome::Exited(WaitStatus(0))) => state matches State::Completed(invoked,reply) && invoked==callback
                && result==match reply { Ok(())=>Ok(ExitDirective::Code(0)),Err(error)=>Err(error) },
            Ok(Outcome::Exited(status)) => state==State::Discarded(callback) && result==Ok(ExitDirective::Wait(status)),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(effects).state() is Pending, G::callable(callback),
    ensures final(effects).origin() == old(effects).origin(),
        finished(report.result(),final(effects).state(),callback,r),
))]
pub(super) fn finish<G: Completion<C, Error = E>, C, E>(
    effects: &mut G,
    report: RunResult<E>,
    scratch: G::Scratch,
    callback: C,
) -> Result<ExitDirective, E> {
    match finish_gate(effects, report, scratch, callback) {
        Ok(callback) => {
            effects.complete(callback)?;
            Ok(ExitDirective::Code(0))
        }
        Err((report, _)) => completion::directive(report, &mut (), |_, _| ()),
    }
}
