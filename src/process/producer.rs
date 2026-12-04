//! Build a command for a prepared output and gate its editor on the producer's exact wait status.

use super::child::{Outcome, WaitStatus};
use super::completion::{self, Completion, ExitIo, LaunchDiagnostic, Resources};
use super::launch::Report;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(crate) type RunResult<E> = Report<WaitStatus, E>;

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
        type Diagnostic: LaunchDiagnostic<Error=Self::Error>;
        fn supervise(&mut self, command: Self::Command, scratch: &Self::Scratch) -> (r: (Self::Diagnostic, RunResult<Self::Error>)) {
            requires old(self).run() is None,
            ensures final(self).run() == Some((command, *scratch, r.1)),
        }
    }
}

/// An editor is authorized only by an exact zero wait word and successful restoration.
pub(crate) enum Step<C, E> {
    Ready(C),
    Returned(RunResult<E>),
}

verus! {
    pub(crate) open spec fn gated<C,E>(report:RunResult<E>, callback:C,
        state:completion::CompletionState<E>, step:Step<C,E>) -> bool {
        match report.result() {
            Err(_) => state is ReleasedOnError && step == Step::Returned(report),
            Ok(Outcome::Exited(WaitStatus(0))) => state is ScratchReleased && step == Step::Ready(callback),
            _ => state is Discarded && step == Step::Returned(report),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).run() is None, old(effects).state() is Pending,
    ensures final(io).run() matches Some((cmd,lease,report)) && cmd == command && lease == scratch &&
        gated(report,callback,final(effects).state(),r),
))]
pub(crate) fn gate<R: Runner, G: Resources<C, Scratch = R::Scratch, Error = R::Error>, C>(
    io: &mut R,
    effects: &mut G,
    command: R::Command,
    scratch: R::Scratch,
    callback: C,
) -> Step<C, R::Error> {
    // The command owns descriptor hooks. Drop it before releasing their scratch lease.
    let report = {
        let (_command, report) = io.supervise(command, &scratch);
        report
    };
    let zero = matches!(&report.outcome, Ok(Outcome::Exited(WaitStatus(0))));
    let admission = if report.outcome.is_err() || (zero && report.restoration_error().is_some()) {
        completion::Admission::Failed
    } else if zero {
        completion::Admission::Authorized
    } else {
        completion::Admission::Skipped
    };
    match completion::release(effects, scratch, callback, admission) {
        Some(callback) => Step::Ready(callback),
        None => Step::Returned(report),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).run() is None, old(effects).state() is Pending, old(exit).phase() is Ready,
    ensures final(io).run() matches Some((cmd,lease,outcome)) && cmd == command && lease == scratch && {
        &&& completion::completed(outcome.result(),final(effects).state(),final(exit).phase(),r)
        &&& final(effects).invocation() == if outcome.result() == Ok(Outcome::Exited(WaitStatus(0))) {
            Some(callback)
        } else { old(effects).invocation() }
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
    let (diagnostic, outcome) = io.supervise(command, &scratch);
    completion::finish(
        effects,
        exit,
        diagnostic,
        outcome.project(),
        scratch,
        callback,
    )
}
