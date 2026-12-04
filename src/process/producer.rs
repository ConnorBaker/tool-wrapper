//! Build a command for a prepared output and gate its editor on the producer's exact wait status.

use super::child::{Outcome, WaitStatus};
use super::completion::{self, Completion, ExitIo, LaunchDiagnostic, Resources, Step};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(crate) type RunResult<E> = Result<Outcome<WaitStatus, E>, E>;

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

pub(crate) enum Error<E, F> {
    Run(E),
    Output(F),
}

/// The command runs before its callback can be recovered. A zero exit byte
/// from a nonzero wait word still takes the Returned branch.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).run() is None, old(effects).state() is Pending, old(exit).phase() is Ready,
    ensures final(io).run() matches Some((cmd,lease,outcome)) && cmd == command && lease == scratch &&
        completion::gated(outcome,callback,final(effects).state(),final(exit).phase(),r),
))]
pub(crate) fn gate<
    R: Runner,
    G: Resources<C, Scratch = R::Scratch, Error = R::Error>,
    I: ExitIo,
    C,
>(
    io: &mut R,
    effects: &mut G,
    exit: &mut I,
    command: R::Command,
    scratch: R::Scratch,
    callback: C,
) -> Result<Step<C>, R::Error> {
    let (diagnostic, outcome) = io.supervise(command, &scratch);
    completion::gate(effects, exit, diagnostic, outcome, scratch, callback)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).run() is None, old(effects).state() is Pending, old(exit).phase() is Ready,
    ensures final(io).run() matches Some((cmd,lease,outcome)) && cmd == command && lease == scratch && {
        &&& completion::completed(outcome,final(effects).state(),final(exit).phase(),r)
        &&& final(effects).invocation() == if outcome == Ok(Outcome::Exited(WaitStatus(0))) {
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
    completion::finish(effects, exit, diagnostic, outcome, scratch, callback)
}
