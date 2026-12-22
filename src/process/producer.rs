//! Supervise a producer and decide whether its output can be used.

#[cfg(verus_keep_ghost)]
use super::child::Outcome;
use super::child::WaitStatus;
use super::completion::{self, ExitDirective};
use super::launch::CommandResult;
pub(crate) use super::launch::Report;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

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

// Only an ordinary zero exit and a restored caller authorize editing.
// On refusal the caller still owns its editor, output and complete report.
verus! {
    impl<E> Report<E> {
        pub(crate) open spec fn authorized(self) -> bool {
            self.outcome == CommandResult::Exited(WaitStatus(0)) && self.restoration.first() is Ok
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<E> Report<E> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == self.authorized(), r == (self.result() == Ok(Outcome::Exited(WaitStatus(0)))),
    ))]
    pub(crate) fn authorizes_edit(&self) -> bool {
        matches!(self.outcome, CommandResult::Exited(WaitStatus(0)))
            && self.restoration.error().is_none()
    }
}

verus! {
    pub(super) open spec fn finished<C,E>(
        primary:Result<Outcome<E>,E>, state:completion::CompletionState<C,E>, callback:C,
        result:Result<ExitDirective,E>,
    )->bool {
        use completion::CompletionState as State;
        match primary {
            Ok(Outcome::Exited(WaitStatus(0))) => state matches State::Completed(invoked,reply)
                && invoked == callback && result == match reply {
                    Ok(()) => Ok(ExitDirective::Code(0)), Err(error) => Err(error),
                },
            _ => state == State::Discarded(callback) && result == completion::directive_result(primary),
        }
    }
}

// Both callback continuations take the value returned by releasing scratch.
// At the CLI this is (). The verification instantiation threads the caller's
// process state through the same three calls.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires release.requires((scratch,)),
        forall|ready:A| #[trigger] release.ensures((scratch,),ready) ==>
            if report.authorized() { invoke.requires((ready,callback)) }
            else { discard.requires((ready,callback)) },
    ensures exists|ready:A| #[trigger] release.ensures((scratch,),ready) &&
        if report.authorized() {
            exists|done:(B,Result<(),E>)| #[trigger] invoke.ensures((ready,callback),done) && done.0 == r.0
                && finished(report.result(),completion::CompletionState::Completed(callback,done.1),callback,r.1)
        } else {
            discard.ensures((ready,callback),r.0)
                && finished(report.result(),completion::CompletionState::Discarded(callback),callback,r.1)
        },
))]
pub(super) fn finish<S, C, A, B, E>(
    report: Report<E>,
    scratch: S,
    callback: C,
    release: impl FnOnce(S) -> A,
    discard: impl FnOnce(A, C) -> B,
    invoke: impl FnOnce(A, C) -> (B, Result<(), E>),
) -> (B, Result<ExitDirective, E>) {
    let ready = release(scratch);
    if report.authorizes_edit() {
        let (done, reply) = invoke(ready, callback);
        let directive = match reply {
            Ok(()) => Ok(ExitDirective::Code(0)),
            Err(error) => Err(error),
        };
        proof! {
            assert(invoke.ensures((ready,callback),(done,reply)));
            assert(finished(report.result(),completion::CompletionState::Completed(callback,reply),callback,directive));
        }
        (done, directive)
    } else {
        let done = discard(ready, callback);
        let directive = completion::directive(report, &mut (), |_, _| ());
        proof! { assert(finished(report.result(),completion::CompletionState::Discarded(callback),callback,directive)); }
        (done, directive)
    }
}
