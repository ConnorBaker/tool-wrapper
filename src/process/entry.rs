//! Dispatch the public wrapper entry point and map a returning adapter to Linux's exit byte.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
    pub(super) enum Event<L, T, C, E> {
        Resolved(Result<L, E>),
        Prepared(L, Result<T, E>),
        Called(T, C, Result<i32, E>),
        Reported(E),
    }

    pub(super) open spec fn exit_after<L,T,C,E>(events: Seq<Event<L,T,C,E>>, used: int, result: Result<i32,E>, status: u8) -> bool {
        match result {
            Ok(code) => events.len() == used && status == code as u8,
            Err(error) => events.len() == used + 1 && events[used] == Event::Reported(error) && status == 1,
        }
    }

    pub(super) open spec fn returned<L, T, C, E>(
        events: Seq<Event<L, T, C, E>>, callback: C, status: u8,
    ) -> bool {
        &&& events.len() >= 2
        &&& events[0] matches Event::Resolved(resolved) && match resolved {
            Err(error) => exit_after(events, 1, Err(error), status),
            Ok(launch) => events[1] matches Event::Prepared(input, prepared) && input == launch && match prepared {
                Err(error) => exit_after(events, 2, Err(error), status),
                Ok(tool) => events.len() >= 3 && (events[2] matches Event::Called(input, used, result)
                    && input == tool && used == callback && exit_after(events, 3, result, status)),
            },
        }
    }
}

proof_trait! {
    trait Startup<C> {
        spec { spec fn events(&self) -> Seq<Event<Self::Launch, Self::Tool, C, Self::Error>>; }
        type Launch;
        type Tool;
        type Error;
        fn resolve(&mut self) -> (r: Result<Self::Launch, Self::Error>) {
            ensures final(self).events() == old(self).events().push(Event::Resolved(r)),
        }
        fn prepare(&mut self, launch: Self::Launch) -> (r: Result<Self::Tool, Self::Error>) {
            requires old(self).events().last() == Event::Resolved(Ok(launch)),
            ensures final(self).events() == old(self).events().push(Event::Prepared(launch, r)),
        }
        fn invoke(&mut self, callback: C, tool: Self::Tool) -> (r: Result<i32, Self::Error>) {
            requires old(self).events().last() matches Event::Prepared(_, Ok(value)) && value == tool,
            ensures final(self).events() == old(self).events().push(Event::Called(tool, callback, r)),
        }
        fn report(&mut self, error: Self::Error) -> (r: ()) {
            ensures final(self).events() == old(self).events().push(Event::Reported(error)),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(status =>
    requires old(io).events().len() == 0,
    ensures returned(final(io).events(), callback, status),
))]
pub(super) fn run<C, I: Startup<C>>(io: &mut I, callback: C) -> u8 {
    let result = match io.resolve() {
        Ok(launch) => match io.prepare(launch) {
            Ok(tool) => io.invoke(callback, tool),
            Err(error) => Err(error),
        },
        Err(error) => Err(error),
    };
    match result {
        // Linux exposes the low eight bits of a normal exit status.
        Ok(code) => code as u8,
        Err(error) => {
            io.report(error);
            1
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const LAUNCH_FAILED: i32 = 127;

verus! {
    pub(super) enum ExecEvent<E, C> {
        Failed(E, C, C),
        Released(C, Seq<u8>),
        ProtectedDiagnostic(bool),
        Reported(Seq<u8>, Seq<u8>, E),
    }

    pub(super) open spec fn overlay_failure<E,C: Executable>(events: Seq<ExecEvent<E,C>>, command: C, name: Seq<u8>) -> bool {
        &&& events.len() >= 3
        &&& events[0] matches ExecEvent::Failed(error, before, after) && {
            &&& before == command
            &&& events[1] == ExecEvent::Released(after, command.program())
            &&& match events[2] {
                ExecEvent::ProtectedDiagnostic(true) => events.len() == 4 && events[3] == ExecEvent::Reported(name, command.program(), error),
                ExecEvent::ProtectedDiagnostic(false) => events.len() == 3,
                _ => false,
            }
        }
    }
}

proof_trait! {
    trait Executable: Sized {
        spec { spec fn program(&self) -> Seq<u8>; }
    }
}

proof_trait! {
    trait Exec {
        spec {
            spec fn events(&self) -> Seq<ExecEvent<Self::Error, Self::Command>>;
            spec fn diagnostic_name(&self) -> Seq<u8>;
        }
        type Error;
        type Command: Executable;

        // A successful exec replaces the calling process. This return is
        // the failure observation supplied by CommandExt::exec.
        fn exec(&mut self, command: &mut Self::Command) -> (error: Self::Error) {
            ensures final(command).program() == old(command).program(), final(self).diagnostic_name() == old(self).diagnostic_name(),
                final(self).events() == old(self).events().push(ExecEvent::Failed(error, *old(command), *final(command))),
        }
        fn release(&mut self, command: Self::Command) -> (program: Vec<u8>) {
            requires old(self).events().last() matches ExecEvent::Failed(_, _, cmd) && cmd == command,
            ensures program@ == command.program(), final(self).diagnostic_name() == old(self).diagnostic_name(),
                final(self).events() == old(self).events().push(ExecEvent::Released(command,program@)),
        }
        fn protect_diagnostic(&mut self) -> (protected: bool) {
            requires old(self).events().last() is Released,
            ensures final(self).diagnostic_name() == old(self).diagnostic_name(),
                final(self).events() == old(self).events().push(ExecEvent::ProtectedDiagnostic(protected)),
        }
        fn report(&mut self, program: Vec<u8>, error: Self::Error) -> (r: ()) {
            requires old(self).events().last() == ExecEvent::ProtectedDiagnostic(true),
            ensures final(self).events() == old(self).events().push(ExecEvent::Reported(old(self).diagnostic_name(),program@,error)),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(code =>
    requires old(io).events().len() == 0,
    ensures code == LAUNCH_FAILED, overlay_failure(final(io).events(), command, old(io).diagnostic_name()),
))]
pub(super) fn overlay<I: Exec>(io: &mut I, mut command: I::Command) -> i32 {
    let error = io.exec(&mut command);
    let program = io.release(command);
    if io.protect_diagnostic() {
        io.report(program, error);
    }
    LAUNCH_FAILED
}

#[cfg(verus_keep_ghost)]
use super::{
    child::{Child, Outcome, Termination, WaitStatus, decoded},
    completion::{CompletionState, ExitPhase, completed},
};

verus! {
    // Compose the decoder, returning completion protocol and actual wrapper entry.
    // An adapter is free to choose a different status; here it returns the result
    // of the supervised producer unchanged.
    pub(super) proof fn supervised_exit_byte<L,T,C,E>(
        events: Seq<Event<L,T,C,E>>, callback: C, byte: u8, raw: i32,
        outcome: Result<Outcome<WaitStatus,E>,E>,
        state: CompletionState<E>, phase: ExitPhase, result: Result<i32,E>,
    )
        requires
            returned(events, callback, byte), 3 <= events.len(),
            events[2] matches Event::Called(_, _, forwarded) && forwarded == result,
            outcome matches Ok(Outcome::Exited(status)) ==>
                decoded(raw) == Some(Child::Exited(status)),
            completed(outcome, state, phase, result),
        ensures
            match outcome {
                Err(_) => byte == 1 && state is ReleasedOnError && phase is Ready,
                Ok(Outcome::LaunchFailed(_)) => byte == 127 && state is Discarded && phase is Ready,
                Ok(Outcome::Exited(_)) => {
                    let status = WaitStatus(raw);
                    &&& if raw == 0 { state is Completed } else { state is Discarded }
                    &&& match state {
                        CompletionState::Completed(Err(_)) => byte == 1 && phase is Ready,
                        _ => match status.cause() {
                            Termination::Code(c) => byte == c && phase is Ready,
                            Termination::Signal(s) => byte == (128 + s) as u8 &&
                                phase == ExitPhase::Raised(s),
                            Termination::Other => false,
                        },
                    }
                },
            },
    {}
}
