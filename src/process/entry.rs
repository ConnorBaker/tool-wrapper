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
        spec {
            type Frame;
            spec fn ready(&self) -> bool;
            #[verifier::prophetic]
            spec fn callable(callback: C) -> bool;
            #[verifier::prophetic]
            spec fn called(callback: C, tool: Self::Tool, result: Result<i32,Self::Error>) -> bool;
            spec fn frame(&self) -> Self::Frame;
            spec fn events(&self) -> Seq<Event<Self::Launch, Self::Tool, C, Self::Error>>;
        }
        type Launch;
        type Tool;
        type Error;
        fn resolve(&mut self) -> (r: Result<Self::Launch, Self::Error>) {
            requires old(self).ready(), old(self).events().len() == 0,
            ensures final(self).ready(), final(self).frame() == old(self).frame(), final(self).events() == old(self).events().push(Event::Resolved(r)),
        }
        fn prepare(&mut self, launch: Self::Launch) -> (r: Result<Self::Tool, Self::Error>) {
            requires old(self).ready(), old(self).events().len() == 1, old(self).events().last() == Event::Resolved(Ok(launch)),
            ensures final(self).ready(), final(self).frame() == old(self).frame(), final(self).events() == old(self).events().push(Event::Prepared(launch, r)),
        }
        fn invoke(&mut self, callback: C, tool: Self::Tool) -> (r: Result<i32, Self::Error>) {
            requires old(self).ready(), Self::callable(callback), old(self).events().len() == 2, old(self).events().last() matches Event::Prepared(_, Ok(value)) && value == tool,
            ensures final(self).ready(), final(self).frame() == old(self).frame(), final(self).events() == old(self).events().push(Event::Called(tool, callback, r)),
                Self::called(callback,tool,r),
        }
        fn report(&mut self, error: Self::Error) -> (r: ()) {
            requires old(self).ready(),
                (old(self).events().len() == 1 && old(self).events().last() == Event::Resolved(Err(error)))
                || (old(self).events().len() == 2 && (old(self).events().last() matches Event::Prepared(_, Err(e)) && e == error))
                || (old(self).events().len() == 3 && (old(self).events().last() matches Event::Called(_, _, Err(e)) && e == error)),
            ensures final(self).ready(), final(self).frame() == old(self).frame(), final(self).events() == old(self).events().push(Event::Reported(error)),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(status =>
    requires old(io).ready(), old(io).events().len() == 0, I::callable(callback),
    ensures final(io).ready(), final(io).frame() == old(io).frame(), returned(final(io).events(), callback, status),
        final(io).events().len() > 2 ==> match final(io).events()[2] {
            Event::Called(tool,c,result) => I::called(c,tool,result),
            _ => true,
        },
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
    trait ExecFailure {
        spec {
            type Initial;
            spec fn initial(&self) -> Self::Initial;
            spec fn valid(&self) -> bool;
            spec fn events(&self) -> Seq<ExecEvent<Self::Error, Self::Command>>;
            spec fn diagnostic_name(&self) -> Seq<u8>;
        }
        type Error;
        type Command: Executable;

        fn release(&mut self, command: Self::Command) -> (program: Vec<u8>) {
            requires old(self).valid(), old(self).events().len() == 1,
                old(self).events().last() matches ExecEvent::Failed(_, _, cmd) && cmd == command,
            ensures final(self).valid(), final(self).initial() == old(self).initial(), program@ == command.program(), final(self).diagnostic_name() == old(self).diagnostic_name(),
                final(self).events() == old(self).events().push(ExecEvent::Released(command,program@)),
        }
        fn protect_diagnostic(&mut self) -> (protected: bool) {
            requires old(self).valid(), old(self).events().len() == 2, old(self).events().last() is Released,
            ensures final(self).valid(), final(self).initial() == old(self).initial(), final(self).diagnostic_name() == old(self).diagnostic_name(),
                final(self).events() == old(self).events().push(ExecEvent::ProtectedDiagnostic(protected)),
        }
        fn report(&mut self, program: Vec<u8>, error: Self::Error) -> (r: ()) {
            requires old(self).valid(), old(self).events().len() == 3, old(self).events().last() == ExecEvent::ProtectedDiagnostic(true),
            ensures final(self).valid(), final(self).diagnostic_name() == old(self).diagnostic_name(), final(self).initial() == old(self).initial(), final(self).events() == old(self).events().push(ExecEvent::Reported(old(self).diagnostic_name(),program@,error)),
        }
    }
}

proof_trait! {
    trait Exec: ExecFailure {
        spec {}
        // A successful exec replaces the calling process. This return is
        // the failure observation supplied by CommandExt::exec.
        fn exec(&mut self, command: &mut Self::Command) -> (error: Self::Error) {
            requires old(self).valid(), old(self).events().len() == 0,
            ensures final(self).valid(), final(self).initial() == old(self).initial(), final(command).program() == old(command).program(), final(self).diagnostic_name() == old(self).diagnostic_name(),
                final(self).events() == old(self).events().push(ExecEvent::Failed(error, *old(command), *final(command))),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(code =>
    requires old(io).valid(), old(io).events().len() == 0,
    ensures final(io).valid(), final(io).initial() == old(io).initial(), code == LAUNCH_FAILED, overlay_failure(final(io).events(), command, old(io).diagnostic_name()),
))]
pub(super) fn overlay<I: Exec>(io: &mut I, mut command: I::Command) -> i32 {
    let error = io.exec(&mut command);
    after_failure(io, command, error)
}

#[cfg_attr(verus_keep_ghost, verus_spec(code =>
    requires old(io).valid(), old(io).events().len() == 1,
        old(io).events()[0] matches ExecEvent::Failed(e, before, after)
            && e == error && after == command && before.program() == command.program(),
    ensures final(io).valid(), final(io).initial() == old(io).initial(), code == LAUNCH_FAILED,
        final(io).diagnostic_name() == old(io).diagnostic_name(),
        overlay_failure(final(io).events(), old(io).events()[0]->Failed_1, old(io).diagnostic_name()),
))]
pub(super) fn after_failure<I: ExecFailure>(
    io: &mut I,
    command: I::Command,
    error: I::Error,
) -> i32 {
    let program = io.release(command);
    if io.protect_diagnostic() {
        io.report(program, error);
    }
    LAUNCH_FAILED
}
