//! Dispatch the public wrapper entry point and map a returning adapter to Linux's exit byte.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
    pub(super) enum Event<L, T, C, E, A = i32> {
        Resolved(Result<L, E>),
        Prepared(L, Result<T, E>),
        Called(T, C, Result<A, E>),
        Reported(E),
    }

    pub(super) open spec fn dispatched<L,T,C,E,A>(events: Seq<Event<L,T,C,E,A>>, used: int, result: Result<A,E>, outcome: Result<A,u8>) -> bool {
        match result {
            Ok(value) => events.len() == used && outcome == Ok(value),
            Err(error) => events.len() == used + 1 && events[used] == Event::Reported(error) && outcome == Err(1),
        }
    }

    pub(super) open spec fn selected<L, T, C, E, A>(
        events: Seq<Event<L, T, C, E, A>>, callback: C, outcome: Result<A,u8>,
    ) -> bool {
        &&& events.len() >= 2
        &&& events[0] matches Event::Resolved(resolved) && match resolved {
            Err(error) => dispatched(events, 1, Err(error), outcome),
            Ok(launch) => events[1] matches Event::Prepared(input, prepared) && input == launch && match prepared {
                Err(error) => dispatched(events, 2, Err(error), outcome),
                Ok(tool) => events.len() >= 3 && (events[2] matches Event::Called(input, used, result)
                    && input == tool && used == callback && dispatched(events, 3, result, outcome)),
            },
        }
    }

    pub(super) open spec fn byte(outcome: Result<i32,u8>) -> u8 {
        match outcome { Ok(code) => code as u8, Err(code) => code }
    }

    pub(super) open spec fn returned<L,T,C,E>(events: Seq<Event<L,T,C,E>>, callback: C, status: u8) -> bool {
        exists|outcome:Result<i32,u8>| #![trigger selected(events,callback,outcome)]
            selected(events,callback,outcome) && status == byte(outcome)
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
            spec fn called(callback: C, tool: Self::Tool, result: Result<Self::Complete,Self::Error>) -> bool;
            spec fn frame(&self) -> Self::Frame;
            spec fn events(&self) -> Seq<Event<Self::Launch, Self::Tool, C, Self::Error, Self::Complete>>;
        }
        type Launch;
        type Tool;
        type Error;
        type Complete;
        fn resolve(&mut self) -> (r: Result<Self::Launch, Self::Error>) {
            requires old(self).ready(), old(self).events().len() == 0,
            ensures final(self).ready(), final(self).frame() == old(self).frame(), final(self).events() == old(self).events().push(Event::Resolved(r)),
        }
        fn prepare(&mut self, launch: Self::Launch) -> (r: Result<Self::Tool, Self::Error>) {
            requires old(self).ready(), old(self).events().len() == 1, old(self).events().last() == Event::Resolved(Ok(launch)),
            ensures final(self).ready(), final(self).frame() == old(self).frame(), final(self).events() == old(self).events().push(Event::Prepared(launch, r)),
        }
        fn invoke(&mut self, callback: C, tool: Self::Tool) -> (r: Result<Self::Complete, Self::Error>) {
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

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).ready(), old(io).events().len() == 0, I::callable(callback),
    ensures final(io).ready(), final(io).frame() == old(io).frame(),
        selected(final(io).events(), callback, r),
        final(io).events().len() > 2 ==> match final(io).events()[2] {
            Event::Called(tool,c,result) => I::called(c,tool,result),
            _ => true,
        },
))]
#[inline]
pub(super) fn run<C, I: Startup<C>>(io: &mut I, callback: C) -> Result<I::Complete, u8> {
    let result = match io.resolve() {
        Ok(launch) => match io.prepare(launch) {
            Ok(tool) => io.invoke(callback, tool),
            Err(error) => Err(error),
        },
        Err(error) => Err(error),
    };
    match result {
        Ok(value) => Ok(value),
        Err(error) => {
            io.report(error);
            Err(1)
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
pub(super) fn run_status<C, I: Startup<C, Complete = i32>>(io: &mut I, callback: C) -> u8 {
    match run(io, callback) {
        Ok(value) => value as u8,
        Err(code) => code,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const LAUNCH_FAILED: i32 = 127;

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures crate::startup_path::witnessed(r),
))]
pub(super) fn executable() -> std::io::Result<std::path::PathBuf> {
    let path = "/proc/self/exe";
    proof! { crate::startup_path::procfs_spelling(path); }
    std::fs::read_link(path)
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(error =>
    ensures crate::std_command::exec_returned(old(command),final(command),&error),
))]
pub(super) fn unix_exec(command: &mut std::process::Command) -> std::io::Error {
    std::os::unix::process::CommandExt::exec(command)
}
