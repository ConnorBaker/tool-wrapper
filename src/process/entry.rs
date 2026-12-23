//! Dispatch the public wrapper entry point and map a returning adapter to Linux's exit byte.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use super::{
    arguments,
    command_words::{self, LauncherArgs},
    tool::Tool,
};
#[cfg(verus_keep_ghost)]
use crate::library_entry::{self as law, Error, invalid_name, missing_operand, os};
#[cfg(not(verus_keep_ghost))]
use std::convert::identity as os;
use std::{io, os::unix::ffi::OsStrExt, path::PathBuf};

#[cfg(not(verus_keep_ghost))]
pub(super) fn invalid_name() -> io::Error {
    io::Error::other("invalid installed wrapper name")
}

#[cfg(not(verus_keep_ghost))]
fn missing_operand() -> io::Error {
    io::Error::other("expected an absolute launcher path")
}

#[cfg(verus_keep_ghost)]
type StartupError = Error;
#[cfg(not(verus_keep_ghost))]
type StartupError = io::Error;

#[doc(hidden)]
#[derive(Clone, Copy)]
pub enum Invocation {
    Standalone(Option<&'static str>),
    Launcher,
}

impl Invocation {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures law::view_name(r) == law::explicit(self),))]
    fn name(self) -> Option<&'static [u8]> {
        match self {
            Self::Standalone(Some(name)) => Some(name.as_bytes()),
            _ => None,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures law::prepared(mode,final(observed)@,r),
))]
pub(super) fn prepare(
    mode: Invocation,
    #[cfg(verus_keep_ghost)] observed: &mut Ghost<law::Inputs>,
) -> (Option<PathBuf>, Result<Tool, StartupError>) {
    let (first, args) = arguments::capture();
    let launch = match mode {
        Invocation::Standalone(_) => {
            let path = executable();
            proof! { *observed = Ghost((first,args,law::Source::Standalone(path))); }
            let path = match path {
                Ok(path) => path,
                Err(error) => return (None, Err(os(error))),
            };
            LauncherArgs {
                path,
                options: Vec::new(),
                arguments: args,
            }
        }
        Invocation::Launcher => {
            let selected = command_words::launcher(args);
            proof! { *observed = Ghost((first,args,law::Source::Launcher(selected))); }
            let Some(launch) = selected else {
                return (None, Err(missing_operand()));
            };
            launch
        }
    };
    let tool = Tool::named(
        launch.path.as_path(),
        mode.name(),
        first,
        launch.options,
        launch.arguments,
    );
    let launcher = match mode {
        Invocation::Launcher => Some(launch.path),
        Invocation::Standalone(_) => None,
    };
    (launcher, tool.ok_or_else(invalid_name))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r@ == law::diagnostic_label(mode,*launcher),
))]
pub(super) fn label(mode: Invocation, launcher: &Option<PathBuf>) -> &[u8] {
    let basename = match launcher {
        Some(path) => crate::unix_path::file_name(path.as_path().as_os_str().as_bytes()),
        None => None,
    };
    match basename {
        Some(name) => name,
        None => mode.name().unwrap_or(b"tool"),
    }
}

proof_trait! {
    trait Report<E> {
        spec {
            spec fn ready(&self) -> bool;
            spec fn reported(&self, after:&Self, error:E) -> bool;
        }
        fn report(&mut self, error:E) -> (r:()) {
            requires old(self).ready(),
            ensures old(self).reported(final(self),error),
        }
    }
}

verus! {
    pub(super) open spec fn completed<I:Report<E>,E,A>(
        before:&I, after:&I, result:Result<A,E>, failure:A, output:A,
    ) -> bool {
        match result {
            Ok(value) => before == after && output == value,
            Err(error) => before.reported(after,error) && output == failure,
        }
    }

}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const STARTUP_FAILED: u8 = 1;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).ready(), tool matches Ok(t) ==> wrapper.requires((t,)),
    ensures completed(old(io),final(io),final(result)@,failure,r),
        match tool {
            Err(error) => final(result)@ == Err(error),
            Ok(t) => wrapper.ensures((t,),final(result)@),
        },
))]
pub(super) fn run<T, E, A, I: Report<E>>(
    io: &mut I,
    tool: Result<T, E>,
    wrapper: impl FnOnce(T) -> Result<A, E>,
    failure: A,
    #[cfg(verus_keep_ghost)] result: &mut Ghost<Result<A, E>>,
) -> A {
    let reply = match tool {
        Ok(tool) => wrapper(tool),
        Err(error) => Err(error),
    };
    proof! { *result = Ghost(reply); }
    match reply {
        Ok(value) => value,
        Err(error) => {
            io.report(error);
            failure
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(status =>
    requires old(io).ready(), tool matches Ok(t) ==> wrapper.requires((t,)),
    ensures match final(result)@ {
            Ok(code) => *final(io) == *old(io) && status == code as u8,
            Err(e) => old(io).reported(final(io),e) && status == 1,
        },
        match tool {
            Err(error) => final(result)@ == Err(error),
            Ok(t) => wrapper.ensures((t,),final(result)@),
        },
))]
pub(super) fn run_status<T, E, I: Report<E>>(
    io: &mut I,
    tool: Result<T, E>,
    wrapper: impl FnOnce(T) -> Result<i32, E>,
    #[cfg(verus_keep_ghost)] result: &mut Ghost<Result<i32, E>>,
) -> u8 {
    run(
        io,
        tool,
        wrapper,
        i32::from(STARTUP_FAILED),
        #[cfg(verus_keep_ghost)]
        result,
    ) as u8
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
