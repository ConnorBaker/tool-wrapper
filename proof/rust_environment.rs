//! Inherited envp is a raw vector of C strings, including duplicates.

use crate::command_runtime::Command;
use vstd::prelude::*;

#[verus_spec(address => ensures address == env_address,)]
pub(crate) fn install(env_address: usize) -> usize {
    include!(concat!(env!("MUSL_STARTUP"), "/environ.rs"))
}

#[verus_spec(address =>
    requires command.inherits(),
    ensures address == inherited,
)]
pub(crate) fn inherited_environment_address(command: &Command, inherited: usize) -> usize {
    let mut environ = inherited;
    // No array materialization occurs when the command capture returns None.
    // Specialize the unexecuted replacement pointer to the original address.
    let maybe_envp = match command.verify_inherited_setup() {
        Some(()) => unreachable!(),
        None => None::<usize>,
    };
    include!(concat!(env!("MUSL_STARTUP"), "/exec_environ.rs"));
    let envp = include!(concat!(env!("MUSL_STARTUP"), "/execvp_environ.rs"));
    include!(concat!(env!("MUSL_STARTUP"), "/execve_environ.rs"))
}
