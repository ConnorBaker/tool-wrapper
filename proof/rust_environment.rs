//! Inherited envp is a raw vector of C strings, including duplicates.

use super::Environment;
use crate::command_runtime::Command;
use crate::musl_startup::{WORD, libc_setup::environment_addresses};
use vstd::prelude::*;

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

#[verus_spec(address =>
    requires command.inherits(), stopped@ < slots@.len(), slots@[stopped@ as int] == 0,
        forall|i: int| 0 <= i < stopped@ ==> #[trigger] slots@[i] != 0,
        envp + (stopped@ as int + 1) * WORD <= usize::MAX,
        initial@.0 == envp, at_exec@ == initial@, initial@.1.len() == stopped@,
    ensures address == envp, address == at_exec@.0, at_exec@.1 == initial@.1,
)]
pub(crate) fn original_environment(
    command: &Command,
    envp: usize,
    slots: &[usize],
    stopped: Ghost<usize>,
    initial: Ghost<Environment>,
    at_exec: Ghost<Environment>,
) -> usize {
    let (environ, _) = environment_addresses(envp, slots, stopped);
    inherited_environment_address(command, environ)
}
