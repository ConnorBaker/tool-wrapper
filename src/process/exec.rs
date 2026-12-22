//! A returning exec leaves a command to release and a diagnostic to attempt.

use super::entry::LAUNCH_FAILED;
#[cfg(not(verus_keep_ghost))]
use super::invocation::ignore_sigpipe;
#[cfg(not(verus_keep_ghost))]
use crate::diagnostic;
#[cfg(verus_keep_ghost)]
use crate::{
    diagnostic_exit::WriteResult,
    native_diagnostic as diag,
    native_invocation::ignore_sigpipe,
    native_pipes::Command,
    public_exec::{self, Kernel, drop_command as drop, launch_failed},
    std_os_str::{os_bytes, os_owned_bytes},
};
use std::ffi::OsStr;
#[cfg(not(verus_keep_ghost))]
use std::{io as Platform, process::Command};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
pub(super) fn launch_failed(name: &OsStr, program: &OsStr, error: &Platform::Error) {
    diagnostic::stderr(diagnostic::Line::Exec(name, program, error));
}

#[cfg_attr(verus_keep_ghost, verus_spec(code =>
    requires public_exec::usable(old(io)),
    ensures code == 127, public_exec::reported(old(io),final(io),command,os_bytes(name),error,final(observed)@),
))]
pub(super) fn after_failure<#[cfg(verus_keep_ghost)] Platform: Kernel>(
    #[cfg(verus_keep_ghost)] io: &mut Platform,
    #[cfg(verus_keep_ghost)] observed: &mut Ghost<(Platform, Option<WriteResult>)>,
    name: &OsStr,
    command: Command,
    error: Platform::Error,
) -> i32 {
    let program = command.get_program().to_owned();
    proof! { assert(os_owned_bytes(&program) == command.line.program()); }
    with_actor!(io, drop(command));
    proof_decl! { let ghost retired = *io; }
    proof! { *observed = Ghost((retired,None)); }
    // Exec can reset SIGPIPE. Protect the write to a disconnected stderr.
    if with_actor!(io, ignore_sigpipe()).is_ok() {
        proof_decl! { let ghost guarded = *io; }
        #[allow(
            clippy::let_unit_value,
            reason = "Only the verifier retains the diagnostic receipt."
        )]
        let _receipt = with_actor!(io, launch_failed(name, program.as_os_str(), &error));
        proof! {
            assert(_receipt.1@ == (os_bytes(name),command.line.program(),error));
            diag::through_guard(&retired,&guarded,io,
                public_exec::text::<Platform,_>(os_bytes(name),command.line.program(),error),_receipt.0);
            *observed = Ghost((retired,Some(_receipt.0)));
        }
    }
    LAUNCH_FAILED
}
