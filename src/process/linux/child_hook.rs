//! Linux parent-death registration and the supervised child's return to std.

#[cfg(not(verus_keep_ghost))]
use crate::process::launch;
#[cfg(verus_keep_ghost)]
use crate::{
    launch, linux_hook_abi as abi, native_signals::LinuxSignalIo, raw_sigaction::Kernel,
    std_command,
};
use rustix::process::{Signal, getppid, set_parent_process_death_signal};
use std::{io, process::Command};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Only a successful registration permits the namespace-relative query.
// The caller must compare this sample before either restoration.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures abi::registered_parent(r),))]
pub(crate) fn registered_parent() -> io::Result<Option<i32>> {
    let raw = set_parent_process_death_signal(Some(Signal::KILL));
    if let Err(error) = raw {
        let error = io::Error::from(error);
        proof! { assert(abi::reported(raw,Err(error))); }
        return Err(error);
    }
    proof! { assert(abi::reported(raw,Ok(()))); }
    Ok(getppid().map(
        #[cfg_attr(verus_keep_ghost, verus_spec(raw: i32 => ensures raw == crate::std_child::number(pid),))]
        |pid| pid.as_raw_pid(),
    ))
}

verus! {
    // A dispatch supplies a fresh view of the child's signal state. The saved
    // pair names the restoration targets, independently of the live values.
    #[verifier::prophetic]
    pub(super) open spec fn ready<S:Kernel,const MUSL:bool,F: Fn()->LinuxSignalIo<S,MUSL>>(
        sample: &F,
    ) -> bool {
        &&& (*sample).requires(())
        &&& forall|io:LinuxSignalIo<S,MUSL>| #[trigger] (*sample).ensures((),io) ==>
            io.native is Some
    }

    pub(super) open spec fn returned_step(reply:io::Result<()>) -> io::Result<launch::ChildStep> {
        match reply { Err(e) => Err(e), Ok(()) => Ok(launch::ChildStep::Exec) }
    }

    pub(super) open spec fn returned<S:Kernel,const MUSL:bool>(
        setup: &launch::ChildSetup, signals:&LinuxSignalIo<S,MUSL>, reply: io::Result<()>,
    ) -> bool {
        exists|parent:io::Result<Option<i32>>,before:LinuxSignalIo<S,MUSL>|
            #[trigger] launch::child_decision(setup,parent,&before,signals,returned_step(reply)) && before.native is Some
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures std_command::registered(old(command),final(command),std_command::callbacks(final(command)).last()),
        ready(&sample) ==> std_command::callback_ready(std_command::callbacks(final(command)).last()),
        forall|reply:io::Result<()>| #[trigger] std_command::callback_returned(std_command::callbacks(final(command)).last(),reply) ==>
            exists|io:LinuxSignalIo<S,MUSL>| #[trigger] returned(&setup,&io,reply),
))]
#[inline]
pub(crate) fn install<
    #[cfg(verus_keep_ghost)] S: Kernel,
    #[cfg(verus_keep_ghost)] const MUSL: bool,
    #[cfg(verus_keep_ghost)] F: Fn() -> LinuxSignalIo<S, MUSL> + Send + Sync + 'static,
>(
    command: &mut Command,
    setup: launch::ChildSetup,
    #[cfg(verus_keep_ghost)] sample: F,
) {
    let callback = verus_exec_expr! {
        move || -> (reply: io::Result<()>)
            requires (ready(&sample)),
            ensures (exists|io:LinuxSignalIo<S,MUSL>| #[trigger] returned(&setup,&io,reply)),
        {
            #[cfg(verus_keep_ghost)]
            let mut signals = sample();
            proof_decl! { let ghost live = signals; }
            let parent = registered_parent();
            let decision = launch::before_exec(parent, #[cfg(verus_keep_ghost)] &mut signals, &setup);
            let reply = match decision {
                Err(error) => Err(error),
                Ok(launch::ChildStep::Exec) => Ok(()),
                // SAFETY: The child terminates without returning to std's exec path.
                Ok(launch::ChildStep::Exit(code)) => unsafe { libc::_exit(code) },
            };
            proof! {
                assert(live.native is Some);
                assert(launch::child_decision(&setup,parent,&live,&signals,returned_step(reply)));
                assert(returned(&setup,&signals,reply));
            }
            reply
        }
    };
    // SAFETY: The hook owns the saved pair. After fork it only registers
    // parent death, queries getppid, restores signals or calls _exit.
    unsafe {
        launch::register_hook(command, callback);
    }
}
