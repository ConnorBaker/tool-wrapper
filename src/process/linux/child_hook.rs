//! Linux parent-death registration and the supervised child's return to std.

#[cfg(not(verus_keep_ghost))]
use crate::process::{launch, signals};
#[cfg(verus_keep_ghost)]
use crate::{launch, linux_hook_abi as abi, signals, std_command};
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
    pub(super) open spec fn ready<S: signals::SignalIo,F: Fn() -> S>(
        sample: &F,
    ) -> bool {
        &&& (*sample).requires(())
        &&& forall|io:S| #[trigger] (*sample).ensures((),io) ==>
            io.signal_schedule() is Some
    }

    pub(super) open spec fn returned<S:signals::SignalIo<Error=io::Error>>(
        setup: &launch::ChildSetup<S::Mask,S::Child>, signals:&S, reply: io::Result<()>,
    ) -> bool {
        exists|parent:io::Result<Option<i32>>| #[trigger] abi::registered_parent(parent)
            && match launch::child_reply(setup,parent,signals) {
                Some(Ok(launch::ChildStep::Exec)) => reply == Ok(()),
                Some(Err(error)) => reply == Err(error),
                _ => false,
            }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures std_command::registered(old(command),final(command),std_command::callbacks(final(command)).last()),
        ready(&sample) ==> std_command::callback_ready(std_command::callbacks(final(command)).last()),
        forall|reply:io::Result<()>| #[trigger] std_command::callback_returned(std_command::callbacks(final(command)).last(),reply) ==>
            exists|io:S| #[trigger] returned(&setup,&io,reply),
))]
#[inline]
pub(super) unsafe fn install<S, F>(
    command: &mut Command,
    setup: launch::ChildSetup<S::Mask, S::Child>,
    sample: F,
) where
    S: signals::SignalIo<Error = io::Error>,
    S::Mask: Copy + Send + Sync + 'static,
    S::Child: Copy + Send + Sync + 'static,
    F: Fn() -> S + Send + Sync + 'static,
{
    let callback = verus_exec_expr! {
        move || -> (reply: io::Result<()>)
            requires (ready(&sample)),
            ensures (exists|io:S| #[trigger] returned(&setup,&io,reply)),
        {
            let mut signals = sample();
            let parent = registered_parent();
            let decision = launch::before_exec(parent, &mut signals, &setup);
            let reply = match decision {
                Err(error) => Err(error),
                Ok(launch::ChildStep::Exec) => Ok(()),
                // SAFETY: The child terminates without returning to std's exec path.
                Ok(launch::ChildStep::Exit(code)) => unsafe { libc::_exit(code) },
            };
            proof! { assert(returned(&setup, &signals, reply)); }
            reply
        }
    };
    // SAFETY: The caller supplies the ambient signal adapter's post-fork guarantee.
    unsafe {
        launch::register_hook(command, callback);
    }
}
