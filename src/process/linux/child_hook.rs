//! Linux parent-death registration and the supervised child's return to std.

#[cfg(not(verus_keep_ghost))]
use crate::process::{launch, signals};
#[cfg(verus_keep_ghost)]
use crate::{launch, linux_hook_abi as abi, signals, std_command};
use rustix::process::{Signal, getppid, set_parent_process_death_signal};
use std::{io, process::Command};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct ParentDeath {
    #[cfg(verus_keep_ghost)]
    phase: Ghost<launch::ChildPhase<io::Error>>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl launch::ParentDeath for ParentDeath {
    #[cfg(verus_keep_ghost)]
    verus_trait_impl! {
        closed spec fn phase(&self) -> launch::ChildPhase<io::Error> { self.phase@ }
        open spec fn armed(reply: io::Result<()>) -> bool {
            abi::kill_reply(reply)
        }
        open spec fn sampled(pid: Option<i32>) -> bool {
            match pid {
                Some(pid) => pid > 0 && abi::ppid_at_query(pid),
                None => abi::ppid_at_query(0),
            }
        }
    }

    type Error = io::Error;

    fn arm_kill(&mut self) -> io::Result<()> {
        let raw = set_parent_process_death_signal(Some(Signal::KILL));
        let reply = match raw {
            Ok(()) => Ok(()),
            Err(error) => Err(io::Error::from(error)),
        };
        proof! {
            self.phase = Ghost(launch::ChildPhase::Registered(reply));
            assert(abi::reported(raw,reply));
        }
        reply
    }

    fn parent(&mut self) -> Option<i32> {
        let pid = getppid().map(
            #[cfg_attr(verus_keep_ghost, verus_spec(raw: i32 => ensures raw == crate::std_child::number(pid),))]
            |pid| pid.as_raw_pid(),
        );
        proof! { self.phase = Ghost(launch::ChildPhase::Rechecked(pid)); }
        pid
    }
}

verus! {
    // A dispatch supplies a fresh view of the child's signal state. The saved
    // pair names the restoration targets, independently of the live values.
    #[verifier::prophetic]
    pub(super) open spec fn ready<S: signals::SignalIo,F: Fn() -> S>(
        sample: &F, setup: &launch::ChildSetup<S::Mask,S::Child>,
    ) -> bool {
        &&& (*sample).requires(())
        &&& forall|io:S| #[trigger] (*sample).ensures((),io) ==>
            io.phase() == signals::Phase::Ready(setup.saved().1,setup.saved().2)
    }

    pub(super) open spec fn returned<M,A>(
        setup: &launch::ChildSetup<M,A>, phase: signals::Phase<M,A,io::Error>, reply: io::Result<()>,
    ) -> bool {
        use crate::launch::ParentDeath as _;
        exists|death:ParentDeath| #[trigger] launch::observed_parent(&death)
            && match launch::child_reply(setup,death.phase(),phase) {
                Some(Ok(launch::ChildStep::Exec)) => reply == Ok(()),
                Some(Err(error)) => reply == Err(error),
                _ => false,
            }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures std_command::registered(old(command),final(command),std_command::callbacks(final(command)).last()),
        ready(&sample,&setup) ==> std_command::callback_ready(std_command::callbacks(final(command)).last()),
        forall|reply:io::Result<()>| #[trigger] std_command::callback_returned(std_command::callbacks(final(command)).last(),reply) ==>
            exists|phase:signals::Phase<S::Mask,S::Child,io::Error>| #[trigger] returned(&setup,phase,reply),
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
            requires (ready(&sample,&setup)),
            ensures (exists|phase:signals::Phase<S::Mask,S::Child,io::Error>| #[trigger] returned(&setup,phase,reply)),
        {
            let mut signals = sample();
            let mut death = ParentDeath {
                #[cfg(verus_keep_ghost)]
                phase: verus_exec_expr!(Ghost(launch::ChildPhase::BeforeRegistration)),
            };
            let decision = launch::before_exec(&mut death, &mut signals, &setup);
            proof! { assert(launch::observed_parent(&death)); }
            let reply = match decision {
                Err(error) => Err(error),
                Ok(launch::ChildStep::Exec) => Ok(()),
                // SAFETY: The child terminates without returning to std's exec path.
                Ok(launch::ChildStep::Exit(code)) => unsafe { libc::_exit(code) },
            };
            proof! { assert(returned(&setup, signals.phase(), reply)); }
            reply
        }
    };
    // SAFETY: The caller supplies the ambient signal adapter's post-fork guarantee.
    unsafe {
        launch::register_hook(command, callback);
    }
}
