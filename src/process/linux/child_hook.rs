//! Linux parent-death registration and the supervised child's return to std.

#[cfg(verus_keep_ghost)]
use crate::{launch, linux_hook_abi as abi, signals};
#[cfg(not(verus_keep_ghost))]
use crate::process::{launch, signals};
use rustix::process::{getppid, set_parent_process_death_signal, Signal};
use std::io;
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

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(signals).phase() == signals::Phase::Ready(setup.saved().1,setup.saved().2),
    ensures ({
        use crate::launch::ParentDeath as _;
        exists|death:ParentDeath| #[trigger] launch::observed_parent(&death)
            && match launch::child_reply(setup,death.phase(),final(signals).phase()) {
                Some(Ok(launch::ChildStep::Exec)) => r == Ok(()),
                Some(Err(error)) => r == Err(error),
                _ => false,
            }
    }),
))]
pub(super) fn run<S: signals::SignalIo<Error = io::Error>>(
    signals: &mut S,
    setup: &launch::ChildSetup<S::Mask, S::Child>,
) -> io::Result<()> {
    let mut death = ParentDeath {
        #[cfg(verus_keep_ghost)]
        phase: verus_exec_expr!(Ghost(launch::ChildPhase::BeforeRegistration)),
    };
    let decision = launch::before_exec(&mut death, signals, setup);
    proof! { assert(launch::observed_parent(&death)); }
    match decision {
        Err(error) => Err(error),
        Ok(launch::ChildStep::Exec) => Ok(()),
        // SAFETY: The child terminates without returning to std's exec path.
        Ok(launch::ChildStep::Exit(code)) => unsafe { libc::_exit(code) },
    }
}
