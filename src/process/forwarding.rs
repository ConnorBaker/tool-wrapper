//! Select the permitted signal recipient before crossing the system boundary.

use super::supervision::Target;
#[cfg(verus_keep_ghost)]
use crate::{
    native_forward::{Kernel, attempted, kill_process, kill_process_group},
    std_child, wake,
};
use rustix::process::{Pid, Signal};
#[cfg(not(verus_keep_ghost))]
use rustix::process::{kill_process, kill_process_group};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
    // Linux reserves 0 and -1 for sets other than the requested process group.
    pub(super) open spec fn address(pid: i32, target: Target) -> Option<i32> {
        match target {
            Target::Process => Some(pid),
            Target::Group => if pid > 1 { Some((-pid) as i32) } else { None },
        }
    }
}

/// A failed attempt leaves supervision running. Never turn group 1 into a broadcast.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires std_child::number(child) > 0, crate::native_delivery::watched().contains(signal),
    ensures wake::undisturbed(old(io),final(io)), wake::same_configuration(old(io),final(io)),
        match address(std_child::number(child),target) {
            Some(to) => attempted(final(io).chronology(),old(io).chronology(),to,signal),
            None => *final(io) == *old(io),
        },
))]
pub(super) fn send<#[cfg(verus_keep_ghost)] K: Kernel>(
    #[cfg(verus_keep_ghost)] io: &mut K,
    child: Pid,
    target: Target,
    signal: i32,
) {
    let Some(signal) = Signal::from_named_raw(signal) else {
        return;
    };
    let _ = match target {
        Target::Process => with_actor!(io, kill_process(child, signal)),
        Target::Group if child.as_raw_pid() > 1 => {
            with_actor!(io, kill_process_group(child, signal))
        }
        Target::Group => return,
    };
}
