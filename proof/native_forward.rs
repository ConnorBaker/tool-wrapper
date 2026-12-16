//! Interpret the shared forwarding law through Rustix’s Linux kill contract.

use crate::forwarding::{self, Sender};
use crate::supervision::Target;
use crate::wake::{self, Observation, Scheduled, Timeline};
use vstd::prelude::*;

#[cfg(target_arch = "aarch64")]
pub(super) const KILL: u32 = 129;
#[cfg(target_arch = "x86_64")]
pub(super) const KILL: u32 = 62;

pub(super) use crate::forwarding::address;

verus! {
    pub(super) struct Kill {
        pub(super) number: u32,
        pub(super) address: i32,
        pub(super) signal: i32,
        pub(super) raw: i64,
    }

    pub(super) open spec fn valid_reply(raw: i64) -> bool { -4095 <= raw <= 0 }

    pub(super) closed spec fn reply(raw: i64) -> Result<(), i32> {
        if raw == 0 { Ok(()) } else { Err((-raw) as i32) }
    }

    pub(super) open spec fn attempted(log: Seq<Observation>, prior: Seq<Observation>, pid: i32, signal: i32) -> bool {
        &&& log.len() == prior.len() + 1
        &&& log.drop_last() == prior
        &&& log.last() matches Observation::Kill(call)
        &&& call.number == KILL && call.address == pid && call.signal == signal
        &&& valid_reply(call.raw)
    }

    // Rustix sends one kill to a positive PID or a group address below -1.
    // It reports the same errno and does not retry or issue another request.
    pub(super) trait Kernel: Timeline {
        fn kill(&mut self, pid: i32, signal: i32) -> (r: Result<(), i32>)
            requires pid != 0 && pid != -1,
            ensures wake::undisturbed(old(self),final(self)), wake::same_configuration(old(self),final(self)),
                attempted(final(self).chronology(),old(self).chronology(),pid,signal),
                r == reply(final(self).chronology().last()->Kill_0.raw);
    }

    impl<I: Kernel> Sender for I {
        type Pid = i32;
        type Signal = i32;

        closed spec fn pid(child: i32) -> i32 { child }

        closed spec fn attempted(before: &Self, after: &Self, address: i32, signal: i32) -> bool {
            wake::undisturbed(before,after) && wake::same_configuration(before,after)
                && attempted(after.chronology(),before.chronology(),address,signal)
        }

        fn raw_pid(child: i32) -> i32 { child }

        fn process(&mut self, child: i32, signal: i32) {
            let _ = self.kill(child,signal);
        }

        fn group(&mut self, child: i32, signal: i32) {
            let _ = self.kill(-child,signal);
        }
    }
}

#[verus_spec(r => requires pid > 0,
    ensures wake::undisturbed(old(io),final(io)), wake::same_configuration(old(io),final(io)),
        attempted(final(io).chronology(),old(io).chronology(),pid,sig),
        r == reply(final(io).chronology().last()->Kill_0.raw),
)]
pub(super) fn kill_process<I: Kernel>(io: &mut I, pid: i32, sig: i32) -> Result<(), i32> {
    io.kill(pid, sig)
}

/// Best-effort dispatch keeps the raw attempt separate from the supervision
/// outcome, including returning ESRCH and EINTR.
#[verus_spec(
    requires child_id > 0,
    ensures wake::undisturbed(old(io),final(io)), wake::same_configuration(old(io),final(io)), match address(child_id, target) {
        Some(pid) => attempted(final(io).chronology(), old(io).chronology(), pid, signal),
        None => final(io).chronology() == old(io).chronology(),
    },
)]
pub(super) fn native_forward<I: Kernel>(io: &mut I, child_id: i32, target: Target, signal: i32) {
    forwarding::send(io, child_id, target, signal);
}
