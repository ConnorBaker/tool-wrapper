//! Interpret the shared forwarding law through Rustix’s Linux kill contract.

use crate::linux_hook_abi::signal_number;
use crate::std_child::number;
use crate::wake::{self, Observation, Scheduled, Timeline};
use rustix::process::{Pid, Signal};
use vstd::prelude::*;

#[cfg(target_arch = "aarch64")]
pub(super) const KILL: u32 = 129;
#[cfg(target_arch = "x86_64")]
pub(super) const KILL: u32 = 62;

pub(super) use crate::forwarding::address;

verus! {
    // Checked on all i32 inputs by received_signal_numbers_round_trip.
    #[verus::trusted]
    pub assume_specification[Signal::from_named_raw](n: i32) -> (s: Option<Signal>)
        ensures match s { Some(sig) => 1 <= n <= 31 && signal_number(sig) == n,
            None => n < 1 || n > 31 };

    pub(super) struct Kill {
        pub(super) number: u32,
        pub(super) address: i32,
        pub(super) signal: i32,
        pub(super) raw: i64,
    }

    pub(super) open spec fn valid_reply(raw: i64) -> bool { -4095 <= raw <= 0 }

    pub(super) open spec fn reply(raw: i64) -> Result<(), i32> {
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
        fn kill(&mut self, pid: i32, signal: Signal) -> (r: Result<(), i32>)
            requires pid != 0 && pid != -1,
            ensures wake::undisturbed(old(self),final(self)), wake::same_configuration(old(self),final(self)),
                attempted(final(self).chronology(),old(self).chronology(),pid,signal_number(signal)),
                r == reply(final(self).chronology().last()->Kill_0.raw);
    }

    pub(super) fn kill_process<I: Kernel>(io:&mut I, child:Pid, signal:Signal) -> (r:Result<(),i32>)
        requires number(child) > 0,
        ensures wake::undisturbed(old(io),final(io)), wake::same_configuration(old(io),final(io)),
            attempted(final(io).chronology(),old(io).chronology(),number(child),signal_number(signal)),
            r == reply(final(io).chronology().last()->Kill_0.raw),
    {
        io.kill(child.as_raw_pid(),signal)
    }

    pub(super) fn kill_process_group<I: Kernel>(io:&mut I, child:Pid, signal:Signal) -> (r:Result<(),i32>)
        requires number(child) > 1,
        ensures wake::undisturbed(old(io),final(io)), wake::same_configuration(old(io),final(io)),
            attempted(final(io).chronology(),old(io).chronology(),(-number(child)) as i32,signal_number(signal)),
            r == reply(final(io).chronology().last()->Kill_0.raw),
    {
        io.kill(-child.as_raw_pid(),signal)
    }
}
