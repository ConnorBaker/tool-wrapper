//! Refine the shipping forwarding adapter to one linux-raw kill attempt.

use crate::supervision::Target;
use crate::wake::{self, Observation, Scheduled, Timeline};
use vstd::prelude::*;

const RUSTIX_KILL: u32 = include!(concat!(env!("RUSTIX_FORWARD"), "/number.rs"));
#[cfg(target_arch = "aarch64")]
pub(super) const KILL: u32 = 129;
#[cfg(target_arch = "x86_64")]
pub(super) const KILL: u32 = 62;

const PID_INIT: i32 = include!(concat!(env!("RUSTIX_FORWARD"), "/init.rs"));

verus! {
    pub(super) struct Kill {
        pub(super) number: u32,
        pub(super) address: i32,
        pub(super) signal: i32,
        pub(super) raw: i64,
    }

    pub(super) closed spec fn signed(register: usize) -> i32 { #[verifier::truncate] (register as i32) }

    pub(super) open spec fn signed_error(bits: u16) -> i16 { #[verifier::truncate] (bits as i16) }

    pub(super) open spec fn valid_reply(raw: i64) -> bool { -4095 <= raw <= 0 }

    pub(super) closed spec fn reply(raw: i64) -> Result<(), i32> {
        if raw == 0 { Ok(()) } else { Err((-raw) as i32) }
    }

    // pid > 0 is a process id and pid < -1 is a process-group address.
    // Linux reserves 0 and -1 for different sets of processes.
    pub(super) open spec fn address(pid: i32, target: Target) -> Option<i32> {
        match target {
            Target::Process => Some(pid),
            Target::Group => if pid > 1 { Some((-pid) as i32) } else { None },
        }
    }

    pub(super) open spec fn attempted(log: Seq<Observation>, prior: Seq<Observation>, pid: i32, signal: i32) -> bool {
        &&& log.len() == prior.len() + 1
        &&& log.drop_last() == prior
        &&& log.last() matches Observation::Kill(call)
        &&& call.number == KILL && call.address == pid && call.signal == signal
        &&& valid_reply(call.raw)
    }

    pub(super) trait Kernel: Timeline {
        fn kill(&mut self, number: u32, pid: usize, signal: usize) -> (raw: i64)
            requires number == KILL, signed(pid) != 0 && signed(pid) != -1,
            ensures valid_reply(raw), wake::undisturbed(old(self),final(self)), wake::same_configuration(old(self),final(self)), final(self).chronology() == old(self).chronology().push(Observation::Kill(Kill {
                number, address: signed(pid), signal: signed(signal), raw,
            }));
    }
}

#[verus_spec(r => requires 0 < id <= i32::MAX, ensures r as int == id as int,)]
pub(super) fn pid_from_child(id: u32) -> i32 {
    include!(concat!(env!("RUSTIX_FORWARD"), "/child.rs"))
}

#[verus_spec(r => requires pid > 0, ensures signed(r) == pid,)]
fn positive_pid(pid: i32) -> usize {
    include!(concat!(env!("RUSTIX_FORWARD"), "/positive.rs"))
}

// Rust implements the pinned wrapping_neg as the intrinsic 0 - value.
// Compute in i64 before the explicit two's-complement truncation.
#[verus_spec(r => requires value != i32::MIN, ensures r as int == -value,)]
fn wrapping_neg(value: i32) -> i32 {
    #[verifier::truncate]
    (-(value as i64) as i32)
}

#[verus_spec(r => requires pid > 0, ensures signed(r) as int == -pid,)]
fn negative_pid(pid: i32) -> usize {
    let value = wrapping_neg(pid);
    let r = include!(concat!(env!("RUSTIX_FORWARD"), "/negative.rs"));
    proof! { assert(signed(value as usize) == value) by (bit_vector); }
    r
}

#[verus_spec(r => ensures signed(r) == signal,)]
fn signal_register(signal: i32) -> usize {
    let r = include!(concat!(env!("RUSTIX_FORWARD"), "/signal.rs"));
    proof! { assert(signed(signal as usize) == signal) by (bit_vector); }
    r
}

#[verus_spec(r => requires -4095 <= raw < 0, ensures signed_error(r) as i64 == raw,)]
pub(super) fn error_bits(raw: i64) -> u16 {
    let r = include!(concat!(env!("RUSTIX_FORWARD"), "/error_bits.rs"));
    proof! {
        assert(-4095 <= raw < 0 ==> signed_error(raw as usize as u16) as i64 == raw)
            by (bit_vector);
    }
    r
}

#[verus_spec(r => requires -4095 <= signed_error(raw) < 0, ensures r as int == -signed_error(raw),)]
pub(super) fn errno(raw: u16) -> i32 {
    include!(concat!(env!("RUSTIX_FORWARD"), "/errno.rs"))
}

#[verus_spec(r => requires valid_reply(raw), ensures r == reply(raw), (r is Ok) == (raw == 0),
    crate::native_commit::unit_reply(r) == crate::native_commit::unit_word(raw),)]
pub(super) fn decode(raw: i64) -> Result<(), i32> {
    include!(concat!(env!("RUSTIX_FORWARD"), "/reply.rs"))
}

#[verus_spec(r => requires pid > 0,
    ensures wake::undisturbed(old(io),final(io)), wake::same_configuration(old(io),final(io)), attempted(final(io).chronology(), old(io).chronology(), pid, sig), r == reply(final(io).chronology().last()->Kill_0.raw),)]
pub(super) fn kill_process<I: Kernel>(io: &mut I, pid: i32, sig: i32) -> Result<(), i32> {
    proof_decl! { let ghost before = io.chronology(); }
    let r = include!(concat!(env!("RUSTIX_FORWARD"), "/process.rs"));
    proof! { assert(io.chronology().drop_last() =~= before); }
    r
}

#[verus_spec(r => requires pid > 1,
    ensures wake::undisturbed(old(io),final(io)), wake::same_configuration(old(io),final(io)), attempted(final(io).chronology(), old(io).chronology(), (-pid) as i32, sig), r == reply(final(io).chronology().last()->Kill_0.raw),)]
fn kill_process_group<I: Kernel>(io: &mut I, pid: i32, sig: i32) -> Result<(), i32> {
    proof_decl! { let ghost before = io.chronology(); }
    let r = include!(concat!(env!("RUSTIX_FORWARD"), "/group.rs"));
    proof! { assert(io.chronology().drop_last() =~= before); }
    r
}

/// Best-effort dispatch keeps the raw attempt separate from the supervision
/// outcome, including returning ESRCH and EINTR.
#[verus_spec(
    requires 0 < child_id <= i32::MAX,
    ensures wake::undisturbed(old(io),final(io)), wake::same_configuration(old(io),final(io)), match address(child_id as i32, target) {
        Some(pid) => attempted(final(io).chronology(), old(io).chronology(), pid, signal),
        None => final(io).chronology() == old(io).chronology(),
    },
)]
pub(super) fn native_forward<I: Kernel>(io: &mut I, child_id: u32, target: Target, signal: i32) {
    include!(concat!(env!("RUSTIX_FORWARD"), "/forward.rs"))
}
