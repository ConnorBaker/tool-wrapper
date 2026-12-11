//! Refine the registered launch hook and the pinned Rust spawn error packet.

use crate::launch::{self, ChildPhase, ChildSetup, ChildStep, ParentDeath};
use crate::native_delivery::Mask;
use crate::native_pipes::{Command, CommandHook, ForkFields};
use crate::native_signals::Action;
use crate::signals::{self, SignalIo};
use vstd::prelude::*;

pub(super) const EINVAL: i32 = 22;

const SIGKILL: i32 = 9;
const PR_SET_PDEATHSIG: i32 = include!(concat!(env!("RUST_PRE_EXEC"), "/pdeath-constant.rs"));

verus! {
    spec fn parent(raw: i32) -> Option<i32> { if raw == 0 { None } else { Some(raw) } }

    trait Linux {
        spec fn phase(&self) -> ChildPhase<i32>;

        fn prctl(&mut self, operation: i32, signal: i32) -> (r: Result<(), i32>)
            requires old(self).phase() is BeforeRegistration, operation == 1, signal == 9,
            ensures final(self).phase() == ChildPhase::Registered(r);

        fn getppid(&mut self) -> (raw: i32)
            requires old(self).phase() == ChildPhase::Registered(Ok(())),
            ensures raw >= 0, final(self).phase() == ChildPhase::Rechecked(parent(raw));
    }

    struct NativeDeath<K>(K);

    impl<K: Linux> ParentDeath for NativeDeath<K> {
        type Error = i32;
        closed spec fn phase(&self) -> ChildPhase<i32> { self.0.phase() }

        fn arm_kill(&mut self) -> Result<(), i32> {
            include!(concat!(env!("RUST_PRE_EXEC"), "/arm.rs"))
        }

        fn parent(&mut self) -> Option<i32> {
            include!(concat!(env!("RUST_PRE_EXEC"), "/parent.rs"))
        }
    }
}

#[verus_spec(r =>
    requires old(io).phase() is BeforeRegistration, sig == Some(SIGKILL),
    ensures final(io).phase() == ChildPhase::Registered(r),
)]
fn pdeath<K: Linux>(io: &mut K, sig: Option<i32>) -> Result<(), i32> {
    let signal = sig;
    include!(concat!(env!("RUST_PRE_EXEC"), "/prctl.rs"))
}

#[verus_spec(r =>
    requires old(io).phase() == ChildPhase::Registered(Ok(())),
    ensures final(io).phase() == ChildPhase::Rechecked(r),
)]
fn ppid<K: Linux>(io: &mut K) -> Option<i32> {
    let raw = io.getppid();
    include!(concat!(env!("RUST_PRE_EXEC"), "/pid.rs"))
}

#[verus_spec(
    ensures final(command)@ == old(command)@.push(hook),
)]
pub(super) fn register<H>(command: &mut Vec<H>, hook: H) {
    include!(concat!(env!("RUST_PRE_EXEC"), "/register.rs"));
}

#[verus_spec(r => ensures r == (command@.len() != 0),)]
fn requires_fork<M, A>(command: &Vec<Option<ChildSetup<M, A>>>) -> bool {
    include!(concat!(env!("RUST_PRE_EXEC"), "/fork.rs"))
}

#[verus_spec(r =>
    requires old(death).phase() is BeforeRegistration,
        old(signals).phase() == signals::Phase::Ready(setup.saved().1, setup.saved().2),
    ensures launch::child_reply(setup, final(death).phase(), final(signals).phase()) == Some(r),
        match final(death).phase() {
            ChildPhase::Rechecked(pid) if pid == Some(setup.saved().0) =>
                signals::mask_boundary(final(signals), setup.saved().1),
            _ => *final(signals) == *old(signals),
        },
)]
fn callback<D: ParentDeath, S: SignalIo<Error = D::Error>>(
    death: &mut D,
    signals: &mut S,
    setup: &ChildSetup<S::Mask, S::Child>,
) -> Result<ChildStep, D::Error> {
    include!(concat!(env!("RUST_PRE_EXEC"), "/hook.rs"))
}

verus! {
    pub(super) open spec fn unsigned(errno: i32) -> u32 { #[verifier::truncate] (errno as u32) }
    pub(super) open spec fn low(x: u32) -> u8 { #[verifier::truncate] (x as u8) }

    pub(super) open spec fn put(x: u32) -> Seq<u8> {
        seq![low(x >> 24), low(x >> 16), low(x >> 8), low(x)]
    }

    pub(super) open spec fn get(a: u8, b: u8, c: u8, d: u8) -> i32 {
        #[verifier::truncate]
        (((a as u32) << 24 | (b as u32) << 16 | (c as u32) << 8 | d as u32) as i32)
    }

    pub(super) open spec fn packet(bytes: Seq<u8>, errno: i32) -> bool {
        bytes == put(unsigned(errno)) + seq![b'N', b'O', b'E', b'X']
    }

    pub(super) open spec fn os_errno(raw: Option<i32>) -> i32 {
        match raw { Some(e) => e, None => EINVAL }
    }
}

#[verus_spec(r => ensures r@ == put(value),)]
fn encode_bytes(value: u32) -> [u8; 4] {
    [
        #[verifier::truncate]
        ((value >> 24) as u8),
        #[verifier::truncate]
        ((value >> 16) as u8),
        #[verifier::truncate]
        ((value >> 8) as u8),
        #[verifier::truncate]
        (value as u8),
    ]
}

#[verus_spec(r => ensures r == get(bytes@[0], bytes@[1], bytes@[2], bytes@[3]),)]
fn decode_bytes(bytes: [u8; 4]) -> i32 {
    #[verifier::truncate]
    (((bytes[0] as u32) << 24 | (bytes[1] as u32) << 16 | (bytes[2] as u32) << 8 | bytes[3] as u32)
        as i32)
}

#[verus_spec(footer => ensures footer@ == seq![b'N',b'O',b'E',b'X'],)]
pub(super) fn frame_footer() -> [u8; 4] {
    include!(concat!(env!("RUST_PRE_EXEC"), "/footer.rs"))
}

#[verus_spec(r => ensures packet(r@, os_errno(raw)),)]
pub(super) fn encode_error(raw: Option<i32>) -> [u8; 8] {
    let footer = frame_footer();
    let r = include!(concat!(env!("RUST_PRE_EXEC"), "/encode.rs"));
    proof! {
        assert(footer@ =~= seq![b'N', b'O', b'E', b'X']);
        assert(r@ =~= put(unsigned(os_errno(raw))) + footer@);
    }
    r
}

verus! {
    pub(super) open spec fn packet_errno(bytes: Seq<u8>) -> i32 {
        get(bytes[0],bytes[1],bytes[2],bytes[3])
    }
    pub(super) open spec fn valid_packet_footer(bytes: Seq<u8>) -> bool {
        bytes.skip(4) == seq![b'N', b'O', b'E', b'X']
    }

    pub(super) proof fn packet_roundtrip(bytes: Seq<u8>, original: i32)
        requires packet(bytes, original),
        ensures packet_errno(bytes) == original, valid_packet_footer(bytes),
    {
        let u = unsigned(original);
        assert(get(low(u >> 24), low(u >> 16), low(u >> 8), low(u)) == u as i32)
            by (bit_vector);
        assert(unsigned(original) as i32 == original) by (bit_vector);
        assert(bytes.skip(4) =~= seq![b'N', b'O', b'E', b'X']);
    }
}

#[verus_spec(r => ensures r == packet_errno(bytes@),)]
pub(super) fn decode_error(bytes: &[u8; 8]) -> i32 {
    let errno = [bytes[0], bytes[1], bytes[2], bytes[3]];
    include!(concat!(env!("RUST_PRE_EXEC"), "/decode.rs"))
}

// On a returning fork protocol, an error packet becomes a launch error only
// after Rust's successful reap. A direct _exit closes that write endpoint and
// leaves an admitted child; a successful callback permits the next exec step.
#[verus_spec(r =>
    requires old(death).phase() is BeforeRegistration,
        old(signals).phase() == signals::Phase::Ready(setup.saved().1, setup.saved().2),
    ensures launch::child_reply(&setup, final(death).phase(), final(signals).phase()) == Some(r),
        final(command)@ == old(command)@.push(Some(setup)),
)]
fn registered_callback<K: Linux, S: SignalIo<Error = i32>>(
    command: &mut Vec<Option<ChildSetup<S::Mask, S::Child>>>,
    setup: ChildSetup<S::Mask, S::Child>,
    death: &mut NativeDeath<K>,
    signals: &mut S,
) -> Result<ChildStep, i32> {
    register(command, Some(setup));
    assert!(requires_fork(command));
    let Some(captured) = &command[command.len() - 1] else {
        unreachable!()
    };
    match callback(death, signals, captured) {
        Err(errno) => {
            let frame = encode_error(Some(errno));
            proof! { packet_roundtrip(frame@,errno); }
            Err(decode_error(&frame))
        }
        Ok(step) => Ok(step),
    }
}

// The fork report carries the exact appended callback sequence. Earlier
// returning hooks have succeeded when the dispatcher reaches the last slot.
#[verus_spec(r =>
    requires fork@ == command.fork_fields(),
        command.hooks@.last() == CommandHook::Supervisor(setup@),
        command.hooks@.len() > 0,
        old(death).phase() is BeforeRegistration,
        old(signals).phase() == signals::Phase::Ready(setup@.saved().1, setup@.saved().2),
    ensures launch::child_reply(&setup@, final(death).phase(), final(signals).phase()) == Some(r),
)]
pub(super) fn retained_callback<
    D: ParentDeath<Error = i32>,
    S: SignalIo<Error = i32, Mask = Mask, Child = Action>,
>(
    fork: Ghost<ForkFields>,
    command: &Command,
    setup: Ghost<ChildSetup<Mask, Action>>,
    death: &mut D,
    signals: &mut S,
) -> Result<ChildStep, i32> {
    let CommandHook::Supervisor(captured) = &command.hooks[command.hooks.len() - 1] else {
        unreachable!()
    };
    proof! { assert(*captured == setup@); }
    callback(death, signals, captured)
}
