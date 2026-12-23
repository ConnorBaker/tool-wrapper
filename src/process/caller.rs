//! Encode the observations made before Rust initializes its standard streams.

#[cfg(verus_keep_ghost)]
use crate::native_invocation::{Linux as Query, capture_window, exec_frame, observe as query};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The caller's state that Rust changes before `main`, as the startup hook saw it.
///
/// Other dispositions, the signal mask, umask and limits remain observable
/// through the usual system calls.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CallerState {
    /// Whether the startup query for descriptor 0, 1 or 2 failed. The hook
    /// retries interruptions. EBADF identifies a closed slot. Other errors
    /// retain the historical fallback of treating the slot as closed.
    pub closed_stdio: [bool; 3],
    /// Whether the startup query observed an ignored `SIGPIPE`. A failed
    /// query leaves this flag clear.
    pub sigpipe_ignored: bool,
}

verus! {
    pub(super) open spec fn decodes(bits:u8, state:CallerState) -> bool {
        &&& state.closed_stdio@[0] == (bits & 1 != 0)
        &&& state.closed_stdio@[1] == (bits & 2 != 0)
        &&& state.closed_stdio@[2] == (bits & 4 != 0)
        &&& state.sigpipe_ignored == (bits & 8 != 0)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(state => ensures decodes(bits,state),))]
pub(super) fn unpack(bits: u8) -> CallerState {
    CallerState {
        closed_stdio: [bits & 1 != 0, bits & 2 != 0, bits & 4 != 0],
        sigpipe_ignored: bits & 8 != 0,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(bits =>
    ensures bits < 16, decodes(bits,state),
))]
pub(super) fn pack(state: CallerState) -> u8 {
    let [a, b, c] = state.closed_stdio;
    let d = state.sigpipe_ignored;
    let bits = a as u8 | (b as u8) << 1 | (c as u8) << 2 | (d as u8) << 3;
    proof! {
        assert({
            let v = (a as u8) | ((b as u8) << 1) | ((c as u8) << 2) | ((d as u8) << 3);
            v < 16 && (v & 1 != 0) == a && (v & 2 != 0) == b && (v & 4 != 0) == c && (v & 8 != 0) == d
        }) by(bit_vector);
    }
    bits
}

verus! {
    pub open spec fn restore_needed(state: CallerState) -> bool {
        state.sigpipe_ignored || exists|fd: int| 0 <= fd < 3 && #[trigger] state.closed_stdio@[fd]
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(needed => ensures needed == restore_needed(state),))]
pub(super) fn needs_restore(state: CallerState) -> bool {
    let [stdin, stdout, stderr] = state.closed_stdio;
    state.sigpipe_ignored || stdin || stdout || stderr
}

pub(super) use abi::EINTR as INTERRUPTED;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const INITIAL_INVOCATION: u8 = 0;

// Linux ABI values used by caller capture, restoration and the libc contract.
pub(super) mod abi {
    #[cfg(verus_keep_ghost)]
    use vstd::prelude::*;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const SIG_DFL: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const SIG_IGN: usize = 1;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const SIG_ERR: usize = usize::MAX;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const SIGPIPE: i32 = 13;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const F_GETFD: i32 = 1;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const F_SETFD: i32 = 2;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const FD_CLOEXEC: i32 = 1;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const EBADF: i32 = 9;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const EPIPE: i32 = 32;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const EINTR: i32 = 4;
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
pub(super) fn descriptor_flags(fd: i32) -> i32 {
    descriptor_control(fd, libc::F_GETFD, 0)
}

// Kani's C linker needs a typed boundary to check the variadic operand.
#[cfg_attr(verus_keep_ghost, verifier::external)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[doc(hidden)]
pub fn descriptor_control(fd: i32, command: i32, value: i32) -> i32 {
    // The pinned libcs read one variadic word even for F_GETFD.
    let word = value as u32 as usize;
    #[cfg(target_env = "gnu")]
    let argument = word as *mut libc::c_void;
    #[cfg(not(target_env = "gnu"))]
    let argument = word as libc::c_ulong;
    // SAFETY: F_GETFD and F_SETFD accept raw slots, including closed ones.
    // Their third word is never dereferenced.
    unsafe { libc::fcntl(fd, command, argument) }
}

#[cfg_attr(verus_keep_ghost, verus_spec(absent => ensures absent == (errno == Some(abi::EBADF)),))]
pub(super) fn closed_slot(errno: Option<i32>) -> bool {
    matches!(errno, Some(abi::EBADF))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Probe {
    Flags(i32),
    Pipe,
}

// The handler is populated only after a successful sigaction query. errno
// is meaningful only after failure; a successful F_GETFD may return zero.
#[derive(Clone, Copy)]
pub(super) struct Reading {
    pub result: i32,
    pub errno: i32,
    pub handler: usize,
}

verus! {
    pub(super) open spec fn answers(log: Seq<(Probe,Reading)>) -> Seq<(Probe,Reading)> {
        log.filter(|entry:(Probe,Reading)| entry.1.result >= 0 || entry.1.errno != INTERRUPTED)
    }

    pub(super) open spec fn scheduled(log: Seq<(Probe,Reading)>) -> bool
        decreases log.len(),
    {
        if log.len() == 0 { true } else {
            let prev = log.drop_last();
            let i = answers(prev).len();
            &&& scheduled(prev) && i < 4
            &&& log.last().0 == if i < 3 { Probe::Flags(i as i32) } else { Probe::Pipe }
        }
    }

    pub(super) open spec fn captured(log: Seq<(Probe,Reading)>, ignored: usize, bits:u8) -> bool {
        let a = answers(log);
        &&& scheduled(log) && a.len() == 4
        &&& bits < 16
        &&& (bits & 1 != 0) == (a[0].1.result < 0)
        &&& (bits & 2 != 0) == (a[1].1.result < 0)
        &&& (bits & 4 != 0) == (a[2].1.result < 0)
        &&& (bits & 8 != 0) == (a[3].1.result == 0 && a[3].1.handler == ignored)
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) trait Query: FnMut(Probe) -> Reading {}
#[cfg(not(verus_keep_ghost))]
impl<F: FnMut(Probe) -> Reading> Query for F {}

// Startup may inherit earlier queries. Only this invocation's suffix
// contributes to the packed state, including every interrupted attempt.
#[cfg_attr(verus_keep_ghost, verus_spec(bits =>
    requires !(old(io).errno_state() is Pending),
    ensures !(final(io).errno_state() is Pending), final(io).image() == old(io).image(),
        final(io).installed() == old(io).installed(), exec_frame(final(io)) == exec_frame(old(io)),
        final(io).pipe_calls()==old(io).pipe_calls(), capture_window(final(io),old(io).queries()),
        captured(final(io).queries().skip(old(io).queries().len() as int),ignored,bits),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
pub(super) fn capture<K: Query>(io: &mut K, ignored: usize) -> u8 {
    proof_decl! {
        let ghost prior = io.queries();
        let ghost start = prior.len() as int;
    }
    let mut state = CallerState {
        closed_stdio: [false; 3],
        sigpipe_ignored: false,
    };
    let mut slot = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant slot <= 4, !(io.errno_state() is Pending), capture_window(io,prior),
            io.image() == old(io).image(), io.installed() == old(io).installed(),
            exec_frame(io) == exec_frame(old(io)), io.pipe_calls() == old(io).pipe_calls(),
            scheduled(io.queries().skip(start)), answers(io.queries().skip(start)).len() == slot,
            forall|i:int| 0 <= i < slot && i < 3 ==>
                state.closed_stdio@[i] == (#[trigger] answers(io.queries().skip(start))[i].1.result < 0),
            slot == 4 ==> state.sigpipe_ignored == (answers(io.queries().skip(start))[3].1.result == 0 &&
                answers(io.queries().skip(start))[3].1.handler == ignored),
        decreases 4 - slot, io.interrupts(),
    ))]
    while slot < 4 {
        let probe = if slot < 3 {
            Probe::Flags(slot as i32)
        } else {
            Probe::Pipe
        };
        proof_decl! { let ghost prev = io.queries().skip(start); }
        #[cfg(verus_keep_ghost)]
        let r = query(io, verus_exec_expr!(Ghost(prior)), probe);
        #[cfg(not(verus_keep_ghost))]
        let r = crate::invoke::one(&mut *io, probe);
        proof! { reveal(Seq::filter); assert(io.queries().skip(start).drop_last() =~= prev); }
        if r.result < 0 && r.errno == INTERRUPTED {
            continue;
        }
        if slot < 3 {
            // EBADF records a closed descriptor. For other terminal errors
            // retain the original startup hook's conservative closed default.
            state.closed_stdio[slot] = r.result < 0;
        } else {
            state.sigpipe_ignored = r.result == 0 && r.handler == ignored;
        }
        slot += 1;
    }
    pack(state)
}

#[cfg(test)]
#[test]
fn startup_capture_retries_interrupted_queries_and_returns_the_packed_state() {
    let reading = |result, errno, handler| Reading {
        result,
        errno,
        handler,
    };
    let interrupt = reading(-1, libc::EINTR, 0);
    for (pipe, bit) in [
        (reading(0, 0, libc::SIG_IGN), 8),
        (reading(0, 0, libc::SIG_DFL), 0),
        (reading(-1, libc::EINVAL, libc::SIG_IGN), 0),
    ] {
        let mut script = [
            (Probe::Flags(0), interrupt),
            (Probe::Flags(0), reading(0, libc::EBADF, 0)),
            (Probe::Flags(1), reading(-1, libc::EBADF, 0)),
            (Probe::Flags(2), reading(-1, libc::EPERM, 0)),
            (Probe::Pipe, interrupt),
            (Probe::Pipe, pipe),
        ]
        .into_iter();
        let mut query = |probe| {
            let (expected, answer) = script.next().unwrap();
            assert_eq!(probe, expected);
            answer
        };
        assert_eq!(capture(&mut query, libc::SIG_IGN), 0b110 | bit);
        assert!(script.as_slice().is_empty());
    }
}
