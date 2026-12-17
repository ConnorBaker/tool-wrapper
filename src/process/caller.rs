//! Encode the observations made before Rust initializes its standard streams.

#[cfg(verus_keep_ghost)]
use super::inheritance::{DescriptorTable, after_exec, after_flags, set_bit};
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

// The checked restore call uses the fixed F_SETFD request. The startup
// query and native slot probe share this same ABI leaf for F_GETFD.
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires 0 <= fd < 3, command == 2, value == 1,
    ensures result == 0 || result == -1,
))]
pub(super) fn descriptor_control(fd: i32, command: i32, value: i32) -> i32 {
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

proof_trait! {
    trait Capture {
        spec {
            type Observation;
            spec fn observed(&self) -> Self::Observation;
            spec fn reads(&self) -> Seq<(Probe,Reading)>;
            // Finite consecutive interruptions on each query.
            spec fn interruptions(&self) -> nat;
        }
        fn query(&mut self, probe:Probe) -> (r: Reading) {
            requires probe matches Probe::Flags(fd) ==> 0 <= fd < 3,
            ensures final(self).observed() == old(self).observed(),
                final(self).reads() == old(self).reads().push((probe,r)),
                r.result < 0 && r.errno == INTERRUPTED ==> final(self).interruptions() < old(self).interruptions(),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(bits =>
    requires old(io).reads().len() == 0,
    ensures final(io).observed() == old(io).observed(),
        captured(final(io).reads(),ignored,bits),
))]
pub(super) fn capture<C: Capture>(io: &mut C, ignored: usize) -> u8 {
    let mut state = CallerState {
        closed_stdio: [false; 3],
        sigpipe_ignored: false,
    };
    let mut slot = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant slot <= 4, io.observed() == old(io).observed(), scheduled(io.reads()), answers(io.reads()).len() == slot,
            forall|i:int| 0 <= i < slot && i < 3 ==>
                state.closed_stdio@[i] == (#[trigger] answers(io.reads())[i].1.result < 0),
            slot == 4 ==> state.sigpipe_ignored == (answers(io.reads())[3].1.result == 0 &&
                answers(io.reads())[3].1.handler == ignored),
        decreases 4 - slot, io.interruptions(),
    ))]
    while slot < 4 {
        let probe = if slot < 3 {
            Probe::Flags(slot as i32)
        } else {
            Probe::Pipe
        };
        proof_decl! { let ghost prev = io.reads(); }
        let r = io.query(probe);
        proof! { reveal(Seq::filter); assert(io.reads().drop_last() =~= prev); }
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

proof_trait! {
    trait RestoreIo {
        spec {
            type Frame;
            spec fn frame(&self) -> Self::Frame;
            // Each confirmed slot is absent or marked close-on-exec.
            spec fn table(&self) -> DescriptorTable;
            spec fn confirmed(&self) -> Set<u32>;
            spec fn failed(&self) -> Option<(u32, Self::Error)>;
            spec fn pipe(&self) -> Option<Result<(), Self::Error>>;
            spec fn sigpipe(&self) -> usize;
            spec fn ignored_pipe() -> usize;
        }
        type Error;
        fn close_on_exec(&mut self, fd: u32) -> (result: Result<(), Self::Error>) {
            requires fd < 3, old(self).pipe() is None, old(self).failed() is None,
                forall|i:u32| #[trigger] old(self).confirmed().contains(i) ==> i < fd,
            ensures final(self).table() == set_bit(old(self).table(),fd,true,result),
                final(self).frame() == old(self).frame(),
                final(self).sigpipe() == old(self).sigpipe(), final(self).pipe() is None, match result {
                Ok(()) => final(self).confirmed() == old(self).confirmed().insert(fd) && final(self).failed() is None,
                Err(e) => final(self).confirmed() == old(self).confirmed() && final(self).failed() == Some((fd, e)),
            },
        }
        fn ignore_pipe(&mut self) -> (result: Result<(), Self::Error>) {
            requires old(self).pipe() is None, old(self).failed() is None,
            ensures final(self).pipe() == Some(result), final(self).confirmed() == old(self).confirmed(),
                final(self).frame() == old(self).frame(),
                final(self).failed() is None, final(self).table() == old(self).table(),
                final(self).sigpipe() == if result is Ok { Self::ignored_pipe() } else { old(self).sigpipe() },
        }
    }
}

verus! {
    pub(super) open spec fn restored<R:RestoreIo>(
        table:DescriptorTable, signal:usize, after:&R, state:CallerState, result:Result<(),R::Error>,
    ) -> bool {
        &&& after.sigpipe() == if after.pipe() matches Some(Ok(())) { R::ignored_pipe() } else { signal }
        &&& after.table() == after_flags(table,|i:u32| after.confirmed().contains(i),true)
        &&& forall|i:u32| #[trigger] after.confirmed().contains(i) ==> after_exec(i,after.table()) is None
        &&& match after.failed() {
            Some((fd,e)) => fd < 3 && state.closed_stdio@[fd as int] && result == Err(e) && after.pipe() is None,
            None => if state.sigpipe_ignored { after.pipe() == Some(result) } else { after.pipe() is None && result is Ok },
        }
        &&& forall|i:u32| #[trigger] after.confirmed().contains(i) ==
            (i < match after.failed() { Some((fd,_)) => fd, None => 3 } && state.closed_stdio@[i as int])
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(io).confirmed().is_empty(), old(io).failed() is None, old(io).pipe() is None,
    ensures restored(old(io).table(),old(io).sigpipe(),final(io),state,result), final(io).frame() == old(io).frame(),
))]
pub(super) fn restore<R: RestoreIo>(io: &mut R, state: CallerState) -> Result<(), R::Error> {
    proof! { assert(io.table() =~= after_flags(io.table(),|i:u32| io.confirmed().contains(i),true)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant io.pipe() is None, io.failed() is None, io.sigpipe() == old(io).sigpipe(), io.frame() == old(io).frame(),
            io.table() == after_flags(old(io).table(),|i:u32| io.confirmed().contains(i),true),
            forall|i:u32| #[trigger] io.confirmed().contains(i) == (i < fd && state.closed_stdio@[i as int]),
    ))]
    for fd in 0u32..3 {
        if state.closed_stdio[fd as usize] {
            let result = io.close_on_exec(fd);
            proof! { assert(io.table() =~= after_flags(old(io).table(),|i:u32| io.confirmed().contains(i),true)); }
            result?;
        }
    }
    if state.sigpipe_ignored {
        io.ignore_pipe()?;
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn startup_capture_retries_interrupted_queries_and_returns_the_packed_state() {
    struct Script(std::vec::IntoIter<(Probe, Reading)>);
    impl Capture for Script {
        fn query(&mut self, probe: Probe) -> Reading {
            let (expected, observed) = self.0.next().unwrap();
            assert_eq!(probe, expected);
            observed
        }
    }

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
        let mut script = Script(
            vec![
                (Probe::Flags(0), interrupt),
                (Probe::Flags(0), reading(0, libc::EBADF, 0)),
                (Probe::Flags(1), reading(-1, libc::EBADF, 0)),
                (Probe::Flags(2), reading(-1, libc::EPERM, 0)),
                (Probe::Pipe, interrupt),
                (Probe::Pipe, pipe),
            ]
            .into_iter(),
        );
        assert_eq!(capture(&mut script, libc::SIG_IGN), 0b110 | bit);
        assert!(script.0.as_slice().is_empty());
    }
}
