//! What the production Linux poll establishes from a returning wait4.

use crate::child::{self, Child, InvalidWait, WaitError};
use crate::native_forward::{errno, error_bits, pid_from_child};
use crate::reap;
use crate::supervision::wait_timing;
use crate::wake::{self, Schedule};
use vstd::prelude::*;

include!(concat!(env!("RUSTIX_WAIT"), "/constants.rs"));

#[cfg(target_arch = "aarch64")]
const WAIT4: u32 = 260;
#[cfg(target_arch = "x86_64")]
const WAIT4: u32 = 61;

const FLAGS: u32 = 1 | 2 | 8;
const EINTR: i32 = 4;
type Reply<E> = Result<Option<(i32, i32)>, E>;

verus! {
    enum Error {
        Os(i32),
        Invalid(InvalidWait),
    }

    impl WaitError for Error {
        closed spec fn fault(reason: InvalidWait) -> Self { Self::Invalid(reason) }
        fn invalid(reason: InvalidWait) -> Self { Self::Invalid(reason) }
    }

    struct Attempt {
        pid: i32,
        flags: u32,
        raw: i64,
        status: Option<i32>,
        at: nat,
    }

    spec fn receipt(a: Attempt) -> Reply<i32> {
        if a.raw < 0 { Err((-a.raw) as i32) }
        else if a.raw == 0 { Ok(None) }
        else { Ok(Some((a.raw as i32, a.status->Some_0))) }
    }

    spec fn as_error(r: Reply<i32>) -> Reply<Error> {
        match r { Ok(value) => Ok(value), Err(errno) => Err(Error::Os(errno)) }
    }

    spec fn sample(before: Schedule, after: Schedule, a: Attempt) -> bool {
        &&& before.now <= a.at < after.now
        &&& -4095 <= a.raw <= i32::MAX
        &&& if a.raw < 0 { true }
        else if a.raw == 0 { a.flags != 0 && a.at < before.waitable_at }
        else {
            &&& a.raw == a.pid
            &&& a.status matches Some(word)
            &&& match child::decoded(word) {
                Some(Child::Exited(status)) => before.waitable_at <= a.at && status == before.terminal,
                Some(_) => a.at < before.waitable_at,
                None => false,
            }
        }
    }

    trait Kernel {
        spec fn child_id(&self) -> i32;
        spec fn schedule(&self) -> Schedule;
        spec fn attempts(&self) -> Seq<Attempt>;
        // An arbitrary finite budget of returning EINTR for this poll.
        spec fn interrupts(&self) -> nat;

        fn wait4(&mut self, number: u32, pid: i32, status: &mut Option<i32>,
                 flags: u32, usage: usize) -> (raw: i64)
            requires number == WAIT4, valid_flags(flags), usage == 0, *old(status) is None,
                pid > 0, pid == old(self).child_id(),
            ensures final(self).child_id() == pid,
                wake::undrained(old(self).schedule(), final(self).schedule()),
                final(self).attempts().len() == old(self).attempts().len() + 1,
                final(self).attempts() == old(self).attempts().push(final(self).attempts().last()),
                final(self).attempts().last() matches Attempt {
                    pid: p, flags: f, raw: r, status: s, ..
                } && p == pid && f == flags && r == raw && s == *final(status),
                sample(old(self).schedule(), final(self).schedule(), final(self).attempts().last()),
                raw == -(EINTR as i64) ==> final(self).interrupts() < old(self).interrupts();
    }

    spec fn prefix(prior: Seq<Attempt>, log: Seq<Attempt>) -> bool {
        &&& prior.len() <= log.len()
        &&& forall|i: int| 0 <= i < prior.len() ==> #[trigger] log[i] == prior[i]
    }

    spec fn valid_flags(flags: u32) -> bool { flags == FLAGS || flags == 1 || flags == 0 }

    spec fn interrupted(log: Seq<Attempt>, lo: int, hi: int) -> bool {
        forall|i: int| lo <= i < hi ==> #[trigger] log[i].raw == -(EINTR as i64)
    }
}

#[verus_spec(r =>
    requires -4095 <= raw <= i32::MAX,
    ensures r == if raw < 0 { Err((-raw) as i32) } else { Ok(raw as i32) },
)]
fn decode_c_int(raw: i64) -> Result<i32, i32> {
    include!(concat!(env!("RUSTIX_WAIT"), "/reply.rs"))
}

#[verus_spec(r =>
    requires pid >= 0, pid > 0 ==> status is Some,
    ensures r == if pid == 0 { Ok(None) } else { Ok(Some((pid, status->Some_0))) },
)]
fn read_status(pid: i32, status: Option<i32>) -> Reply<i32> {
    Ok(if pid == 0 {
        None
    } else {
        Some((pid, status.unwrap()))
    })
}

#[verus_spec(r => ensures r == match pid { Some(value) => value, None => 0 },)]
fn raw_pid(pid: Option<i32>) -> i32 {
    include!(concat!(env!("RUSTIX_WAIT"), "/raw-pid.rs"))
}

#[verus_spec(r => ensures r == as_error(observed),)]
fn convert_error(observed: Reply<i32>) -> Reply<Error> {
    match observed {
        Ok(value) => Ok(value),
        Err(errno) => Err(Error::Os(errno)),
    }
}

#[verus_spec(r =>
    requires pid > 0, pid == old(io).child_id(), valid_flags(waitopts),
    ensures final(io).child_id() == pid, wake::undrained(old(io).schedule(), final(io).schedule()),
        final(io).attempts() == old(io).attempts().push(final(io).attempts().last()),
        sample(old(io).schedule(), final(io).schedule(), final(io).attempts().last()),
        final(io).attempts().last().pid == pid, final(io).attempts().last().flags == waitopts,
        r == receipt(final(io).attempts().last()),
        r == Err(EINTR) ==> final(io).interrupts() < old(io).interrupts(),
)]
fn wait4<I: Kernel>(io: &mut I, pid: i32, waitopts: u32) -> Reply<i32> {
    include!(concat!(env!("RUSTIX_WAIT"), "/wait4.rs"))
}

#[verus_spec(r =>
    requires old(io).child_id() > 0, pid == Some(old(io).child_id()), valid_flags(waitopts),
    ensures final(io).child_id() == old(io).child_id(), wake::undrained(old(io).schedule(), final(io).schedule()),
        final(io).attempts() == old(io).attempts().push(final(io).attempts().last()),
        sample(old(io).schedule(), final(io).schedule(), final(io).attempts().last()),
        final(io).attempts().last().pid == old(io).child_id(), final(io).attempts().last().flags == waitopts,
        r == receipt(final(io).attempts().last()),
        r == Err(EINTR) ==> final(io).interrupts() < old(io).interrupts(),
)]
fn waitpid<I: Kernel>(io: &mut I, pid: Option<i32>, waitopts: u32) -> Reply<i32> {
    include!(concat!(env!("RUSTIX_WAIT"), "/waitpid.rs"))
}

verus! {
    proof fn order(a: Schedule, b: Schedule, c: Schedule)
        requires wake::undrained(a,b), wake::undrained(b,c),
        ensures wake::undrained(a,c),
    {}

    proof fn prefix_transitive(a: Seq<Attempt>, b: Seq<Attempt>, c: Seq<Attempt>)
        requires prefix(a,b), prefix(b,c),
        ensures prefix(a,c),
    {
        assert forall|i: int| 0 <= i < a.len() implies #[trigger] c[i] == a[i] by {
            assert(c[i] == b[i]);
        }
    }

    proof fn finish(boot: Schedule, begin: Schedule, end: Schedule, a: Attempt)
        requires wake::undrained(boot,begin), wake::undrained(begin,end), sample(begin,end,a),
        ensures wait_timing(boot,end,child::interpreted(a.pid, as_error(receipt(a)))),
    { order(boot,begin,end); }

    spec fn complete(prior: Seq<Attempt>, log: Seq<Attempt>, pid: i32, flags: u32) -> bool {
        &&& log.len() > prior.len()
        &&& prefix(prior,log)
        &&& interrupted(log, prior.len() as int, log.len() - 1)
        &&& forall|i: int| prior.len() <= i < log.len()
            ==> (#[trigger] log[i]).pid == pid && log[i].flags == flags
        &&& log.last().raw != -(EINTR as i64)
        &&& log.last().raw > 0 ==> log.last().raw == pid && log.last().status is Some
    }
}

#[verus_spec(r =>
    requires old(io).child_id() > 0, pid == Some(old(io).child_id()), valid_flags(flags),
    ensures final(io).child_id() == old(io).child_id(),
        complete(old(io).attempts(), final(io).attempts(), old(io).child_id(), flags),
        flags == 0 ==> r != Ok(None),
        r == receipt(final(io).attempts().last()),
        wait_timing(old(io).schedule(), final(io).schedule(), child::interpreted(old(io).child_id(), as_error(r))),
)]
fn retry_on_intr<I: Kernel>(io: &mut I, pid: Option<i32>, flags: u32) -> Reply<i32> {
    proof_decl! { let ghost initial = io.attempts(); let ghost boot = io.schedule(); }
    #[verus_spec(
        invariant initial == old(io).attempts(), boot == old(io).schedule(),
            io.child_id() == old(io).child_id(), io.child_id() > 0, pid == Some(io.child_id()), valid_flags(flags),
            wake::undrained(boot, io.schedule()), prefix(initial, io.attempts()),
            interrupted(io.attempts(), initial.len() as int, io.attempts().len() as int),
            forall|i: int| initial.len() <= i < io.attempts().len()
                ==> (#[trigger] io.attempts()[i]).pid == old(io).child_id() && io.attempts()[i].flags == flags,
        decreases io.interrupts(),
    )]
    loop {
        proof_decl! { let ghost prior = io.attempts(); let ghost start = io.schedule(); }
        let observed = waitpid(io, pid, flags);
        proof! {
            let log = io.attempts();
            order(boot, start, io.schedule());
            finish(boot, start, io.schedule(), log.last());
            assert(log.len() == prior.len() + 1);
            assert(log.drop_last() =~= prior);
            assert forall|i: int| 0 <= i < prior.len() implies #[trigger] log[i] == prior[i] by {}
            assert forall|i: int| 0 <= i < initial.len() implies #[trigger] log[i] == initial[i] by {
                assert(log[i] == prior[i]);
            }
            assert forall|i: int| initial.len() <= i < prior.len()
                implies #[trigger] log[i].raw == -(EINTR as i64) by {
                assert(log[i] == prior[i]);
            }
            assert forall|i: int| initial.len() <= i < log.len()
                implies (#[trigger] log[i]).pid == io.child_id() && log[i].flags == flags by {
                if i < prior.len() { assert(log[i] == prior[i]); }
                else { assert(log[i] == log.last()); }
            }
            assert(wait_timing(boot, io.schedule(), child::interpreted(io.child_id(), as_error(observed))));
            if observed != Err(EINTR) {
                assert(log.last().raw != -(EINTR as i64));
                assert(complete(initial, log, io.child_id(), flags));
            }
        }
        include!(concat!(env!("RUSTIX_WAIT"), "/retry.rs"));
    }
}

#[verus_spec(r =>
    requires 0 < child_id <= i32::MAX, child_id as i32 == old(io).child_id(),
    ensures final(io).child_id() == old(io).child_id(),
        complete(old(io).attempts(), final(io).attempts(), old(io).child_id(), FLAGS),
        r == as_error(receipt(final(io).attempts().last())),
        wait_timing(old(io).schedule(), final(io).schedule(), child::interpreted(old(io).child_id(), r)),
)]
fn native_wait<I: Kernel>(io: &mut I, child_id: u32) -> Reply<Error> {
    include!(concat!(env!("RUSTIX_WAIT"), "/native.rs"))
}

#[verus_spec(r =>
    requires 0 < child_id <= i32::MAX, child_id as i32 == old(io).child_id(),
    ensures wait_timing(old(io).schedule(), final(io).schedule(), r),
        complete(old(io).attempts(), final(io).attempts(), old(io).child_id(), FLAGS),
        r matches Ok(Child::Exited(status)) ==>
            final(io).attempts().last().raw == old(io).child_id()
                && final(io).attempts().last().status == Some(status.0),
)]
fn native_poll<I: Kernel>(io: &mut I, child_id: u32) -> Result<Child, Error> {
    let pid = pid_from_child(child_id);
    let observed = native_wait(io, child_id);
    let result = child::poll(pid, observed);
    proof! {
        if let Ok(Child::Exited(status)) = result {
            let last = io.attempts().last();
            assert(as_error(receipt(last)) == Ok(Some((pid, status.0))));
            assert(last.raw > 0 && last.raw == pid && last.status is Some);
            assert(last.status == Some(status.0));
        }
    }
    result
}

#[verus_spec(r =>
    requires 0 < child_id <= i32::MAX, child_id as i32 == old(io).child_id(),
    ensures final(io).child_id() == old(io).child_id(),
        final(io).attempts() == old(io).attempts().push(final(io).attempts().last()),
        final(io).attempts().last().pid == old(io).child_id(),
        final(io).attempts().last().flags == 1,
        r == match child::interpreted(old(io).child_id(), as_error(receipt(final(io).attempts().last()))) {
            Ok(Child::Exited(status)) => Ok(Some(status)),
            Ok(_) => Ok(None),
            Err(error) => Err(error),
        },
)]
fn cleanup_probe<I: Kernel>(io: &mut I, child_id: u32) -> Result<Option<child::WaitStatus>, Error> {
    include!(concat!(env!("RUSTIX_WAIT"), "/cleanup-probe.rs"))
}

#[verus_spec(r =>
    requires 0 < child_id <= i32::MAX, child_id as i32 == old(io).child_id(),
    ensures wake::undrained(old(io).schedule(), final(io).schedule()),
        final(io).child_id() == old(io).child_id(),
        final(io).attempts().len() > old(io).attempts().len(),
        final(io).attempts().last().pid == old(io).child_id(),
        final(io).attempts().last().flags == 0,
        r matches Ok(status) ==> status == old(io).schedule().terminal
            && final(io).attempts().last().status == Some(status.0),
        r matches Err(error) ==> child::interpreted(old(io).child_id(), as_error(receipt(final(io).attempts().last()))) == Err(error),
)]
fn cleanup_reap<I: Kernel>(io: &mut I, child_id: u32) -> Result<child::WaitStatus, Error> {
    let pid = pid_from_child(child_id);
    proof_decl! { let ghost boot = io.schedule(); let ghost start = io.attempts(); }
    #[verus_spec(
        invariant io.child_id() > 0, io.child_id() == pid, pid == old(io).child_id(),
            boot == old(io).schedule(), start == old(io).attempts(),
            wake::undrained(boot,io.schedule()), prefix(start,io.attempts()),
        decreases io.schedule().to_exit(),
    )]
    loop {
        proof_decl! { let ghost before = io.schedule(); let ghost prior = io.attempts(); }
        include!(concat!(env!("RUSTIX_WAIT"), "/cleanup-loop.rs"));
    }
}
