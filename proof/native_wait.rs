//! What the production Linux poll establishes from a returning wait4.

use crate::child::{self, Child, InvalidWait, WaitError, WaitStatus};
use crate::native_forward::{errno, error_bits, pid_from_child};
use crate::reap;
use crate::supervision::{Slot, current, wait_timing};
use crate::wake::{self, Observation, Schedule, Scheduled, Timeline};
use vstd::prelude::*;

include!(concat!(env!("RUSTIX_WAIT"), "/constants.rs"));

#[cfg(target_arch = "aarch64")]
pub(super) const WAIT4: u32 = 260;
#[cfg(target_arch = "x86_64")]
pub(super) const WAIT4: u32 = 61;

pub(super) const FLAGS: u32 = 1 | 2 | 8;
pub(super) const EINTR: i32 = 4;
type Reply<E> = Result<Option<(i32, i32)>, E>;

verus! {
    #[derive(Clone, Copy)]
    pub(super) enum Error {
        Os(i32),
        Invalid(InvalidWait),
        ImplicitPipes,
        EmbeddedNul,
        // Arbitrary errors returned by user code have identity without an errno.
        Caller(Ghost<int>),
    }

    impl WaitError for Error {
        closed spec fn fault(reason: InvalidWait) -> Self { Self::Invalid(reason) }
        open spec fn os(errno: i32) -> Self { Self::Os(errno) }
        fn invalid(reason: InvalidWait) -> Self { Self::Invalid(reason) }
    }

    pub(super) struct Attempt {
        pub(super) owner: (int,i32),
        pub(super) flags: u32,
        pub(super) raw: i64,
        pub(super) status: Option<i32>,
        pub(super) at: nat,
    }

    // Linux delivers the same status encoding to a fork-channel wait
    // and to ordinary supervision, regardless of which caller exited.
    pub(super) open spec fn exit_word(code:i32) -> i32 { (code & 255) << 8 }

    // An untraced, blocking wait with no job-control options returns
    // an exit code or a signal with an optional core bit.
    pub(super) open spec fn terminal_encoding(word:i32) -> bool {
        word == exit_word(word >> 8) || (0 <= word < 256 && 1 <= (word & 127) <= 64)
    }

    pub(super) proof fn terminal_decode(word:i32)
        requires terminal_encoding(word),
        ensures child::decoded(word) == Some(Child::Exited(WaitStatus(word))),
    {
        assert((word as u8 & 127u8) != 127u8 && word as u8 != 127u8 && word != 65535i32) by(bit_vector)
            requires word == (((word >> 8) & 255i32) << 8) ||
                (0 <= word < 256 && 1 <= (word & 127i32) <= 64);
    }

    // A consuming return supplies both the admitted owner and its full wait word.
    pub(super) open spec fn consumed(a: Attempt, owner: (int,i32), flags: u32, status: WaitStatus) -> bool {
        &&& a.owner == owner && owner.1 > 0
        &&& a.raw == owner.1 && a.flags == flags && a.status == Some(status.0)
        &&& child::decoded(status.0) == Some(Child::Exited(status))
    }

    // The consuming sample belongs to the interval from waitability to return.
    pub(super) open spec fn reaped_at(log: Seq<Observation>, end: Schedule, status: WaitStatus) -> bool {
        &&& log.len() > 0
        &&& log.last() matches Observation::Wait(a)
            && a.raw > 0 && a.status == Some(status.0) && end.waitable_at <= a.at < end.now
        &&& status == end.terminal
    }

    // A failed wait reports the Linux error. It may have preceded waitability.
    pub(super) open spec fn failed_at<E: WaitError>(log: Seq<Observation>, end: Schedule, error: E) -> bool {
        &&& log.len() > 0
        &&& log.last() matches Observation::Wait(a)
            && -4095 <= a.raw < 0 && a.at < end.now && error == E::os((-a.raw) as i32)
    }

    pub(super) open spec fn receipt(a: Attempt) -> Reply<i32> {
        if a.raw < 0 { Err((-a.raw) as i32) }
        else if a.raw == 0 { Ok(None) }
        else { Ok(Some((a.raw as i32, a.status->Some_0))) }
    }

    pub(super) open spec fn as_error(r: Reply<i32>) -> Reply<Error> {
        crate::supervision::from_os(r)
    }

    pub(super) closed spec fn sample(before: Schedule, after: Schedule, a: Attempt) -> bool {
        &&& before.now <= a.at < after.now
        &&& eligible(before,a)
    }

    // Only a successful wait constrains which side of waitability it saw.
    pub(super) open spec fn eligible(before: Schedule, a: Attempt) -> bool {
        &&& -4095 <= a.raw <= i32::MAX
        &&& if a.raw < 0 { true }
        else if a.raw == 0 { a.flags != 0 && a.at < before.waitable_at }
        else {
            &&& a.raw == a.owner.1
            &&& a.status matches Some(word)
            &&& match child::decoded(word) {
                Some(Child::Exited(status)) => before.waitable_at <= a.at && status == before.terminal,
                Some(_) => a.at < before.waitable_at,
                None => false,
            }
        }
    }

    // Every wait, including a retried interruption, samples its own instant
    // in the returned interval. Other operations can occupy the gaps.
    pub(super) open spec fn timed(first:nat, log:Seq<Observation>, since:Schedule, end:Schedule) -> bool {
        &&& first <= log.len() && wake::advances(since,end)
        &&& forall|i:int| first <= i < log.len() ==> (#[trigger] log[i] matches Observation::Wait(a)
            ==> since.now <= a.at < end.now && eligible(end,a))
        &&& forall|i:int,j:int| first <= i < j < log.len()
            && (#[trigger] log[i] is Wait) && (#[trigger] log[j] is Wait)
            ==> log[i]->Wait_0.at < log[j]->Wait_0.at
    }

    pub(super) proof fn extend(first:nat, prior:Seq<Observation>, log:Seq<Observation>,
        since:Schedule, middle:Schedule, end:Schedule)
        requires wake::prefix(prior,log),
            timed(first,prior,since,middle), timed(prior.len(),log,middle,end),
        ensures timed(first,log,since,end),
    {}

    // A waitable clock admits a non-error sample exactly for terminal words.
    // An invalid clock can still admit returning errors.
    pub(super) proof fn waitable_reply(start: Schedule, owner: (int,i32), flags: u32, at: nat)
        requires owner.1 > 0, valid_flags(flags), start.now <= at, start.waitable_at <= at,
        ensures (child::decoded(start.terminal.0) == Some(Child::Exited(start.terminal))) <==>
            exists|end: Schedule, a: Attempt| #[trigger] sample(start,end,a)
                && wake::undrained(start,end) && a.at == at && a.owner == owner && a.flags == flags && a.raw >= 0,
    {
        let end = Schedule { now: at+1, pending: start.pending || start.now < start.notify_at() <= at+1, ..start };
        let a = Attempt { owner, flags, at, raw: owner.1 as i64, status: Some(start.terminal.0) };
        if child::decoded(start.terminal.0) == Some(Child::Exited(start.terminal)) {
            assert(sample(start,end,a));
        }
    }

    // For each fixed stream of replies only the prefix through the
    // first non-interruption belongs to this invocation.
    pub(super) open spec fn retry_step(raw:i64,before:nat,after:nat)->bool {
        raw == -4 ==> after<before
    }

    pub(super) open spec fn ranked(raw:spec_fn(nat)->i64, rank:spec_fn(nat)->nat)->bool {
        forall|i:nat| (forall|j:nat| j<i ==> #[trigger] raw(j)==-4) ==>
            retry_step(raw(i),#[trigger] rank(i),rank(i+1))
    }

    proof fn decisive(raw:spec_fn(nat)->i64, rank:spec_fn(nat)->nat, i:nat)
        requires ranked(raw,rank), forall|j:nat| j<i ==> #[trigger] raw(j)==-4,
        ensures exists|j:nat| i<=j && #[trigger] raw(j) != -4,
        decreases rank(i),
    {
        if raw(i)==-4 { decisive(raw,rank,i+1); }
    }

    pub(super) proof fn finite_retries(raw:spec_fn(nat)->i64)
        ensures (exists|rank:spec_fn(nat)->nat| #[trigger] ranked(raw,rank))
            <==> (exists|i:nat| #[trigger] raw(i) != -4),
    {
        if exists|i:nat| #[trigger] raw(i) != -4 {
            let stop=choose|i:nat| #[trigger] raw(i) != -4;
            let rank=|i:nat| if i<stop { (stop-i) as nat } else { 0nat };
            assert(ranked(raw,rank));
        } else if exists|rank:spec_fn(nat)->nat| #[trigger] ranked(raw,rank) {
            decisive(raw,choose|rank:spec_fn(nat)->nat| ranked(raw,rank),0);
        }
    }

    pub(super) trait Kernel: Timeline {
        // Before waitability the clock already bounds retries. The one-shot
        // cleanup probe reports EINTR without retrying at any position.
        spec fn interrupts(&self) -> nat;

        fn wait4(&mut self, number: u32, pid: i32, status: &mut Option<i32>,
                 flags: u32, usage: usize) -> (raw: i64)
            requires number == WAIT4, valid_flags(flags), usage == 0, *old(status) is None,
                pid > 0, pid == old(self).owner().1,
            ensures final(self).owner() == old(self).owner(), wake::same_configuration(old(self),final(self)),
                wake::undrained(old(self).schedule(), final(self).schedule()),
                final(self).chronology() == old(self).chronology().push(Observation::Wait(Attempt {
                    owner: old(self).owner(), flags, raw, status: *final(status),
                    at: final(self).chronology().last()->Wait_0.at,
                })),
                sample(old(self).schedule(), final(self).schedule(), final(self).chronology().last()->Wait_0),
                needs_interrupt_bound(flags,old(self).schedule())
                    ==> retry_step(raw,old(self).interrupts(),final(self).interrupts());
    }

    pub(super) open spec fn last_wait(events: Seq<Observation>) -> Attempt {
        events.last()->Wait_0
    }

    pub(super) closed spec fn retrying(flags: u32) -> bool { flags == FLAGS || flags == 0 }
    pub(super) closed spec fn valid_flags(flags: u32) -> bool { retrying(flags) || flags == 1 }
    pub(super) closed spec fn needs_interrupt_bound(flags: u32, start: Schedule) -> bool {
        retrying(flags) && start.waitable_at <= start.now
    }

    spec fn interrupted(log: Seq<Observation>, lo: int, hi: int) -> bool {
        forall|i: int| lo <= i < hi ==> (#[trigger] log[i] matches Observation::Wait(a) && a.raw == -(EINTR as i64))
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
    requires pid > 0, pid == old(io).owner().1, valid_flags(waitopts),
    ensures final(io).owner() == old(io).owner(), wake::same_configuration(old(io),final(io)), wake::undrained(old(io).schedule(), final(io).schedule()),
        final(io).chronology() == old(io).chronology().push(Observation::Wait(last_wait(final(io).chronology()))),
        sample(old(io).schedule(), final(io).schedule(), last_wait(final(io).chronology())),
        last_wait(final(io).chronology()).owner == old(io).owner(), last_wait(final(io).chronology()).flags == waitopts,
        r == receipt(last_wait(final(io).chronology())),
        r == Err(EINTR) && needs_interrupt_bound(waitopts,old(io).schedule())
            ==> final(io).interrupts() < old(io).interrupts(),
)]
fn wait4<I: Kernel>(io: &mut I, pid: i32, waitopts: u32) -> Reply<i32> {
    include!(concat!(env!("RUSTIX_WAIT"), "/wait4.rs"))
}

#[verus_spec(r =>
    requires old(io).owner().1 > 0, pid == Some(old(io).owner().1), valid_flags(waitopts),
    ensures final(io).owner() == old(io).owner(), wake::same_configuration(old(io),final(io)), wake::undrained(old(io).schedule(), final(io).schedule()),
        final(io).chronology() == old(io).chronology().push(Observation::Wait(last_wait(final(io).chronology()))),
        sample(old(io).schedule(), final(io).schedule(), last_wait(final(io).chronology())),
        last_wait(final(io).chronology()).owner == old(io).owner(), last_wait(final(io).chronology()).flags == waitopts,
        r == receipt(last_wait(final(io).chronology())),
        r == Err(EINTR) && needs_interrupt_bound(waitopts,old(io).schedule())
            ==> final(io).interrupts() < old(io).interrupts(),
)]
fn waitpid<I: Kernel>(io: &mut I, pid: Option<i32>, waitopts: u32) -> Reply<i32> {
    include!(concat!(env!("RUSTIX_WAIT"), "/waitpid.rs"))
}

verus! {
    proof fn carry(start:Seq<Observation>, before:Seq<Observation>, log:Seq<Observation>, owner:(int,i32))
        requires wake::prefix(start,before), retiring(start,before,owner,before.len() as int),
            complete(before,log,owner,0),
        ensures wake::prefix(start,log), start.len() < log.len(), retiring(start,log,owner,log.len()-1),
    {
        wake::prefix_transitive(start,before,log);
        assert forall|i:int| start.len() <= i < log.len()-1 implies (#[trigger] log[i] matches Observation::Wait(a)
            && a.owner == owner && a.flags == 0 && continues(a)) by {
            if i < before.len() { assert(before[i] == log[i]); }
        }
    }

    proof fn finish(boot: Schedule, begin: Schedule, end: Schedule, a: Attempt)
        requires wake::undrained(boot,begin), wake::undrained(begin,end), sample(begin,end,a),
        ensures sample(boot,end,a), wait_timing(boot,end,child::interpreted(a.owner.1, as_error(receipt(a)))),
    { wake::undrained_chain(boot,begin,end); }

    // A blocking reap may retry an interruption or pass over a status
    // other than an exit. It may never skip its first terminal word or error.
    pub(super) open spec fn continues(a: Attempt) -> bool {
        a.raw == -(EINTR as i64) || a.raw == a.owner.1 &&
            (a.status matches Some(word) && (child::decoded(word) matches Some(state) && !(state is Exited)))
    }

    spec fn retiring(prior: Seq<Observation>, log: Seq<Observation>, owner: (int,i32), end: int) -> bool {
        forall|i:int| prior.len() <= i < end ==> (#[trigger] log[i] matches Observation::Wait(a)
            && a.owner == owner && a.flags == 0 && continues(a))
    }

    pub(super) closed spec fn reaping(prior: Seq<Observation>, log: Seq<Observation>, owner: (int,i32)) -> bool {
        &&& wake::prefix(prior,log) && prior.len() < log.len()
        &&& retiring(prior,log,owner,log.len()-1)
        &&& log.last() matches Observation::Wait(a) && a.owner == owner && a.flags == 0 && valid_poll(a) && !continues(a)
    }

    pub(super) proof fn poll_abi()
        ensures FLAGS==11, EINTR==4,
    { assert(FLAGS==11) by(compute); }

    pub(super) proof fn reap_events(prior:Seq<Observation>,log:Seq<Observation>,owner:(int,i32))
        requires reaping(prior,log,owner),
        ensures wake::prefix(prior,log), prior.len()<log.len(),
            forall|i:int| prior.len()<=i<log.len() ==> (#[trigger] log[i] matches Observation::Wait(w)
                && w.owner==owner && w.flags==0 && (owner.1>0 ==> valid_poll(w))
                && (continues(w) == (i+1<log.len()))),
    {}

    pub(super) proof fn poll_events(prior:Seq<Observation>,log:Seq<Observation>,owner:(int,i32))
        requires complete(prior,log,owner,FLAGS),
        ensures wake::prefix(prior,log), prior.len()<log.len(),
            log.last()->Wait_0.raw>0 ==> log.last()->Wait_0.status is Some,
            log.last()->Wait_0.raw != -4,
            forall|i:int| prior.len()<=i<log.len() ==> (#[trigger] log[i] matches Observation::Wait(w)
                && w.owner==owner && w.flags==FLAGS && valid_poll(w) && (i+1<log.len() ==> w.raw == -4)),
    {}

    pub(super) open spec fn valid_poll(w:Attempt)->bool {
        &&& -4095<=w.raw
        &&& w.raw>0 ==> w.raw==w.owner.1 && (w.status matches Some(word) && child::decoded(word) is Some)
    }

    pub(super) closed spec fn complete(prior: Seq<Observation>, log: Seq<Observation>, owner: (int,i32), flags: u32) -> bool {
        &&& log.len() > prior.len()
        &&& wake::prefix(prior,log)
        &&& interrupted(log, prior.len() as int, log.len() - 1)
        &&& forall|i: int| prior.len() <= i < log.len()
            ==> (#[trigger] log[i] matches Observation::Wait(a) && a.owner == owner && a.flags == flags)
        &&& last_wait(log).raw != -(EINTR as i64) && valid_poll(last_wait(log))
    }
}

#[verus_spec(r =>
    requires old(io).owner().1 > 0, pid == Some(old(io).owner().1), retrying(flags),
    ensures final(io).owner() == old(io).owner(), wake::same_configuration(old(io),final(io)),
        complete(old(io).chronology(), final(io).chronology(), old(io).owner(), flags),
        final(io).chronology().last() is Wait,
        flags == 0 ==> r != Ok(None),
        r == receipt(last_wait(final(io).chronology())),
        sample(old(io).schedule(),final(io).schedule(),last_wait(final(io).chronology())),
        last_wait(final(io).chronology()).owner == old(io).owner(), last_wait(final(io).chronology()).flags == flags,
        wait_timing(old(io).schedule(), final(io).schedule(), child::interpreted(old(io).owner().1, as_error(r))),
        timed(old(io).chronology().len(),final(io).chronology(),old(io).schedule(),final(io).schedule()),
)]
fn retry_on_intr<I: Kernel>(io: &mut I, pid: Option<i32>, flags: u32) -> Reply<i32> {
    proof_decl! { let ghost initial = io.chronology(); let ghost boot = io.schedule(); }
    #[verus_spec(
        invariant initial == old(io).chronology(), boot == old(io).schedule(),
            io.owner() == old(io).owner(), io.owner().1 > 0, pid == Some(io.owner().1), retrying(flags),
            wake::undrained(boot, io.schedule()), wake::prefix(initial, io.chronology()), wake::same_configuration(old(io),io),
            timed(initial.len(),io.chronology(),boot,io.schedule()),
            interrupted(io.chronology(), initial.len() as int, io.chronology().len() as int),
            forall|i: int| initial.len() <= i < io.chronology().len()
                ==> (#[trigger] io.chronology()[i] matches Observation::Wait(a)
                    && a.owner == old(io).owner() && a.flags == flags),
        decreases io.schedule().to_exit(), io.interrupts(),
    )]
    loop {
        proof_decl! { let ghost prior = io.chronology(); let ghost start = io.schedule(); }
        let observed = waitpid(io, pid, flags);
        proof! {
            let log = io.chronology();
            wake::undrained_chain(boot, start, io.schedule());
            finish(boot, start, io.schedule(), last_wait(log));
            assert(log.len() == prior.len() + 1);
            assert(log.drop_last() =~= prior);
            assert forall|i: int| 0 <= i < prior.len() implies #[trigger] log[i] == prior[i] by {}
            extend(initial.len(),prior,log,boot,start,io.schedule());
            assert forall|i: int| 0 <= i < initial.len() implies #[trigger] log[i] == initial[i] by {
                assert(log[i] == prior[i]);
            }
            assert forall|i: int| initial.len() <= i < prior.len()
                implies (#[trigger] log[i] matches Observation::Wait(a) && a.raw == -(EINTR as i64)) by {
                assert(log[i] == prior[i]);
            }
            assert forall|i: int| initial.len() <= i < log.len()
                implies (#[trigger] log[i] matches Observation::Wait(a) && a.owner == io.owner() && a.flags == flags) by {
                if i < prior.len() { assert(log[i] == prior[i]); }
                else { assert(log[i] == log.last()); }
            }
            assert(wait_timing(boot, io.schedule(), child::interpreted(io.owner().1, as_error(observed))));
            if observed != Err(EINTR) {
                assert(last_wait(log).raw != -(EINTR as i64));
                assert(complete(initial, log, io.owner(), flags));
            }
        }
        include!(concat!(env!("RUSTIX_WAIT"), "/retry.rs"));
    }
}

#[verus_spec(r =>
    requires 0 < child_id <= i32::MAX, child_id as i32 == old(io).owner().1,
    ensures final(io).owner() == old(io).owner(), wake::same_configuration(old(io),final(io)),
        complete(old(io).chronology(), final(io).chronology(), old(io).owner(), FLAGS),
        crate::supervision::outside_stop(old(io).chronology(),final(io).chronology()),
        match child::interpreted(old(io).owner().1,r) {
            Ok(Child::Continued) => true,
            Ok(Child::Stopped(_)) => current(final(io).chronology(),old(io).chronology().len()-1,Slot::Request),
            _ => current(final(io).chronology(),old(io).chronology().len()-1,Slot::Request)
                && current(final(io).chronology(),old(io).chronology().len()-1,Slot::Stop),
        },
        wake::prefix(old(io).chronology(), final(io).chronology()),
        final(io).chronology().last() is Wait,
        final(io).chronology().len() > old(io).chronology().len(),
        r == as_error(receipt(last_wait(final(io).chronology()))),
        sample(old(io).schedule(),final(io).schedule(),last_wait(final(io).chronology())),
        ({
            let last = last_wait(final(io).chronology());
            &&& last.owner == old(io).owner() && last.flags == FLAGS
            &&& r is Ok ==> last.raw >= 0
            &&& last.raw > 0 ==> last.raw == old(io).owner().1 && last.status is Some
            &&& child::interpreted(old(io).owner().1,r) matches Ok(Child::Stopped(signal)) ==>
                last.raw == old(io).owner().1 && (last.status matches Some(word)
                    && child::decoded(word) == Some(Child::Stopped(signal)))
        }),
        child::interpreted(old(io).owner().1,r) matches Ok(Child::Exited(status)) ==>
            consumed(last_wait(final(io).chronology()),old(io).owner(),FLAGS,status)
            && reaped_at(final(io).chronology(),final(io).schedule(),status),
        wait_timing(old(io).schedule(), final(io).schedule(), child::interpreted(old(io).owner().1, r)),
        timed(old(io).chronology().len(),final(io).chronology(),old(io).schedule(),final(io).schedule()),
)]
pub(super) fn native_wait<I: Kernel>(io: &mut I, child_id: u32) -> Reply<Error> {
    include!(concat!(env!("RUSTIX_WAIT"), "/native.rs"))
}

#[verus_spec(r =>
    requires 0 < child_id <= i32::MAX, child_id as i32 == old(io).owner().1,
    ensures final(io).owner() == old(io).owner(), wake::same_configuration(old(io),final(io)),
        final(io).chronology() == old(io).chronology().push(Observation::Wait(last_wait(final(io).chronology()))),
        last_wait(final(io).chronology()).owner == old(io).owner(),
        last_wait(final(io).chronology()).flags == 1, valid_poll(last_wait(final(io).chronology())),
        forall|slot:Slot| #[trigger] current(final(io).chronology(),old(io).chronology().len()-1,slot),
        r matches Err(error) ==> failed_at(final(io).chronology(),final(io).schedule(),error),
        r matches Ok(Some(status)) ==> reaped_at(final(io).chronology(),final(io).schedule(),status)
            && consumed(last_wait(final(io).chronology()),old(io).owner(),1,status),
        wake::undrained(old(io).schedule(), final(io).schedule()),
        r == match child::interpreted(old(io).owner().1, as_error(receipt(last_wait(final(io).chronology())))) {
            Ok(Child::Exited(status)) => Ok(Some(status)),
            Ok(_) => Ok(None),
            Err(error) => Err(error),
        },
        timed(old(io).chronology().len(),final(io).chronology(),old(io).schedule(),final(io).schedule()),
)]
pub(super) fn cleanup_probe<I: Kernel>(
    io: &mut I,
    child_id: u32,
) -> Result<Option<child::WaitStatus>, Error> {
    proof! { assert(FLAGS != 1) by(compute); }
    include!(concat!(env!("RUSTIX_WAIT"), "/cleanup-probe.rs"))
}

#[verus_spec(r =>
    requires 0 < child_id <= i32::MAX, child_id as i32 == old(io).owner().1,
    ensures wake::undrained(old(io).schedule(), final(io).schedule()),
        final(io).owner() == old(io).owner(), wake::same_configuration(old(io),final(io)),
        final(io).chronology().len() > old(io).chronology().len(), wake::prefix(old(io).chronology(),final(io).chronology()),
        final(io).chronology().last() is Wait,
        last_wait(final(io).chronology()).owner == old(io).owner(),
        last_wait(final(io).chronology()).flags == 0,
        forall|slot:Slot| #[trigger] current(final(io).chronology(),old(io).chronology().len()-1,slot),
        reaping(old(io).chronology(),final(io).chronology(),old(io).owner()),
        r matches Ok(status) ==> reaped_at(final(io).chronology(),final(io).schedule(),status)
            && consumed(last_wait(final(io).chronology()),old(io).owner(),0,status),
        r matches Err(error) ==> failed_at(final(io).chronology(),final(io).schedule(),error),
        timed(old(io).chronology().len(),final(io).chronology(),old(io).schedule(),final(io).schedule()),
)]
pub(super) fn cleanup_reap<I: Kernel>(
    io: &mut I,
    child_id: u32,
) -> Result<child::WaitStatus, Error> {
    proof! { assert(FLAGS != 0) by(compute); }
    let pid = pid_from_child(child_id);
    proof_decl! { let ghost boot = io.schedule(); let ghost start = io.chronology(); }
    #[verus_spec(
        invariant io.owner().1 > 0, io.owner() == old(io).owner(), pid == io.owner().1, FLAGS != 0,
            boot == old(io).schedule(), start == old(io).chronology(),
            timed(start.len(),io.chronology(),boot,io.schedule()),
            retiring(start,io.chronology(),io.owner(),io.chronology().len() as int),
            wake::undrained(boot,io.schedule()), wake::prefix(start,io.chronology()), wake::same_configuration(old(io),io),
        decreases io.schedule().to_exit(),
    )]
    loop {
        proof_decl! { let ghost before = io.schedule(); let ghost prior = io.chronology(); }
        include!(concat!(env!("RUSTIX_WAIT"), "/cleanup-loop.rs"));
        proof! {
            let log = io.chronology();
            assert(log[log.len()-1] == log.last());
            assert(continues(last_wait(log)));
        }
    }
}
