//! Compose Rustix wait receipts and the supervisor’s observation history.

use crate::child::{self, Child, InvalidWait, WaitError, WaitStatus};
use crate::reap;
use crate::supervision::{Slot, current, wait_timing};
use crate::waiting::{self, BlockingWait};
use crate::wake::{self, Observation, Schedule, Scheduled, Timeline};
use vstd::prelude::*;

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

    // The pinned Rustix Linux adapter supplies these contracts. Pid/WaitStatus
    // preserve the child ID and full wait word. Errno converts without loss.
    pub(super) trait Kernel: Timeline {
        fn probe(&mut self, pid: i32) -> (r: Reply<Error>)
            requires pid > 0, pid == old(self).owner().1,
            ensures final(self).owner() == old(self).owner(), wake::same_configuration(old(self),final(self)),
                wake::undrained(old(self).schedule(),final(self).schedule()),
                final(self).chronology() == old(self).chronology().push(Observation::Wait(last_wait(final(self).chronology()))),
                sample(old(self).schedule(),final(self).schedule(),last_wait(final(self).chronology())),
                last_wait(final(self).chronology()).owner == old(self).owner(),
                last_wait(final(self).chronology()).flags == 1,
                r == as_error(receipt(last_wait(final(self).chronology()))),
                timed(old(self).chronology().len(),final(self).chronology(),old(self).schedule(),final(self).schedule());

        // retry_on_intr does not return until the first non-EINTR outcome.
        // A returning prefix needs finite interruptions. Blocking completion
        // also needs a terminal or failed wait at the platform boundary.
        fn retrying_wait(&mut self, pid: i32, flags: u32) -> (r: Reply<Error>)
            requires pid > 0, pid == old(self).owner().1, flags == FLAGS || flags == 0,
            ensures final(self).owner() == old(self).owner(), wake::same_configuration(old(self),final(self)),
                wake::undrained(old(self).schedule(),final(self).schedule()),
                complete(old(self).chronology(),final(self).chronology(),old(self).owner(),flags),
                final(self).chronology().last() is Wait,
                r == as_error(receipt(last_wait(final(self).chronology()))),
                sample(old(self).schedule(),final(self).schedule(),last_wait(final(self).chronology())),
                last_wait(final(self).chronology()).owner == old(self).owner(),
                last_wait(final(self).chronology()).flags == flags,
                timed(old(self).chronology().len(),final(self).chronology(),old(self).schedule(),final(self).schedule());
    }

    impl<I: Kernel> BlockingWait for I {
        type Pid = i32;
        type Error = Error;
        type Frame = I;

        closed spec fn timeline(&self) -> I { *self }
        closed spec fn pid(child: i32) -> i32 { child }

        fn raw(child: i32) -> i32 { child }

        fn blocking(&mut self, child: i32) -> Reply<Error> {
            self.retrying_wait(child,0)
        }
    }

    pub(super) open spec fn last_wait(events: Seq<Observation>) -> Attempt {
        events.last()->Wait_0
    }

    pub(super) closed spec fn retrying(flags: u32) -> bool { flags == FLAGS || flags == 0 }
    pub(super) closed spec fn valid_flags(flags: u32) -> bool { retrying(flags) || flags == 1 }

    pub(super) closed spec fn interrupted(log: Seq<Observation>, lo: int, hi: int) -> bool {
        forall|i: int| lo <= i < hi ==> (#[trigger] log[i] matches Observation::Wait(a) && a.raw == -(EINTR as i64))
    }
}

verus! {
    pub(super) proof fn carry(start:Seq<Observation>, before:Seq<Observation>, log:Seq<Observation>, owner:(int,i32))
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

    // A blocking reap may retry an interruption or pass over a status
    // other than an exit. It may never skip its first terminal word or error.
    pub(super) open spec fn continues(a: Attempt) -> bool {
        a.raw == -(EINTR as i64) || a.raw == a.owner.1 &&
            (a.status matches Some(word) && (child::decoded(word) matches Some(state) && !(state is Exited)))
    }

    pub(super) open spec fn retiring(prior: Seq<Observation>, log: Seq<Observation>, owner: (int,i32), end: int) -> bool {
        forall|i:int| prior.len() <= i < end ==> (#[trigger] log[i] matches Observation::Wait(a)
            && a.owner == owner && a.flags == 0 && continues(a))
    }

    pub(super) open spec fn reaping(prior: Seq<Observation>, log: Seq<Observation>, owner: (int,i32)) -> bool {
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

    pub(super) open spec fn complete(prior: Seq<Observation>, log: Seq<Observation>, owner: (int,i32), flags: u32) -> bool {
        &&& log.len() > prior.len()
        &&& wake::prefix(prior,log)
        &&& interrupted(log, prior.len() as int, log.len() - 1)
        &&& forall|i: int| prior.len() <= i < log.len()
            ==> (#[trigger] log[i] matches Observation::Wait(a) && a.owner == owner && a.flags == flags)
        &&& last_wait(log).raw != -(EINTR as i64) && valid_poll(last_wait(log))
    }
}

#[verus_spec(r =>
    requires child_id > 0, child_id == old(io).owner().1,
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
pub(super) fn native_wait<I: Kernel>(io: &mut I, child_id: i32) -> Reply<Error> {
    io.retrying_wait(child_id, FLAGS)
}

#[verus_spec(r =>
    requires child_id > 0, child_id == old(io).owner().1,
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
    child_id: i32,
) -> Result<Option<child::WaitStatus>, Error> {
    proof! { assert(FLAGS != 1) by(compute); }
    let observed = io.probe(child_id);
    reap::terminal(child_id, observed)
}

#[verus_spec(r =>
    requires child_id > 0, child_id == old(io).owner().1,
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
    child_id: i32,
) -> Result<child::WaitStatus, Error> {
    waiting::reap(io, child_id)
}
