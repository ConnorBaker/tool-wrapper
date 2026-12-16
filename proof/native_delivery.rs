//! Translate a returning synchronous Linux signal observation into supervision state.

use crate::native_commit::Abi;
use crate::native_fcntl::Target;
use crate::native_task::Current;
pub(super) use crate::signals::Mask;
use crate::supervision::{Delivery, SignalKind, Slot, current};
use crate::wake::{self, Notice, Observation as ChildObservation, Schedule, Scheduled, Timeline};
use vstd::prelude::*;

pub(super) type Receipt = Result<Notice<Delivery<i32>>, i32>;
type NativeSample = Result<Option<(i32, i32, bool)>, i32>;

verus! {
    pub(super) const SIG_BLOCK: i32 = 0;
    pub(super) const SIG_UNBLOCK: i32 = 1;
    pub(super) const SIG_SETMASK: i32 = 2;
    pub(super) const SIGABRT: i32 = 6;

    #[derive(Clone, Copy)]
    pub(super) enum Libc { Gnu, Musl }

    pub(super) open spec fn watched() -> ISet<i32> {
        ISet::new(|n: i32| matches!(n, 1 | 2 | 3 | 10 | 12 | 15 | 17 | 18 | 20 | 21 | 22))
    }

    spec fn prefix(numbers: Seq<i32>, count: nat) -> u64
        decreases count,
    {
        if count == 0 { 0 }
        else { prefix(numbers,(count - 1) as nat) | (1u64 << ((numbers[count - 1] - 1) as u32)) }
    }

    pub(super) open spec fn watched_mask() -> Mask { Mask { word: 0x3b4a07 } }

    proof fn complete_mask(numbers: Seq<i32>)
        requires numbers == seq![1,15,10,12,2,3,20,21,22,18,17],
        ensures prefix(numbers,11) == watched_mask().word, watched_mask().members() == watched(),
    {
        reveal_with_fuel(prefix,12);
        assert(prefix(seq![1,15,10,12,2,3,20,21,22,18,17],11) == 0x3b4a07u64) by (compute);
        assert(watched_mask().members() =~= watched()) by {
            assert forall|n: i32| watched_mask().members().contains(n) == watched().contains(n) by {
                if 1 <= n <= 64 {
                    let bit = (n - 1) as u32;
                    assert(((0x3b4a07u64 & (1u64 << bit)) != 0)
                        == (bit == 0 || bit == 1 || bit == 2 || bit == 9 || bit == 11
                            || bit == 14 || bit == 16 || bit == 17 || bit == 19 || bit == 20 || bit == 21))
                            by (bit_vector) requires bit < 64;
                }
            }
        }
    }

    pub(super) proof fn watched_mask_members()
        ensures watched_mask().members() == watched(),
    { complete_mask(seq![1,15,10,12,2,3,20,21,22,18,17]); }

    pub(super) open spec fn kind(n: i32) -> SignalKind {
        match n {
            20 | 21 | 22 => SignalKind::Stop(n),
            18 => SignalKind::Continue,
            2 | 3 => SignalKind::InterruptOrQuit,
            _ => SignalKind::Other,
        }
    }

    pub(super) struct Request {
        pub(super) number: u32,
        pub(super) mask: Mask,
        pub(super) timeout: usize,
        pub(super) bytes: usize,
    }

    pub(super) struct Attempt {
        pub(super) request: Request,
        pub(super) raw: i64,
        pub(super) code: Option<i32>,
    }

    pub(super) open spec fn opcode(abi: Abi) -> u32 {
        if abi is Arm { 137 } else { 128 }
    }

    pub(super) open spec fn request(abi: Abi, mask: Mask) -> Request {
        Request { number: opcode(abi), mask, timeout: 0, bytes: 8 }
    }

    pub(super) closed spec fn notice(o: Attempt) -> Receipt {
        if o.raw < 0 {
            if o.raw == -(wake::INTERRUPTED as i64) { Ok(Notice::Retry) } else { Err((-o.raw) as i32) }
        } else if o.raw == 17 {
            Ok(Notice::ChildChanged)
        } else {
            let n = o.raw as i32;
            Ok(Notice::Signal(Delivery { signal: n, kind: kind(n), from_kernel: o.code == Some(128) }))
        }
    }

    pub(super) proof fn interruption(o:Attempt)
        ensures notice(o) is Ok <==> o.raw>=0 || o.raw == -4,
    {}

    // A positive number is in the watched set, with initialized siginfo.
    pub(super) open spec fn answer(o: Attempt) -> bool {
        if o.raw < 0 { -4095 <= o.raw && o.code is None }
        else { o.raw <= 64 && watched().contains(o.raw as i32) && o.code is Some }
    }

    // A non-EINTR failure need not identify a possibly dequeued signal.
    pub(super) closed spec fn sample(before: Schedule, after: Schedule, o: Attempt) -> bool {
        &&& answer(o)
        &&& if o.raw == 17 { wake::consumed(before,after) }
            else if o.raw > 0 || o.raw == -(wake::INTERRUPTED as i64) { wake::undrained(before,after) }
            else { wake::advances(before,after) }
    }

    pub(super) open spec fn native_sample(o: Attempt) -> NativeSample {
        if o.raw < 0 { Err((-o.raw) as i32) }
        else { Ok(Some((o.raw as i32,o.raw as i32,o.code == Some(128)))) }
    }

    pub(super) trait Receiver: crate::native_stop::Kernel {
        // A returning sigwaitinfo and its errno or initialized siginfo read.
        // GNU exposes one attempt. Musl can consume a finite prefix of EINTR
        // attempts internally. Rustix names every signal in this watched set.
        fn wait_with_errno(&mut self, set:&Mask) -> (r:NativeSample)
            requires set.members() == watched(), wake::serviceable(old(self).schedule()),
            ensures final(self).owner() == old(self).owner(),
                wake::same_configuration(old(self),final(self)),
                returned(old(self).chronology(),signal_calls(final(self).chronology()),
                    request(old(self).target().abi(),*set),old(self).target()),
                trailing_errno(final(self).chronology()),
                sample(old(self).schedule(),final(self).schedule(),signal_calls(final(self).chronology()).last()->Receive_0),
                r == native_sample(signal_calls(final(self).chronology()).last()->Receive_0);
    }

    spec fn attempts(prior: Seq<ChildObservation>, log: Seq<ChildObservation>, call: Request, end: int) -> bool {
        forall|i: int| prior.len() <= i < end ==>
            (#[trigger] log[i] matches ChildObservation::Receive(a) && a.request == call && answer(a) && a.raw == -(wake::INTERRUPTED as i64))
    }

    pub(super) closed spec fn returned(prior: Seq<ChildObservation>, log: Seq<ChildObservation>, call: Request, target: Target) -> bool {
        &&& wake::prefix(prior,log)
        &&& prior.len() < log.len()
        &&& log.last() matches ChildObservation::Receive(attempt)
        &&& attempt.request == call && answer(attempt)
        &&& if target is Gnu { log.len() == prior.len() + 1 } else {
            attempts(prior,log,call,log.len() - 1) && attempt.raw != -(wake::INTERRUPTED as i64)
        }
    }

    pub(super) open spec fn trailing_errno(log: Seq<ChildObservation>) -> bool {
        let calls = signal_calls(log);
        let raw = calls.last()->Receive_0.raw;
        log =~= if raw < 0 { calls.push(ChildObservation::ReadErrno((-raw) as i32)) } else { calls }
    }

    // A musl EINTR is internal. GNU returns it to the wrapper, which reads errno
    // exactly once on any failed libc return. No earlier errno is read.
    pub(super) open spec fn receive_events(prior: Seq<ChildObservation>, log: Seq<ChildObservation>,
        call: Request, target: Target) -> bool {
        let calls = signal_calls(log);
        &&& call == request(crate::native_task::HOST,call.mask) && call.mask.members() == watched()
        &&& wake::prefix(prior,log) && prior.len() < calls.len() && calls.last() is Receive
        &&& trailing_errno(log)
        &&& forall|i:int| prior.len() <= i < calls.len() ==>
            (#[trigger] log[i] matches ChildObservation::Receive(a) && a.request == call && answer(a)
                && (i+1 < calls.len() <==> target is Musl && a.raw == -4))
    }

    pub(super) proof fn last_error(log: Seq<ChildObservation>,e:i32)
        requires trailing_errno(log), signal_calls(log).last() is Receive,
            log.last()==ChildObservation::ReadErrno(e), notice(signal_calls(log).last()->Receive_0) is Err,
        ensures notice(signal_calls(log).last()->Receive_0)==Err(e),
    {}

    pub(super) proof fn receive_history(prior: Seq<ChildObservation>, log: Seq<ChildObservation>,
        call: Request, target: Target)
        requires call == request(crate::native_task::HOST,call.mask), call.mask.members() == watched(),
            returned(prior,signal_calls(log),call,target), trailing_errno(log),
        ensures receive_events(prior,log,call,target),
    {
        let calls = signal_calls(log);
        assert(wake::prefix(calls,log));
        wake::prefix_transitive(prior,calls,log);
    }

    // Only the final successful signal wait can contribute a delivery.
    pub(super) proof fn arrivals(prior:Seq<ChildObservation>, log:Seq<ChildObservation>, call:Request,
        target:Target, result:Receipt)
        requires call==request(crate::native_task::HOST,call.mask), call.mask.members()==watched(),
            returned(prior,signal_calls(log),call,target), trailing_errno(log),
            result==notice(signal_calls(log).last()->Receive_0),
        ensures receive_events(prior,log,call,target),
            result is Err || result == Ok(Notice::ChildChanged) ==> wake::may_drain(prior.len(),log),
            crate::routing::arrival(prior,log,target,match result { Ok(Notice::Signal(d))=>Some(d), _=>None }),
    {
        receive_history(prior,log,call,target);
        assert(log[prior.len() as int]->Receive_0.request==call);
        reveal(wake::may_drain);
        assert(log[signal_calls(log).len()-1] == signal_calls(log).last());
    }

    pub(super) closed spec fn signal_calls(log: Seq<ChildObservation>) -> Seq<ChildObservation> {
        if log.last() is ReadErrno { log.drop_last() } else { log }
    }

}

verus! {
    pub(super) open spec fn admitted(libc: Libc, number: i32) -> bool {
        1 <= number <= 64 && number != 32 && number != 33 && (libc is Gnu || number != 34)
    }

    pub(super) fn sigemptyset(_libc: Libc, mask: &mut Mask)
        ensures final(mask).word == 0, final(mask).members() == ISet::<i32>::empty(),
    {
        mask.word = 0;
        proof { mask.empty(); }
    }

    pub(super) fn musl_reserved(number: i32) -> (r: bool)
        ensures r == (32 <= number <= 34),
    {
        32 <= number && number <= 34
    }

    pub(super) fn add_if_admitted(libc: Libc, mask: &mut Mask, number: i32) -> (r: bool)
        ensures r == admitted(libc,number), final(mask).members() == if r {
            old(mask).members().insert(number)
        } else { old(mask).members() },
    {
        if !(1 <= number && number <= 64 && number != 32 && number != 33
            && (matches!(libc,Libc::Gnu) || number != 34)) {
            return false;
        }
        sigaddset(libc,mask,number);
        true
    }

    pub(super) fn sigaddset(libc: Libc, mask: &mut Mask, number: i32)
        requires admitted(libc,number),
        ensures final(mask).word == old(mask).word | (1u64 << ((number - 1) as u32)),
            final(mask).members() == old(mask).members().insert(number),
    {
        let before = mask.word;
        mask.word |= 1u64 << ((number - 1) as u32);
        proof {
            assert(mask.members() =~= old(mask).members().insert(number)) by {
                assert forall|n:i32| mask.members().contains(n) == old(mask).members().insert(number).contains(n) by {
                    if 1 <= n <= 64 {
                        let bit = (n - 1) as u32;
                        let added = (number - 1) as u32;
                        assert((((before | (1u64 << added)) & (1u64 << bit)) != 0)
                            == (((before & (1u64 << bit)) != 0) || bit == added)) by (bit_vector)
                            requires bit < 64, added < 64;
                    }
                }
            }
        }
    }

    fn watched_signals(libc: Libc) -> (r:Mask)
        ensures r == watched_mask(), r.members() == watched(),
    {
        let mut set = Mask { word: 0 };
        let members = wake::WATCHED.members();
        let mut i = 0;
        while i < members.len()
            invariant i <= members.len(), members@ == seq![1,15,10,12,2,3,20,21,22,18,17],
                set.word == prefix(members@,i as nat),
                forall|j:int| 0 <= j < members.len() ==> 1 <= #[trigger] members@[j] < 32,
            decreases members.len() - i,
        {
            let number = members[i];
            sigaddset(libc,&mut set,number);
            i += 1;
        }
        proof { complete_mask(members@); }
        set
    }
}

#[verus_spec(r =>
    requires watched_set.members() == watched(), wake::offered(old(io).schedule()),
    ensures final(io).owner() == old(io).owner(), wake::same_configuration(old(io),final(io)),
        wake::prefix(old(io).chronology(),final(io).chronology()),
        crate::supervision::outside_stop(old(io).chronology(),final(io).chronology()),
        current(final(io).chronology(),old(io).chronology().len()-1,Slot::Stop),
        !(r matches Ok(Notice::Signal(d)) && (d.kind is Stop || d.kind is Continue))
            ==> current(final(io).chronology(),old(io).chronology().len()-1,Slot::Request),
        old(io).chronology().len() < final(io).chronology().len(),
        final(io).chronology()[old(io).chronology().len() as int] is Receive,
        ({
            let received = signal_calls(final(io).chronology());
            let observed = received.last()->Receive_0;
            &&& received.len() > 0 && received.last() is Receive
            &&& returned(old(io).chronology(),received,request(old(io).target().abi(),*watched_set),old(io).target())
            &&& trailing_errno(final(io).chronology())
            &&& r == notice(observed)
            &&& (r matches Ok(Notice::Signal(_)) ==> observed.raw > 0)
        }),
        r matches Ok(Notice::Signal(d)) ==> final(io).chronology().len() > old(io).chronology().len()
            && (final(io).chronology().last() matches ChildObservation::Receive(attempt)
                && attempt.raw == d.signal && attempt.raw<=64 && watched().contains(d.signal)
                && attempt.code is Some && r == notice(attempt)),
        r matches Ok(Notice::Signal(d)) ==> d.kind == kind(d.signal),
        match r {
            Ok(Notice::ChildChanged) => wake::consumed(old(io).schedule(),final(io).schedule()),
            Ok(_) => wake::undrained(old(io).schedule(),final(io).schedule()),
            Err(_) => wake::advances(old(io).schedule(),final(io).schedule()),
        },
)]
pub(super) fn receive_signal<I: Receiver>(io: &mut I, watched_set: &Mask) -> Receipt {
    proof! { wake::waiting_gets_serviced(io.schedule()); }
    let sample = io.wait_with_errno(watched_set);
    let receipt = wake::received(sample);
    proof! {
        let before = old(io).chronology();
        let after = io.chronology();
        let calls = signal_calls(after);
        let observed = calls.last()->Receive_0;
        let target = old(io).target();
        let request = request(target.abi(),*watched_set);
        receive_history(before,after,request,target);
        assert(wake::prefix(before,after));
        assert(after[before.len() as int] is Receive);
        assert(receipt == notice(observed));
        assert forall|i:int| before.len() <= i < after.len() implies
            crate::supervision::ordinary(#[trigger] after[i])
            && !crate::supervision::replaces(after[i],Slot::Stop)
            && (!(receipt matches Ok(Notice::Signal(d)) && (d.kind is Stop || d.kind is Continue))
                ==> !crate::supervision::replaces(after[i],Slot::Request)) by {
            if i+1 < calls.len() {
                assert(after[i] is Receive);
                assert(after[i]->Receive_0.raw == -4);
            } else if i < calls.len() {
                assert(after[i] == calls.last());
            } else {
                assert(after[i] is ReadErrno);
            }
        }
    }
    receipt
}

use crate::inheritance::HookTarget;
use crate::launch::{self, Parent, Report, Stage, State};
use crate::signals::{self, SignalIo};

verus! {

pub(super) open spec fn getpid_opcode(arch: Abi) -> u32 {
    match arch { Abi::Arm => 172, Abi::X86 => 39 }
}

pub(super) trait ProcessId: crate::native_task::Participant {
    spec fn queries(&self) -> Seq<u32>;

    // Rustix returns the running caller's positive pid and preserves its identity.
    fn caller_pid(&mut self) -> (r: i32)
        ensures r == old(self).caller(), r > 0,
            final(self).queries() == old(self).queries().push(getpid_opcode(old(self).target().abi()));
}

pub(super) fn run_command<P, S, K>(
    parent: &mut P, mut command: P::Command, lease: Option<&<P::Command as HookTarget>::File>,
    signals: &mut S, kernel: &mut K, target:Target,
) -> (r: (Report<P::Error>,P::Command))
    where P: Parent<Mask = Mask, Signals = S>,
        S: SignalIo<Mask = Mask, Child = P::Action, Error = P::Error>,
        K: ProcessId,
    requires target == old(kernel).target(),
        old(parent).state() == (State { saved: None, stage: Stage::Initial }),
        old(signals).phase() == signals::Phase::Setup(watched_mask()), P::watches(watched_mask()),
        S::members(watched_mask()).contains(17),
        crate::inheritance::captured_bindings(command.captures(),old(parent).table()),
    ensures launch::session(old(parent),final(parent),&command,&r.1,lease,
            old(signals),final(signals),old(kernel).caller(),watched_mask(),r.0),
        final(kernel).queries() == old(kernel).queries().push(getpid_opcode(target.abi())),
{
    let libc = match target { Target::Gnu(_) => Libc::Gnu, Target::Musl(_) => Libc::Musl };
    let pid = kernel.caller_pid();
    let watched = watched_signals(libc);
    let report = launch::run(parent,&mut command,lease,signals,pid,&watched);
    (report,command)
}

}
