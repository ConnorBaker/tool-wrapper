//! Translate a returning synchronous Linux signal observation into supervision state.

use crate::native_commit::{Abi, musl_return};
use crate::native_fcntl::Target;
use crate::native_pipes::gnu_return;
pub(super) use crate::signals::Mask;
use crate::supervision::{Delivery, SignalKind, WatchedSignals};
use crate::wake::{self, Notice, Observation as ChildObservation, Schedule, Scheduled, Timeline};
use vstd::prelude::*;

include!(concat!(env!("NATIVE_DELIVERY"), "/constants.rs"));
include!(concat!(env!("NATIVE_DELIVERY"), "/rustix.rs"));
include!(concat!(env!("NATIVE_DELIVERY"), "/watched.rs"));

pub(super) type Receipt = Result<Notice<Delivery<i32>>, i32>;

verus! {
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
            if o.raw == -(EINTR as i64) { Ok(Notice::Retry) } else { Err((-o.raw) as i32) }
        } else if o.raw == 17 {
            Ok(Notice::ChildChanged)
        } else {
            let n = o.raw as i32;
            Ok(Notice::Signal(Delivery { signal: n, kind: kind(n), from_kernel: o.code == Some(128) }))
        }
    }

    // A positive number is in the watched set, with initialized siginfo.
    // Only dequeuing SIGCHLD can clear this blocked notification.
    pub(super) closed spec fn sample(before: Schedule, after: Schedule, o: Attempt) -> bool {
        &&& if o.raw < 0 { -4095 <= o.raw && o.code is None }
            else { o.raw <= 64 && watched().contains(o.raw as i32) && o.code is Some }
        &&& if o.raw == 17 { wake::consumed(before,after) }
            else if o.raw > 0 || o.raw == -(EINTR as i64) { wake::undrained(before,after) }
            else { wake::advances(before,after) }
    }

    pub(super) closed spec fn pending_errno(history: Seq<ChildObservation>) -> Option<i32> {
        match history.last() {
            ChildObservation::Receive(a) if history.len() > 0 && a.raw < 0 => Some((-a.raw) as i32),
            _ => None,
        }
    }

    pub(super) trait Receiver: crate::native_stop::Kernel {
        // Scoped drive premise for libc's internal EINTR loop. The syscall
        // may block until service, and foreign cancellation does not return.
        spec fn receive_interrupts(&self) -> nat;

        fn rt_sigtimedwait(&mut self, call: Request, info: &mut Option<i32>) -> (raw: i64)
            requires call == request(old(self).target().abi(),call.mask),
                call.mask.members() == watched(), *old(info) is None,
                wake::offered(old(self).schedule()),
            ensures final(self).chronology() == old(self).chronology().push(ChildObservation::Receive(Attempt {
                    request: call, raw, code: *final(info),
                })),
                sample(old(self).schedule(),final(self).schedule(),final(self).chronology().last()->Receive_0),
                final(self).owner() == old(self).owner(), final(self).target() == old(self).target(),
                wake::same_configuration(old(self),final(self)),
                old(self).target() is Musl && raw == -4 ==>
                    final(self).receive_interrupts() < old(self).receive_interrupts();

        // The pinned wrapper reads thread-local errno after the failed libc receipt.
        fn receive_errno(&mut self) -> (error: i32)
            requires pending_errno(old(self).chronology()) is Some,
            ensures pending_errno(old(self).chronology()) == Some(error),
                final(self).chronology() == old(self).chronology().push(ChildObservation::ReadErrno(error)),
                final(self).schedule() == old(self).schedule(), final(self).target() == old(self).target(),
                final(self).owner() == old(self).owner(), wake::same_configuration(old(self),final(self));
    }


    spec fn attempts(prior: Seq<ChildObservation>, log: Seq<ChildObservation>, call: Request, end: int) -> bool {
        forall|i: int| prior.len() <= i < end ==>
            (#[trigger] log[i] matches ChildObservation::Receive(a) && a.request == call && a.raw == -(EINTR as i64))
    }

    pub(super) closed spec fn returned(prior: Seq<ChildObservation>, log: Seq<ChildObservation>, call: Request, target: Target) -> bool {
        &&& wake::prefix(prior,log)
        &&& prior.len() < log.len()
        &&& log.last() matches ChildObservation::Receive(attempt)
        &&& attempt.request == call
        &&& if target is Gnu { log.len() == prior.len() + 1 } else {
            attempts(prior,log,call,log.len() - 1) && attempt.raw != -(EINTR as i64)
        }
    }

    spec fn signal_number(raw: i64) -> i32 { if raw < 0 { -1i32 } else { raw as i32 } }

    spec fn code(target: Target, value: Option<i32>) -> Option<i32> {
        if target is Gnu && value == Some(SI_TKILL) { Some(SI_USER) } else { value }
    }

    proof fn sample_after(a: Schedule, b: Schedule, c: Schedule, observed: Attempt)
        requires wake::undrained(a,b), sample(b,c,observed),
        ensures sample(a,c,observed),
    {
        if observed.raw == 17 {
            let at = choose|at: Schedule| #[trigger] wake::consumed_at(b,at,c);
            wake::undrained_chain(a,b,at);
            assert(wake::consumed_at(a,at,c));
        } else if observed.raw > 0 || observed.raw == -(EINTR as i64) {
            wake::undrained_chain(a,b,c);
        }
    }

    fn wait_opcode(abi: Abi) -> (nr: u32)
        ensures nr == opcode(abi),
    {
        match abi { Abi::Arm => WAIT_ARM, Abi::X86 => WAIT_X86 }
    }

    fn raw_receive<I: Receiver>(io: &mut I, number: u32, set: &Mask, info: &mut Option<i32>,
        timeout: usize, bytes: usize) -> (raw: i64)
        requires (Request { number, mask: *set, timeout, bytes }) == request(old(io).target().abi(),*set),
            set.members() == watched(), *old(info) is None, wake::offered(old(io).schedule()),
        ensures final(io).chronology() == old(io).chronology().push(ChildObservation::Receive(Attempt {
                request: request(old(io).target().abi(),*set), raw, code: *final(info),
            })),
            sample(old(io).schedule(),final(io).schedule(),final(io).chronology().last()->Receive_0),
            final(io).owner() == old(io).owner(), final(io).target() == old(io).target(),
            wake::same_configuration(old(io),final(io)),
            old(io).target() is Musl && raw == -(EINTR as i64) ==>
                final(io).receive_interrupts() < old(io).receive_interrupts(),
    {
        io.rt_sigtimedwait(Request { number, mask: *set, timeout, bytes },info)
    }

    fn gnu_sigtimedwait<I: Receiver>(io: &mut I, set: &Mask, info: &mut Option<i32>, timeout: usize)
        -> (result: i32)
        requires old(io).target() is Gnu, timeout == 0, set.members() == watched(),
            *old(info) is None, wake::offered(old(io).schedule()),
        ensures final(io).target() == old(io).target(), final(io).owner() == old(io).owner(),
            wake::same_configuration(old(io),final(io)),
            returned(old(io).chronology(),final(io).chronology(),request(old(io).target().abi(),*set),old(io).target()),
            sample(old(io).schedule(),final(io).schedule(),final(io).chronology().last()->Receive_0),
            result == signal_number(final(io).chronology().last()->Receive_0.raw),
            *final(info) == code(old(io).target(),final(io).chronology().last()->Receive_0.code),
    {
        let target = io.linux_target();
        let nr = wait_opcode(target.architecture());
        include!(concat!(env!("NATIVE_DELIVERY"), "/gnu-sigtimedwait.rs"))
    }

    fn musl_sigtimedwait<I: Receiver>(io: &mut I, set: &Mask, info: &mut Option<i32>, timeout: usize)
        -> (result: i32)
        requires old(io).target() is Musl, timeout == 0, set.members() == watched(),
            *old(info) is None, wake::offered(old(io).schedule()),
        ensures final(io).target() == old(io).target(), final(io).owner() == old(io).owner(),
            wake::same_configuration(old(io),final(io)),
            returned(old(io).chronology(),final(io).chronology(),request(old(io).target().abi(),*set),old(io).target()),
            sample(old(io).schedule(),final(io).schedule(),final(io).chronology().last()->Receive_0),
            result == signal_number(final(io).chronology().last()->Receive_0.raw),
            *final(info) == code(old(io).target(),final(io).chronology().last()->Receive_0.code),
    {
        let target = io.linux_target();
        let nr = wait_opcode(target.architecture());
        let ghost initial = io.chronology();
        let ghost boot = io.schedule();
        let ghost call = request(target.abi(),*set);
        loop
            invariant timeout == 0, *info is None, set.members() == watched(),
                target is Musl, target == old(io).target(), io.target() == target, nr == opcode(target.abi()),
                boot == old(io).schedule(), initial == old(io).chronology(), call == request(target.abi(),*set),
                io.owner() == old(io).owner(), wake::same_configuration(old(io),io),
                wake::offered(io.schedule()), wake::undrained(boot,io.schedule()),
                wake::prefix(initial,io.chronology()), attempts(initial,io.chronology(),call,io.chronology().len() as int),
            decreases io.receive_interrupts(),
        {
            let ghost before = io.schedule();
            let ghost prior = io.chronology();
            let raw = include!(concat!(env!("NATIVE_DELIVERY"), "/musl-sigtimedwait-call.rs"));
            proof {
                let log = io.chronology();
                let observed = log.last()->Receive_0;
                assert(wake::prefix(prior,log));
                wake::prefix_transitive(initial,prior,log);
                sample_after(boot,before,io.schedule(),observed);
                assert(attempts(initial,log,call,log.len() - 1)) by {
                    assert forall|i: int| initial.len() <= i < log.len() - 1 implies
                        (#[trigger] log[i] matches ChildObservation::Receive(a)
                            && a.request == call && a.raw == -(EINTR as i64)) by { assert(log[i] == prior[i]); }
                }
                if raw == -(EINTR as i64) {
                    wake::offered_later(before,io.schedule());
                    assert(attempts(initial,log,call,log.len() as int)) by {
                        assert forall|i: int| initial.len() <= i < log.len() implies
                            (#[trigger] log[i] matches ChildObservation::Receive(a)
                                && a.request == call && a.raw == -(EINTR as i64)) by {
                            if i == log.len() - 1 { assert(log[i] == log.last()); }
                        }
                    }
                } else {
                    assert(returned(initial,log,call,target));
                }
            }
            include!(concat!(env!("NATIVE_DELIVERY"), "/musl-sigtimedwait-complete.rs"));
        }
    }

    fn libc_wait<I: Receiver>(io: &mut I, set: &Mask, info: &mut Option<i32>) -> (result: i32)
        requires set.members() == watched(), *old(info) is None, wake::offered(old(io).schedule()),
        ensures final(io).target() == old(io).target(), final(io).owner() == old(io).owner(),
            wake::same_configuration(old(io),final(io)),
            returned(old(io).chronology(),final(io).chronology(),request(old(io).target().abi(),*set),old(io).target()),
            sample(old(io).schedule(),final(io).schedule(),final(io).chronology().last()->Receive_0),
            result == signal_number(final(io).chronology().last()->Receive_0.raw),
            *final(info) == code(old(io).target(),final(io).chronology().last()->Receive_0.code),
    {
        match io.linux_target() {
            Target::Gnu(_) => include!(concat!(env!("NATIVE_DELIVERY"), "/gnu-sigwaitinfo.rs")),
            Target::Musl(_) => include!(concat!(env!("NATIVE_DELIVERY"), "/musl-sigwaitinfo.rs")),
        }
    }

    pub(super) closed spec fn signal_calls(log: Seq<ChildObservation>) -> Seq<ChildObservation> {
        if log.last() is ReadErrno { log.drop_last() } else { log }
    }

}

#[verus_spec(
    ensures final(mask).word == 0, final(mask).members() == ISet::<i32>::empty(),
)]
pub(super) fn sigemptyset(libc: Libc, mask: &mut Mask) {
    match libc {
        Libc::Gnu => {
            include!(concat!(env!("NATIVE_DELIVERY"), "/gnu-empty.rs"));
        }
        Libc::Musl => {
            include!(concat!(env!("NATIVE_DELIVERY"), "/musl-empty.rs"));
        }
    }
    proof! { mask.empty(); }
}

verus! {
    pub(super) open spec fn admitted(libc: Libc, number: i32) -> bool {
        1 <= number <= 64 && number != 32 && number != 33 && (libc is Gnu || number != 34)
    }

    pub(super) fn musl_reserved(number: i32) -> (r: bool)
        requires 1 <= number < 127,
        ensures r == (32 <= number <= 34),
    {
        let offset = #[verifier::truncate] ((number - 32) as u32);
        assert((offset < 3) == (32 <= number <= 34)) by (bit_vector)
            requires 1 <= number < 127, offset == (#[verifier::truncate] ((number - 32) as u32));
        offset < 3
    }

    pub(super) fn add_if_admitted(libc: Libc, mask: &mut Mask, number: i32) -> (r: bool)
        requires 1 <= number < 127,
        ensures r == admitted(libc,number), final(mask).members() == if r {
            old(mask).members().insert(number)
        } else { old(mask).members() },
    {
        match libc {
            Libc::Gnu => { include!(concat!(env!("NATIVE_DELIVERY"), "/gnu-admit.rs")); },
            Libc::Musl => { include!(concat!(env!("NATIVE_DELIVERY"), "/musl-admit.rs")); },
        }
        sigaddset(libc,mask,number);
        true
    }
}

#[verus_spec(
    requires admitted(libc,number),
    ensures final(mask).word == old(mask).word | (1u64 << ((number - 1) as u32)),
        final(mask).members() == old(mask).members().insert(number),
)]
pub(super) fn sigaddset(libc: Libc, mask: &mut Mask, number: i32) {
    proof_decl! { let ghost before = mask.word; }
    match libc {
        Libc::Gnu => include!(concat!(env!("NATIVE_DELIVERY"), "/gnu-add.rs")),
        Libc::Musl => include!(concat!(env!("NATIVE_DELIVERY"), "/musl-add.rs")),
    }
    proof! {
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

#[verus_spec(r => ensures r == watched_mask(), r.members() == watched(),)]
fn watched_signals(libc: Libc) -> Mask {
    include!(concat!(env!("NATIVE_DELIVERY"), "/mask.rs"))
}

#[verus_spec(r =>
    requires watched().contains(number),
    ensures r == Some(number),
)]
fn named(number: i32) -> Option<i32> {
    include!(concat!(env!("NATIVE_DELIVERY"), "/named.rs"))
}

#[verus_spec(r => requires info is Some, ensures info == Some(r),)]
fn read_code(info: Option<i32>) -> i32 {
    info.unwrap()
}

#[verus_spec(r =>
    requires result < 0 ==> pending_errno(old(io).chronology()) is Some,
    ensures final(io).owner() == old(io).owner(), wake::same_configuration(old(io),final(io)),
        final(io).schedule() == old(io).schedule(), final(io).target() == old(io).target(),
        result < 0 ==> {
            let error = pending_errno(old(io).chronology())->Some_0;
            r == Err(error) && final(io).chronology() == old(io).chronology().push(ChildObservation::ReadErrno(error))
        },
        result >= 0 ==> r == Ok(()) && final(io).chronology() == old(io).chronology(),
)]
fn check_errno<I: Receiver>(io: &mut I, result: i32) -> Result<(), i32> {
    include!(concat!(env!("NATIVE_DELIVERY"), "/receive-errno.rs"))
}

#[verus_spec(r =>
    requires watched_set.members() == watched(), wake::offered(old(io).schedule()),
    ensures final(io).owner() == old(io).owner(), wake::same_configuration(old(io),final(io)),
        final(io).target() == old(io).target(), wake::prefix(old(io).chronology(),final(io).chronology()),
        ({
            let received = signal_calls(final(io).chronology());
            let observed = received.last()->Receive_0;
            &&& returned(old(io).chronology(),received,request(old(io).target().abi(),*watched_set),old(io).target())
            &&& final(io).chronology() == if observed.raw < 0 {
                received.push(ChildObservation::ReadErrno((-observed.raw) as i32))
            } else { received }
            &&& r == notice(observed)
            &&& (r matches Ok(Notice::Signal(_)) ==> observed.raw > 0)
        }),
        r matches Ok(Notice::Signal(d)) ==> final(io).chronology().len() > old(io).chronology().len()
            && (final(io).chronology().last() matches ChildObservation::Receive(attempt)
                && attempt.raw == d.signal && attempt.code is Some && r == notice(attempt)),
        r matches Ok(Notice::Signal(d)) ==> d.kind == kind(d.signal),
        match r {
            Ok(Notice::ChildChanged) => wake::consumed(old(io).schedule(),final(io).schedule()),
            Ok(_) => wake::undrained(old(io).schedule(),final(io).schedule()),
            Err(_) => wake::advances(old(io).schedule(),final(io).schedule()),
        },
)]
pub(super) fn receive_signal<I: Receiver>(io: &mut I, watched_set: &Mask) -> Receipt {
    include!(concat!(env!("NATIVE_DELIVERY"), "/receive.rs"))
}

use crate::inheritance::HookTarget;
use crate::launch::{self, ChildSetup, Parent, Report, Stage, State};
use crate::signals::{self, SignalIo};

verus! {

#[derive(Clone, Copy)]
pub(super) enum Architecture { Aarch64, X86_64 }

pub(super) fn platform(target:Target) -> (r:(Architecture,Libc))
    ensures r.0 == match target.abi() { Abi::Arm => Architecture::Aarch64, Abi::X86 => Architecture::X86_64 },
        r.1 == match target { Target::Gnu(_) => Libc::Gnu, Target::Musl(_) => Libc::Musl },
{
    let arch = match target.architecture() { Abi::Arm => Architecture::Aarch64, Abi::X86 => Architecture::X86_64 };
    let libc = match target { Target::Gnu(_) => Libc::Gnu, Target::Musl(_) => Libc::Musl };
    (arch,libc)
}

pub(super) open spec fn getpid_opcode(arch: Architecture) -> u32 {
    match arch { Architecture::Aarch64 => 172, Architecture::X86_64 => 39 }
}

pub(super) trait ProcessId {
    spec fn caller(&self) -> i32;
    spec fn queries(&self) -> Seq<u32>;

    fn syscall_getpid(&mut self, arch: Architecture, syscall: u32) -> (r: u64)
        requires syscall == getpid_opcode(arch),
        ensures r == old(self).caller(), 0 < r <= i32::MAX,
            final(self).caller() == old(self).caller(),
            final(self).queries() == old(self).queries().push(syscall);
}

fn from_raw_unchecked(raw: i32) -> (pid: i32)
    requires raw > 0,
    ensures pid == raw,
{
    include!(concat!(env!("NATIVE_DELIVERY"), "/new-pid.rs"))
}

fn raw_getpid<K: ProcessId>(io: &mut K, arch: Architecture) -> (pid: i32)
    ensures pid == old(io).caller(), pid > 0,
        final(io).caller() == old(io).caller(),
        final(io).queries() == old(io).queries().push(getpid_opcode(arch)),
{
    let op = match arch {
        Architecture::Aarch64 => PID_AARCH64,
        Architecture::X86_64 => PID_X86_64,
    };
    include!(concat!(env!("NATIVE_DELIVERY"), "/raw-pid.rs"))
}

fn getpid<K: ProcessId>(io: &mut K, arch: Architecture) -> (pid: i32)
    ensures pid == old(io).caller(), pid > 0,
        final(io).caller() == old(io).caller(),
        final(io).queries() == old(io).queries().push(getpid_opcode(arch)),
{
    let pid = include!(concat!(env!("NATIVE_DELIVERY"), "/getpid.rs"));
    include!(concat!(env!("NATIVE_DELIVERY"), "/pid-word.rs"))
}

fn drive<'a, P, S>(
    parent: &mut P, saved: Option<ChildSetup<Mask, P::Action>>, command: &mut P::Command,
    lease: Option<&'a <P::Command as HookTarget>::File>, signals: &mut S, pid: i32, watched: &Mask,
    expected: Ghost<(i32, Option<&'a <P::Command as HookTarget>::File>)>,
) -> (r: Report<P::Error>)
    where P: Parent<Mask = Mask, Signals = S>,
        S: SignalIo<Mask = Mask, Child = P::Action, Error = P::Error>,
    requires saved is None,
        old(parent).state() == (State { saved: None, stage: Stage::Initial }),
        old(signals).phase() == signals::Phase::Setup(watched_mask()), P::watches(watched_mask()),
        S::members(watched_mask()).contains(17),
        crate::inheritance::captured_bindings(old(command).captures(),old(parent).table()),
        watched == &watched_mask(), P::watches(*watched), S::members(*watched).contains(17), pid == expected@.0, lease == expected@.1,
    ensures final(parent).state().saved is None, final(command).invocation().0 == old(command).invocation().0,
        launch::reported(final(parent).state().stage,watched_mask(),P::pipe_diagnostic(),r),
        crate::native_commit::retains(&old(parent).actor(),&final(parent).actor()),
        launch::signal_reported(final(parent).state().stage,final(signals),r),
        signals::extended(old(signals),final(signals),launch::signal_steps(r.restoration)),
        final(parent).state().stage is Spawned ==> final(parent).forked_mask()
            == signals::ready_mask(final(signals),(final(signals).observations().len()-2) as int),
        launch::lease_report(old(parent),final(parent),old(command),final(command),lease,r),
        launch::group_report(&old(parent).actor(),&final(parent).actor(),final(parent).state().stage,final(command).invocation().1),
        final(parent).state().stage matches Stage::Spawned(admission,_,_) ==>
            final(parent).invoked() == Some((old(command).invocation().0,Some(admission.group.configured()))),
{
    launch::run(parent, command, lease, signals, pid, watched)
}

fn supervise_command<P, S, K>(
    parent: &mut P, command: &mut P::Command, lease: Option<&<P::Command as HookTarget>::File>,
    signals: &mut S, kernel: &mut K, arch: Architecture, libc: Libc,
) -> (r: Report<P::Error>)
    where P: Parent<Mask = Mask, Signals = S>,
        S: SignalIo<Mask = Mask, Child = P::Action, Error = P::Error>,
        K: ProcessId,
    requires old(parent).state() == (State { saved: None, stage: Stage::Initial }),
        old(signals).phase() == signals::Phase::Setup(watched_mask()), P::watches(watched_mask()),
        S::members(watched_mask()).contains(17),
        crate::inheritance::captured_bindings(old(command).captures(),old(parent).table()),
    ensures final(parent).state().saved is None, final(command).invocation().0 == old(command).invocation().0,
        launch::reported(final(parent).state().stage,watched_mask(),P::pipe_diagnostic(),r),
        crate::native_commit::retains(&old(parent).actor(),&final(parent).actor()),
        launch::signal_reported(final(parent).state().stage,final(signals),r),
        signals::extended(old(signals),final(signals),launch::signal_steps(r.restoration)),
        final(parent).state().stage is Spawned ==> final(parent).forked_mask()
            == signals::ready_mask(final(signals),(final(signals).observations().len()-2) as int),
        launch::lease_report(old(parent),final(parent),old(command),final(command),lease,r),
        launch::group_report(&old(parent).actor(),&final(parent).actor(),final(parent).state().stage,final(command).invocation().1),
        final(parent).state().stage matches Stage::Spawned(admission,_,_) ==>
            final(parent).invoked() == Some((old(command).invocation().0,Some(admission.group.configured()))),
        final(kernel).queries() == old(kernel).queries().push(getpid_opcode(arch)),
{
    let expected = Ghost((kernel.caller(), lease));
    include!(concat!(env!("NATIVE_DELIVERY"), "/supervise-command.rs"))
}

pub(super) fn run_command<P, S, K>(
    parent: &mut P, mut command: P::Command, lease: Option<&<P::Command as HookTarget>::File>,
    signals: &mut S, kernel: &mut K, arch: Architecture, libc: Libc,
) -> (r: (Report<P::Error>,P::Command))
    where P: Parent<Mask = Mask, Signals = S>,
        S: SignalIo<Mask = Mask, Child = P::Action, Error = P::Error>,
        K: ProcessId,
    requires old(parent).state() == (State { saved: None, stage: Stage::Initial }),
        old(signals).phase() == signals::Phase::Setup(watched_mask()), P::watches(watched_mask()),
        S::members(watched_mask()).contains(17),
        crate::inheritance::captured_bindings(command.captures(),old(parent).table()),
    ensures final(parent).state().saved is None, r.1.invocation().0 == command.invocation().0,
        launch::reported(final(parent).state().stage,watched_mask(),P::pipe_diagnostic(),r.0),
        crate::native_commit::retains(&old(parent).actor(),&final(parent).actor()),
        launch::signal_reported(final(parent).state().stage,final(signals),r.0),
        signals::extended(old(signals),final(signals),launch::signal_steps(r.0.restoration)),
        final(parent).state().stage is Spawned ==> final(parent).forked_mask()
            == signals::ready_mask(final(signals),(final(signals).observations().len()-2) as int),
        launch::lease_report(old(parent),final(parent),&command,&r.1,lease,r.0),
        launch::group_report(&old(parent).actor(),&final(parent).actor(),final(parent).state().stage,r.1.invocation().1),
        final(parent).state().stage matches Stage::Spawned(admission,_,_) ==>
            final(parent).invoked() == Some((command.invocation().0,Some(admission.group.configured()))),
        final(kernel).queries() == old(kernel).queries().push(getpid_opcode(arch)),
{
    include!(concat!(env!("NATIVE_DELIVERY"), "/run-command.rs"))
}

fn protect_guard<M,A>(saved: &mut Option<ChildSetup<M,A>>, setup: ChildSetup<M,A>)
    ensures *final(saved) == Some(setup),
{
    include!(concat!(env!("NATIVE_DELIVERY"), "/protect-guard.rs"))
}

fn release_guard<M,A>(saved: &mut Option<ChildSetup<M,A>>)
    ensures (*final(saved)) is None,
{
    include!(concat!(env!("NATIVE_DELIVERY"), "/release-guard.rs"));
}

fn drop_guard<S: SignalIo>(saved: &mut Option<ChildSetup<S::Mask,S::Child>>, signals: &mut S)
    requires (*old(saved)) matches Some(s) ==> old(signals).phase() == signals::Phase::Ready(s.saved().1,s.saved().2),
    ensures (*final(saved)) is None,
        match *old(saved) {
            None => *final(signals) == *old(signals),
            Some(setup) => signals::restoration(final(signals).phase(),setup.saved().1,setup.saved().2) is Some
                && signals::mask_boundary(final(signals),setup.saved().1),
        },
{
    include!(concat!(env!("NATIVE_DELIVERY"), "/drop-guard.rs"))
}

include!(concat!(env!("NATIVE_DELIVERY"), "/pid-opcodes.rs"));

}
