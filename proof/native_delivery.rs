//! Translate a returning synchronous Linux signal observation into supervision state.

use crate::supervision::{Delivery, SignalKind, WatchedSignals};
use crate::wake::{self, Notice, Schedule};
use vstd::prelude::*;

include!(concat!(env!("NATIVE_DELIVERY"), "/constants.rs"));
include!(concat!(env!("NATIVE_DELIVERY"), "/rustix.rs"));
include!(concat!(env!("NATIVE_DELIVERY"), "/watched.rs"));

type Receipt = Result<Notice<Delivery<i32>>, i32>;

verus! {
    #[derive(Clone, Copy)]
    pub(super) struct Mask {
        pub(super) word: u64,
    }

    #[derive(Clone, Copy)]
    pub(super) enum Libc { Gnu, Musl }

    impl Mask {
        pub(super) open spec fn members(&self) -> ISet<i32> {
            ISet::new(|n: i32| 1 <= n <= 64 && (self.word & (1u64 << ((n - 1) as u32))) != 0)
        }

        pub(super) proof fn empty(self)
            requires self.word == 0,
            ensures self.members() =~= ISet::<i32>::empty(),
        {
            assert forall|n:i32| !#[trigger] self.members().contains(n) by {
                let bit = (n - 1) as u32;
                assert((0u64 & (1u64 << bit)) == 0) by (bit_vector);
            }
        }
    }

    spec fn watched() -> ISet<i32> {
        ISet::new(|n: i32| matches!(n, 1 | 2 | 3 | 10 | 12 | 15 | 17 | 18 | 20 | 21 | 22))
    }

    spec fn prefix(numbers: Seq<i32>, count: nat) -> u64
        decreases count,
    {
        if count == 0 { 0 }
        else { prefix(numbers,(count - 1) as nat) | (1u64 << ((numbers[count - 1] - 1) as u32)) }
    }

    spec fn watched_mask() -> Mask { Mask { word: 0x3b4a07 } }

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

    spec fn kind(n: i32) -> SignalKind {
        match n {
            20 | 21 | 22 => SignalKind::Stop(n),
            18 => SignalKind::Continue,
            2 | 3 => SignalKind::InterruptOrQuit,
            _ => SignalKind::Other,
        }
    }

    struct Sample {
        number: i32,
        errno: i32,
        code: i32,
    }

    spec fn notice(o: Sample) -> Receipt {
        if o.number == -1 {
            if o.errno == 4 { Ok(Notice::Retry) } else { Err(o.errno) }
        } else if o.number == 17 {
            Ok(Notice::ChildChanged)
        } else {
            Ok(Notice::Signal(Delivery { signal: o.number, kind: kind(o.number), from_kernel: o.code == 128 }))
        }
    }

    // The result discriminant comes from libc; positive receipts are in the
    // requested blocked set. Only a SIGCHLD receipt can consume its pending bit.
    spec fn sample(before: Schedule, after: Schedule, o: Sample) -> bool {
        &&& if o.number == -1 { 0 < o.errno <= 4095 } else { watched().contains(o.number) }
        &&& if o.number == 17 { wake::consumed(before,after) }
            else if o.number > 0 || o.errno == 4 { wake::undrained(before,after) }
            else { wake::advances(before,after) }
    }

    trait Receiver {
        spec fn reads(&self) -> nat;
        spec fn pending_errno(&self) -> Option<i32>;
        spec fn history(&self) -> Seq<Sample>;
        spec fn schedule(&self) -> Schedule;

        fn wait(&mut self, watched_set: &Mask, output: &mut Option<i32>) -> (number: i32)
            requires watched_set.members() == watched(), wake::offered(old(self).schedule()),
                *old(output) is None,
            ensures final(self).history() == old(self).history().push(final(self).history().last()),
                final(self).history().last().number == number,
                sample(old(self).schedule(),final(self).schedule(),final(self).history().last()),
                if number == -1 {
                    final(self).pending_errno() == Some(final(self).history().last().errno)
                } else {
                    *final(output) == Some(final(self).history().last().code)
                },
                final(self).reads() == old(self).reads();

        // Reading thread-local errno does not change signal state or kernel history.
        fn errno(&mut self) -> (error: i32)
            requires old(self).pending_errno() is Some,
            ensures old(self).pending_errno() == Some(error),
                final(self).reads() == old(self).reads() + 1,
                final(self).pending_errno() is None,
                final(self).history() == old(self).history(),
                final(self).schedule() == old(self).schedule();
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

#[verus_spec(
    requires 1 <= number < 32,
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
    requires result < 0 ==> old(io).pending_errno() is Some,
    ensures final(io).history() == old(io).history(),
        final(io).schedule() == old(io).schedule(),
        result < 0 ==> r == Err(old(io).pending_errno()->Some_0)
            && final(io).reads() == old(io).reads() + 1,
        result >= 0 ==> r == Ok(()) && final(io).reads() == old(io).reads(),
)]
fn check_errno<I: Receiver>(io: &mut I, result: i32) -> Result<(), i32> {
    include!(concat!(env!("NATIVE_DELIVERY"), "/errno.rs"))
}

#[verus_spec(r =>
    requires watched_set.members() == watched(), wake::offered(old(io).schedule()),
    ensures final(io).history() == old(io).history().push(final(io).history().last()),
        r == notice(final(io).history().last()),
        final(io).reads() == old(io).reads() + if final(io).history().last().number < 0 { 1int } else { 0int },
        match r {
            Ok(Notice::ChildChanged) => wake::consumed(old(io).schedule(),final(io).schedule()),
            Ok(_) => wake::undrained(old(io).schedule(),final(io).schedule()),
            Err(_) => wake::advances(old(io).schedule(),final(io).schedule()),
        },
)]
fn receive_signal<I: Receiver>(io: &mut I, watched_set: &Mask) -> Receipt {
    include!(concat!(env!("NATIVE_DELIVERY"), "/receive.rs"))
}

use crate::child::WaitStatus;
use crate::completion::{self, ExitIo, ExitPhase};

verus! {
    enum ExitAttempt {
        Reset(i32, usize),
        Empty,
        Add(i32, bool),
        Mask(i32, Ghost<ISet<i32>>, bool),
        Raise(i32),
    }

    trait ExitKernel {
        spec fn calls(&self) -> Seq<ExitAttempt>;

        fn reset(&mut self, signal: i32, handler: usize)
            ensures final(self).calls() == old(self).calls().push(ExitAttempt::Reset(signal, handler));

        fn empty(&mut self, mask: &mut Mask)
            ensures final(mask).members() == ISet::<i32>::empty(),
                final(self).calls() == old(self).calls().push(ExitAttempt::Empty);

        fn add(&mut self, mask: &mut Mask, signal: i32) -> (accepted: bool)
            ensures final(mask).members() == if accepted {
                    old(mask).members().insert(signal)
                } else { old(mask).members() },
                final(self).calls() == old(self).calls().push(ExitAttempt::Add(signal, accepted));

        fn mask(&mut self, operation: i32, set: &Mask, old_is_null: bool)
            ensures final(self).calls() == old(self).calls().push(
                ExitAttempt::Mask(operation,Ghost(set.members()),old_is_null));

        fn raise(&mut self, signal: i32)
            ensures final(self).calls() == old(self).calls().push(ExitAttempt::Raise(signal));
    }

    struct Exit<K> {
        native: K,
        stage: Ghost<ExitPhase>,
    }
}

verus! {
    impl<K: ExitKernel> ExitIo for Exit<K> {
        closed spec fn phase(&self) -> ExitPhase {
            self.stage@
        }

        fn reset(&mut self, signal: i32) {
            proof_decl! { let ghost before = self.native.calls(); }
            include!(concat!(env!("NATIVE_DELIVERY"), "/exit-reset.rs"));
            proof! { assert(self.native.calls() == before.push(ExitAttempt::Reset(signal,0))); }
            self.stage = Ghost(ExitPhase::Reset(signal));
        }

        fn unblock(&mut self, signal: i32) {
            proof_decl! { let ghost before = self.native.calls(); }
            include!(concat!(env!("NATIVE_DELIVERY"), "/exit-unblock.rs"));
            proof! {
                let calls = self.native.calls();
                let i = before.len() as int;
                assert(calls.len() == before.len() + 3);
                assert(calls[i] == ExitAttempt::Empty);
                assert(calls[i+1] matches ExitAttempt::Add(n,accepted) && n == signal);
                let accepted = calls[i+1]->Add_1;
                assert(calls[i+2] matches ExitAttempt::Mask(how,set,old_is_null)
                    && how == 1 && old_is_null
                    && set@ =~= if accepted { ISet::empty().insert(signal) } else { ISet::<i32>::empty() });
            }
            self.stage = Ghost(ExitPhase::Unblocked(signal));
        }

        fn raise(&mut self, signal: i32) {
            proof_decl! { let ghost before = self.native.calls(); }
            include!(concat!(env!("NATIVE_DELIVERY"), "/exit-raise.rs"));
            proof! { assert(self.native.calls() == before.push(ExitAttempt::Raise(signal))); }
            self.stage = Ghost(ExitPhase::Raised(signal));
        }
    }
}

#[verus_spec(r =>
    requires old(io).phase() is Ready,
    ensures final(io).phase() == completion::exit_phase(status),
        r == completion::returning_code(status), 0 <= r <= 255,
)]
fn exit_status<K: ExitKernel>(io: &mut Exit<K>, status: WaitStatus) -> i32 {
    proof! {
        let low = status.0 as u8;
        assert((low & 127u8) <= 127u8) by (bit_vector);
    }
    include!(concat!(env!("NATIVE_DELIVERY"), "/exit.rs"))
}

use crate::inheritance::HookTarget;
use crate::launch::{self, ChildSetup, Parent, Report, Stage, State};
use crate::signals::{self, SignalIo, UnrestoredStop};
use crate::staged::Duplicate;

verus! {

#[derive(Clone, Copy)]
enum Architecture { Aarch64, X86_64 }

spec fn getpid_opcode(arch: Architecture) -> u32 {
    match arch { Architecture::Aarch64 => 172, Architecture::X86_64 => 39 }
}

trait ProcessId {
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

struct LinuxChild<C> {
    handle: C,
    watched: Mask,
    unrestored_stop: Option<UnrestoredStop<i32>>,
}

trait Spawn {
    type Command;
    type Handle;
    spec fn attempts(&self) -> Seq<Self::Command>;
    spec fn closed_stdin(&self) -> Seq<Self::Handle>;

    fn stdio_spawn(&mut self, command: &mut Self::Command) -> (r: Result<Self::Handle, i32>)
        ensures final(self).attempts() == old(self).attempts().push(*old(command)),
            final(self).closed_stdin() == old(self).closed_stdin();

    fn close_stdin(&mut self, handle: &mut Self::Handle)
        ensures final(self).closed_stdin() == old(self).closed_stdin().push(*old(handle)),
            final(self).attempts() == old(self).attempts();
}

fn spawn<I: Spawn>(io: &mut I, command: &mut I::Command, watched: &Mask)
    -> (r: Result<LinuxChild<I::Handle>, i32>)
    ensures final(io).attempts() == old(io).attempts().push(*old(command)),
        match r {
            Ok(child) => child.watched == *watched && child.unrestored_stop is None
                && final(io).closed_stdin() == old(io).closed_stdin().push(final(io).closed_stdin().last()),
            Err(_) => final(io).closed_stdin() == old(io).closed_stdin(),
        },
{
    include!(concat!(env!("NATIVE_DELIVERY"), "/spawn-mask.rs"))
}

fn receive<I: Receiver, C>(io: &mut I, child: &LinuxChild<C>) -> (r: Receipt)
    requires child.watched.members() == watched(), wake::offered(old(io).schedule()),
    ensures final(io).history() == old(io).history().push(final(io).history().last()),
        r == notice(final(io).history().last()),
{
    include!(concat!(env!("NATIVE_DELIVERY"), "/child-receive.rs"))
}

fn drive<'a, P, S, D>(
    parent: &mut P, saved: Option<ChildSetup<Mask, P::Action>>, command: &mut P::Command,
    duplicate: &D, lease: Option<&'a D::File>, signals: &mut S, pid: i32, watched: &Mask,
    expected: Ghost<(i32, Option<&'a D::File>)>,
) -> (r: Report<P::Error>)
    where P: Parent<Mask = Mask>,
        S: SignalIo<Mask = Mask, Child = P::Action, Error = P::Error>,
        D: Duplicate<File = <P::Command as HookTarget>::File, Error = P::Error>,
    requires saved is None,
        old(parent).state() == (State { saved: None, stage: Stage::Initial }),
        old(signals).phase() == signals::Phase::Setup(watched_mask()),
        watched == &watched_mask(), pid == expected@.0, lease == expected@.1,
    ensures final(parent).state().saved is None,
        launch::reported::<P>(final(parent).state().stage,watched_mask(),r),
{
    launch::run(parent, command, duplicate, lease, signals, pid, watched)
}

fn supervise_command<P, S, D, K>(
    parent: &mut P, command: &mut P::Command, duplicate: &D, lease: Option<&D::File>,
    signals: &mut S, kernel: &mut K, arch: Architecture, libc: Libc,
) -> (r: Report<P::Error>)
    where P: Parent<Mask = Mask>,
        S: SignalIo<Mask = Mask, Child = P::Action, Error = P::Error>,
        D: Duplicate<File = <P::Command as HookTarget>::File, Error = P::Error>,
        K: ProcessId,
    requires old(parent).state() == (State { saved: None, stage: Stage::Initial }),
        old(signals).phase() == signals::Phase::Setup(watched_mask()),
    ensures final(parent).state().saved is None,
        launch::reported::<P>(final(parent).state().stage,watched_mask(),r),
        final(kernel).queries() == old(kernel).queries().push(getpid_opcode(arch)),
{
    let expected = Ghost((kernel.caller(), lease));
    include!(concat!(env!("NATIVE_DELIVERY"), "/supervise-command.rs"))
}

fn run_command<P, S, D, K>(
    parent: &mut P, mut command: P::Command, duplicate: &D, lease: Option<&D::File>,
    signals: &mut S, kernel: &mut K, arch: Architecture, libc: Libc,
) -> (r: Report<P::Error>)
    where P: Parent<Mask = Mask>,
        S: SignalIo<Mask = Mask, Child = P::Action, Error = P::Error>,
        D: Duplicate<File = <P::Command as HookTarget>::File, Error = P::Error>,
        K: ProcessId,
    requires old(parent).state() == (State { saved: None, stage: Stage::Initial }),
        old(signals).phase() == signals::Phase::Setup(watched_mask()),
    ensures final(parent).state().saved is None,
        launch::reported::<P>(final(parent).state().stage,watched_mask(),r),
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
