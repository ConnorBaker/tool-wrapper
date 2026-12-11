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
        pub(super) numbers: Ghost<Set<i32>>,
    }

    spec fn watched() -> Set<i32> {
        set![1, 2, 3, 10, 12, 15, 17, 18, 20, 21, 22]
    }

    spec fn prefix(numbers: Seq<i32>, count: nat) -> Set<i32>
        decreases count,
    {
        if count == 0 { Set::empty() }
        else { prefix(numbers,(count - 1) as nat).insert(numbers[count - 1]) }
    }

    proof fn complete_mask(numbers: Seq<i32>)
        requires numbers == seq![1,15,10,12,2,3,20,21,22,18,17],
        ensures prefix(numbers,11) == watched(),
    {
        reveal_with_fuel(prefix,12);
        assert(prefix(numbers,11) =~= watched());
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
            requires watched_set.numbers@ == watched(), wake::offered(old(self).schedule()),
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
    ensures final(mask).numbers@ == Set::<i32>::empty(),
)]
pub(super) fn sigemptyset(mask: &mut Mask) {
    mask.numbers = verus_exec_expr!(Ghost(Set::empty()));
}

#[verus_spec(
    ensures final(mask).numbers@ == old(mask).numbers@.insert(number),
)]
pub(super) fn sigaddset(mask: &mut Mask, number: i32) {
    mask.numbers = verus_exec_expr!(Ghost(mask.numbers@.insert(number)));
}

#[verus_spec(r => ensures r.numbers@ == watched(),)]
fn watched_signals() -> Mask {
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
    requires watched_set.numbers@ == watched(), wake::offered(old(io).schedule()),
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
        Mask(i32, Ghost<Set<i32>>, bool),
        Raise(i32),
    }

    trait ExitKernel {
        spec fn calls(&self) -> Seq<ExitAttempt>;

        fn reset(&mut self, signal: i32, handler: usize)
            ensures final(self).calls() == old(self).calls().push(ExitAttempt::Reset(signal, handler));

        fn empty(&mut self, mask: &mut Mask)
            ensures final(mask).numbers@ == Set::<i32>::empty(),
                final(self).calls() == old(self).calls().push(ExitAttempt::Empty);

        fn add(&mut self, mask: &mut Mask, signal: i32) -> (accepted: bool)
            ensures final(mask).numbers@ == if accepted {
                    old(mask).numbers@.insert(signal)
                } else { old(mask).numbers@ },
                final(self).calls() == old(self).calls().push(ExitAttempt::Add(signal, accepted));

        fn mask(&mut self, operation: i32, set: &Mask, old_is_null: bool)
            ensures final(self).calls() == old(self).calls().push(
                ExitAttempt::Mask(operation,set.numbers,old_is_null));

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
                    && set@ =~= if accepted { set![signal] } else { Set::<i32>::empty() });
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
