//! Returning job-control attempts preserve the selected signal and both reports.

use crate::native_delivery::{Libc, Mask, sigaddset, sigemptyset};
use crate::native_fcntl::Target;
pub(super) use crate::raw_sigaction::Action;
use crate::raw_sigaction::{KernelAction, Restorer, accepted, installed, observed_action};
use crate::raw_signals::effective;
include!(concat!(env!("NATIVE_DELIVERY"), "/mask-operations.rs"));
use crate::signals::{self, StopFailure, StopIo, StopPhase, UnrestoredStop};
use crate::wake::{self, Schedule, Timeline};
use vstd::prelude::*;

verus! {

spec fn default_action(action: Action) -> bool {
    action.sa_sigaction == 0 && action.sa_mask.members() == ISet::<i32>::empty() && action.sa_flags == 0 && action.sa_restorer is Absent
}

pub(super) open spec fn catchable_stop(signal: i32) -> bool {
    signal == 20 || signal == 21 || signal == 22
}

pub(super) enum Attempt {
    Install(i32, Action),
    Raise(i32),
    Mask(i32, Ghost<ISet<i32>>, bool),
    Restore(i32, Action, bool),
}

type Outcome = Result<(), i32>;
pub(super) type Calls = Seq<(Attempt, Outcome)>;

spec fn raw_observation(calls: Calls, raw: i32) -> bool {
    &&& calls.len() > 0
    &&& if raw == 0 { calls.last().1 == Ok(()) } else {
        raw == -1 && calls.last().1 is Err && 0 < calls.last().1->Err_0 <= 4095
    }
}

pub(super) closed spec fn attempted(before: Calls, after: Calls, call: Attempt, raw: i32) -> bool {
    after == before.push((call, after.last().1)) && raw_observation(after, raw)
}

// Application-visible state of one signal. Raise may stop the caller during a
// later unblock. These are contracts at returns, irrespective of when they occur.
pub(super) trait Kernel: Timeline {
    spec fn calls(&self) -> Calls;
    spec fn target(&self) -> Target;
    spec fn action(&self, signal: i32) -> KernelAction;
    spec fn blocked(&self) -> ISet<i32>;

    fn install(&mut self, signal: i32, action: &Action, saved: &mut Action) -> (raw: i32)
        ensures wake::undisturbed(old(self),final(self)), attempted(old(self).calls(), final(self).calls(), Attempt::Install(signal,*action), raw),
            raw == 0 ==> *final(saved) == observed_action(old(self).target(),old(self).action(signal),old(saved).sa_restorer),
            final(self).action(signal) == if raw == 0 { accepted(installed(old(self).target(),*action)) } else { old(self).action(signal) },
            action.sa_sigaction <= 1 ==> final(self).blocked() == old(self).blocked();

    fn restore(&mut self, signal: i32, action: &Action, old_is_null: bool) -> (raw: i32)
        ensures wake::undisturbed(old(self),final(self)), attempted(old(self).calls(), final(self).calls(), Attempt::Restore(signal,*action,old_is_null), raw),
            final(self).action(signal) == if raw == 0 { accepted(installed(old(self).target(),*action)) } else { old(self).action(signal) },
            final(self).blocked() == old(self).blocked() ||
                (old(self).target() is Musl && action.sa_sigaction > 1 &&
                 final(self).blocked() == old(self).blocked().remove(33).remove(34));

    fn raise(&mut self, signal: i32) -> (raw: i32)
        ensures wake::undisturbed(old(self),final(self)), attempted(old(self).calls(), final(self).calls(), Attempt::Raise(signal), raw),
            final(self).action(signal) == old(self).action(signal),
            final(self).blocked() == old(self).blocked();

    fn mask(&mut self, signal: i32, how: i32, set: &Mask, old_is_null: bool) -> (raw: i32)
        ensures wake::undisturbed(old(self),final(self)), attempted(old(self).calls(), final(self).calls(), Attempt::Mask(how,Ghost(set.members()),old_is_null), raw),
            final(self).action(signal) == old(self).action(signal),
            ({
                let selected = effective(set.members(),old(self).target() is Musl);
                final(self).blocked() == if raw != 0 { old(self).blocked() }
                    else if how == 0 { old(self).blocked().union(selected) }
                    else if how == 1 { old(self).blocked().difference(selected) }
                    else { selected }
            });

    fn errno(&mut self) -> (error: i32)
        requires old(self).calls().last().1 is Err,
        ensures final(self).owner() == old(self).owner(), final(self).schedule() == old(self).schedule(),
            old(self).calls().last().1 == Err(error),
            final(self).calls() == old(self).calls(), final(self).blocked() == old(self).blocked(),
            forall|n: i32| #[trigger] final(self).action(n) == old(self).action(n);
}

pub(super) struct Stop<K> {
    pub(super) native: K,
    pub(super) signal: i32,
    pub(super) only: Mask,
    pub(super) stage: Ghost<StopPhase<Action, i32>>,
}

}

#[verus_spec(r => ensures r.members() == ISet::<i32>::empty(),)]
fn empty_mask() -> Mask {
    let mask = Mask { word: 0 };
    proof! { mask.empty(); }
    mask
}

#[verus_spec(r => ensures default_action(r),)]
fn empty_action() -> Action {
    Action {
        sa_sigaction: 0,
        sa_mask: empty_mask(),
        sa_flags: 0,
        sa_restorer: Restorer::Absent,
    }
}

#[verus_spec(r =>
    requires catchable_stop(signal),
    ensures r.members() =~= ISet::empty().insert(signal),
)]
fn only_signal(signal: i32) -> Mask {
    include!(concat!(env!("NATIVE_STOP"), "/new.rs"))
}

#[verus_spec(r =>
    requires raw_observation(old(io).calls(), raw),
    ensures final(io).owner() == old(io).owner(), final(io).schedule() == old(io).schedule(),
        r == old(io).calls().last().1, final(io).calls() == old(io).calls(),
        final(io).blocked() == old(io).blocked(),
        forall|n: i32| #[trigger] final(io).action(n) == old(io).action(n),
)]
fn check_errno<K: Kernel>(io: &mut K, raw: i32) -> Outcome {
    // The generated production function calls its result argument 'result'.
    let result = raw;
    proof_decl! { let ghost expected = io.calls().last().1; }
    proof! {
        match expected {
            Ok(()) => { assert(raw == 0); },
            Err(_) => { assert(raw == -1); },
        }
    }
    let found = include!(concat!(env!("NATIVE_DELIVERY"), "/errno.rs"));
    proof! {
        assert(io.calls().last().1 == expected);
        if raw < 0 {
            assert(expected is Err);
            assert(found is Err);
            assert(found->Err_0 == expected->Err_0);
        } else {
            assert(found == Ok(()));
        }
        assert(found == expected);
    }
    found
}

#[verus_spec(r =>
    ensures wake::undisturbed(old(native),final(native)),
        final(native).calls() == old(native).calls().push(final(native).calls().last()),
        final(native).calls().last() matches (Attempt::Install(n,action),outcome)
            && n == signal && default_action(action)
            && match r {
                Ok(saved) => outcome == Ok(()) &&
                    saved == observed_action(old(native).target(),old(native).action(signal),Restorer::Absent)
                    && final(native).action(signal) == accepted(installed(old(native).target(),action)),
                Err(errno) => outcome == Err(errno) && final(native).action(signal) == old(native).action(signal),
            },
        final(native).blocked() == old(native).blocked(),
)]
fn install_default<K: Kernel>(native: &mut K, signal: i32) -> Result<Action, i32> {
    include!(concat!(env!("NATIVE_STOP"), "/install_default.rs"))
}

verus! {

impl<K: Kernel> StopIo for Stop<K> {
    type Action = Action;
    type Error = i32;

    closed spec fn phase(&self) -> StopPhase<Action, i32> {
        self.stage@
    }

    closed spec fn schedule(&self) -> Schedule { self.native.schedule() }
    closed spec fn owner(&self) -> (int,i32) { self.native.owner() }

    fn install_default(&mut self) -> Result<Action, i32> {
        let result = install_default(&mut self.native, self.signal);
        self.stage = Ghost(match result {
            Ok(saved) => StopPhase::Installed(saved),
            Err(errno) => StopPhase::InstallFailed(errno),
        });
        result
    }

    fn raise(&mut self) -> Outcome {
        let native = &mut self.native;
        let signal = self.signal;
        proof_decl! { let ghost before = native.calls(); }
        let result = include!(concat!(env!("NATIVE_STOP"), "/raise.rs"));
        proof! { assert(native.calls() == before.push((Attempt::Raise(signal),result))); }
        self.stage = Ghost(StopPhase::Raised(self.stage@->Installed_0,result));
        result
    }

    fn unblock(&mut self) -> Outcome {
        let native = &mut self.native;
        let signal = self.signal;
        let only = &self.only;
        proof_decl! { let ghost before = native.calls(); }
        let result = include!(concat!(env!("NATIVE_STOP"), "/unblock.rs"));
        proof! { assert(native.calls() == before.push((Attempt::Mask(1,Ghost(only.members()),true),result))); }
        self.stage = Ghost(StopPhase::Unblocked(self.stage@->Raised_0,result));
        result
    }

    fn reblock(&mut self) -> Outcome {
        let native = &mut self.native;
        let signal = self.signal;
        let only = &self.only;
        proof_decl! { let ghost before = native.calls(); }
        let result = include!(concat!(env!("NATIVE_STOP"), "/reblock.rs"));
        proof! { assert(native.calls() == before.push((Attempt::Mask(0,Ghost(only.members()),true),result))); }
        self.stage = Ghost(match self.stage@ {
            StopPhase::Raised(saved,stopped) | StopPhase::Unblocked(saved,stopped) =>
                StopPhase::Reblocked(saved,stopped,result),
            _ => arbitrary(),
        });
        result
    }

    fn restore(&mut self, action: &Action) -> Outcome {
        let native = &mut self.native;
        let signal = self.signal;
        proof_decl! { let ghost before = native.calls(); }
        let result = include!(concat!(env!("NATIVE_STOP"), "/restore.rs"));
        proof! { assert(native.calls() == before.push((Attempt::Restore(signal,*action,true),result))); }
        self.stage = Ghost(StopPhase::Restored(self.stage@->Reblocked_1,self.stage@->Reblocked_2,result));
        result
    }
}

#[verifier::inline]
pub(super) open spec fn first(earlier: Outcome, later: Outcome) -> Outcome {
    if earlier is Err { earlier } else { later }
}

spec fn driver_result(stage: StopPhase<Action,i32>, result: Result<(),StopFailure<i32>>) -> bool {
    match stage {
        StopPhase::InstallFailed(errno) => result == Err(StopFailure::Operation(errno)),
        StopPhase::Restored(stop,block,restore) => result == signals::stop_report(first(stop,block),restore),
        _ => false,
    }
}

spec fn projected(driver: Result<(),StopFailure<i32>>, signal: i32,
    before: Option<UnrestoredStop<i32>>, after: Option<UnrestoredStop<i32>>, result: Outcome) -> bool {
    match driver {
        Ok(()) => result == Ok(()) && before == after,
        Err(StopFailure::Operation(errno)) => result == Err(errno) && before == after,
        Err(StopFailure::Disposition { earlier,restore }) => {
            &&& after == Some(UnrestoredStop { signal,error:restore })
            &&& result == Err(match earlier { Some(e) => e, None => restore })
        },
    }
}

pub(super) open spec fn reports(stage: StopPhase<Action,i32>, signal: i32,
    before: Option<UnrestoredStop<i32>>, after: Option<UnrestoredStop<i32>>, result: Outcome) -> bool {
    match stage {
        StopPhase::InstallFailed(errno) => result == Err(errno) && before == after,
        StopPhase::Restored(stop,block,restore) => {
            let operation = first(stop,block);
            &&& (operation is Err ==> result == operation)
            &&& (operation is Ok && restore is Err ==> result == Err(restore->Err_0))
            &&& (operation is Ok && restore is Ok ==> result is Ok)
            &&& (restore is Ok ==> after == before)
            &&& (restore is Err ==> after == Some(UnrestoredStop { signal,error:restore->Err_0 }))
        },
        _ => false,
    }
}

proof fn report_law(stage: StopPhase<Action,i32>, driver: Result<(),StopFailure<i32>>,
    signal: i32, before: Option<UnrestoredStop<i32>>, after: Option<UnrestoredStop<i32>>, result: Outcome)
    requires driver_result(stage,driver), projected(driver,signal,before,after,result),
    ensures reports(stage,signal,before,after,result),
{
    reveal(signals::stop_report);
    match stage {
        StopPhase::InstallFailed(errno) => {
            assert(driver == Err(StopFailure::Operation(errno)));
            assert(reports(stage,signal,before,after,result));
        },
        StopPhase::Restored(stop,block,restore) => {
            let operation = first(stop,block);
            if operation is Err {
                let errno = operation->Err_0;
                if restore is Err {
                    assert(driver == Err(StopFailure::Disposition { earlier:Some(errno), restore:restore->Err_0 }));
                } else {
                    assert(driver == Err(StopFailure::Operation(errno)));
                }
                assert(result == Err(errno));
            } else if restore is Err {
                assert(driver == Err(StopFailure::Disposition { earlier:None, restore:restore->Err_0 }));
                assert(result == Err(restore->Err_0));
            } else {
                assert(driver == Ok(()));
                assert(result == Ok(()));
            }
            assert(restore is Err ==> after == Some(UnrestoredStop { signal,error:restore->Err_0 }));
            assert(restore is Ok ==> after == before);
            assert(operation is Err ==> result == operation);
            assert(operation is Ok && restore is Err ==> result == Err(restore->Err_0));
            assert(operation is Ok && restore is Ok ==> result is Ok);
            assert(reports(stage,signal,before,after,result));
        },
        _ => { assert(false); },
    }
}

}

#[verus_spec(io =>
    requires catchable_stop(signal),
    ensures io.signal == signal, io.only.members() =~= ISet::empty().insert(signal),
        io.phase() is Ready, io.native == native,
)]
fn new_stop<K: Kernel>(native: K, signal: i32) -> Stop<K> {
    Stop {
        native,
        signal,
        only: only_signal(signal),
        stage: verus_exec_expr!(Ghost(StopPhase::Ready)),
    }
}

#[verus_spec(r =>
    requires catchable_stop(signal),
    ensures reports(r.1.phase(),signal,*old(unrestored_stop),*final(unrestored_stop),r.0),
        wake::undrained(native.schedule(),r.1.native.schedule()), r.1.native.owner() == native.owner(),
        (*old(unrestored_stop)) is None ==> ((*final(unrestored_stop)) matches Some(stop)
            ==> r.0 is Err && stop.signal == signal),
)]
pub(super) fn run_stop<K: Kernel>(
    native: K,
    signal: i32,
    unrestored_stop: &mut Option<UnrestoredStop<i32>>,
) -> (Outcome, Stop<K>) {
    proof_decl! { let ghost before = *unrestored_stop; }
    proof! { reveal(signals::stop_report); }
    include!(concat!(env!("NATIVE_STOP"), "/report.rs"))
}
