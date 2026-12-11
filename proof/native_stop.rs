//! Returning job-control attempts preserve the selected signal and both reports.

use crate::native_commit::{Abi, musl_return};
use crate::native_delivery::{Libc, Mask, sigaddset, sigemptyset};
use crate::native_fcntl::Target;
use crate::native_pipes::gnu_return;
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
    Syscall(i64,[i64;6]),
    Mask(i32, Ghost<ISet<i32>>, bool),
    Restore(i32, Action, bool),
}

type Outcome = Result<(), i32>;
pub(super) type Calls = Seq<(Attempt, Outcome)>;

spec fn raw_observation(calls: Calls, raw: i32) -> bool {
    &&& calls.len() > 0
    &&& if raw >= 0 { calls.last().1 == Ok(()) } else {
        raw == -1 && calls.last().1 is Err && 0 < calls.last().1->Err_0 <= 4095
    }
}

pub(super) closed spec fn attempted(before: Calls, after: Calls, call: Attempt, raw: i32) -> bool {
    after == before.push((call, after.last().1)) && raw <= 0 && raw_observation(after, raw)
}

// Application-visible state of one signal. Raise may stop the caller during a
// later unblock. These are contracts at returns, irrespective of when they occur.
pub(super) trait Kernel: Timeline {
    spec fn calls(&self) -> Calls;
    spec fn target(&self) -> Target;
    spec fn action(&self, signal: i32) -> KernelAction;
    spec fn pid(&self) -> i64;
    spec fn tid(&self) -> i64;

    fn install(&mut self, signal: i32, action: &Action, saved: &mut Action) -> (raw: i32)
        requires catchable_stop(signal), action.sa_sigaction <= 1,
        ensures final(self).owner() == old(self).owner(), wake::undrained(old(self).schedule(),final(self).schedule()),
            final(self).chld_handler() == old(self).chld_handler(), final(self).chld_flags() == old(self).chld_flags(), attempted(old(self).calls(), final(self).calls(), Attempt::Install(signal,*action), raw),
            raw == 0 ==> *final(saved) == observed_action(old(self).target(),old(self).action(signal),old(saved).sa_restorer),
            final(self).action(signal) == if raw == 0 { accepted(installed(old(self).target(),*action)) } else { old(self).action(signal) },
            action.sa_sigaction <= 1 ==> final(self).blocked() == old(self).blocked();

    fn restore(&mut self, signal: i32, action: &Action, old_is_null: bool) -> (raw: i32)
        requires catchable_stop(signal), old_is_null,
        ensures final(self).owner() == old(self).owner(), wake::undrained(old(self).schedule(),final(self).schedule()),
            final(self).chld_handler() == old(self).chld_handler(), final(self).chld_flags() == old(self).chld_flags(), attempted(old(self).calls(), final(self).calls(), Attempt::Restore(signal,*action,old_is_null), raw),
            final(self).action(signal) == if raw == 0 { accepted(installed(old(self).target(),*action)) } else { old(self).action(signal) },
            final(self).blocked() == old(self).blocked() ||
                (old(self).target() is Musl && action.sa_sigaction > 1 &&
                 final(self).blocked() == old(self).blocked().remove(33).remove(34));

    fn linux_target(&self) -> (target:Target) ensures target == self.target();

    fn syscall(&mut self, number:i64, args:[i64;6]) -> (raw:i64)
        requires admitted_call(old(self).target().abi(),old(self).pid(),old(self).tid(),number,args),
        ensures final(self).owner() == old(self).owner(), wake::undrained(old(self).schedule(),final(self).schedule()),
            final(self).chld_handler() == old(self).chld_handler(), final(self).chld_flags() == old(self).chld_flags(),
            final(self).target() == old(self).target(),
            final(self).pid() == old(self).pid(), final(self).tid() == old(self).tid(),
            final(self).blocked() == old(self).blocked(),
            final(self).calls() == old(self).calls().push((Attempt::Syscall(number,args),unit(raw))),
            -4095 <= raw <= i32::MAX,
            raw >= 0 ==> raw == success_value(old(self).target().abi(),old(self).pid(),old(self).tid(),number),
            forall|n:i32| #[trigger] final(self).action(n) == old(self).action(n);
    fn mask(&mut self, signal: i32, how: i32, set: &Mask, old_is_null: bool) -> (raw: i32)
        requires catchable_stop(signal), how == 0 || how == 1, old_is_null,
            set.members() == ISet::<i32>::empty().insert(signal),
        ensures final(self).owner() == old(self).owner(), wake::undrained(old(self).schedule(),final(self).schedule()),
            final(self).chld_handler() == old(self).chld_handler(), final(self).chld_flags() == old(self).chld_flags(), attempted(old(self).calls(), final(self).calls(), Attempt::Mask(how,Ghost(set.members()),old_is_null), raw),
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
            old(self).calls().last().1 == Err(error), final(self).chld_handler() == old(self).chld_handler(), final(self).chld_flags() == old(self).chld_flags(),
            final(self).calls() == old(self).calls(), final(self).blocked() == old(self).blocked(),
            forall|n: i32| #[trigger] final(self).action(n) == old(self).action(n),
        final(self).target() == old(self).target(), final(self).pid() == old(self).pid(), final(self).tid() == old(self).tid();
}

#[derive(Clone,Copy)]
pub(super) struct Numbers { pid:i64, tid:i64, send:i64 }

pub(super) closed spec fn opcodes(abi:Abi) -> Numbers {
    match abi {
        Abi::Arm => Numbers { pid:172,tid:178,send:131 },
        Abi::X86 => Numbers { pid:39,tid:186,send:234 },
    }
}

fn machine_numbers(abi:Abi) -> (r:Numbers)
    ensures r == opcodes(abi),
{
    match abi {
        Abi::Arm => include!(concat!(env!("NATIVE_STOP"), "/aarch64.rs")),
        Abi::X86 => include!(concat!(env!("NATIVE_STOP"), "/x86_64.rs")),
    }
}

pub(super) closed spec fn admitted_call(abi:Abi,pid:i64,tid:i64,number:i64,args:[i64;6]) -> bool {
    let call = opcodes(abi);
    &&& forall|i:int| 3 <= i < 6 ==> args@[i] == 0
    &&& if number == call.pid || number == call.tid {
        args@[0] == 0 && args@[1] == 0 && args@[2] == 0
    } else {
        number == call.send && args@[0] == pid && args@[1] == tid
    }
}

pub(super) closed spec fn success_value(abi:Abi,pid:i64,tid:i64,number:i64) -> i64 {
    let call = opcodes(abi);
    if number == call.pid { pid } else if number == call.tid { tid } else { 0 }
}
pub(super) closed spec fn unit(raw:i64) -> Outcome { if raw < 0 { Err(-raw as i32) } else { Ok(()) } }

fn linux_call<K:Kernel>(native:&mut K,number:i64,a:i64,b:i64,c:i64,d:i64,e:i64,f:i64) -> (r:i64)
    requires admitted_call(old(native).target().abi(),old(native).pid(),old(native).tid(),number,[a,b,c,d,e,f]),
    ensures wake::undisturbed(old(native),final(native)),
        final(native).target() == old(native).target(),
        final(native).pid() == old(native).pid(), final(native).tid() == old(native).tid(),
        final(native).calls().drop_last() =~= old(native).calls(),
        final(native).calls().len() == old(native).calls().len() + 1,
        final(native).calls().last().0 == Attempt::Syscall(number,[a,b,c,d,e,f]),
        raw_observation(final(native).calls(),r as i32), -1 <= r <= i32::MAX,
        r >= 0 ==> r == success_value(old(native).target().abi(),old(native).pid(),old(native).tid(),number),
        final(native).blocked() == old(native).blocked(),
        forall|n:i32| #[trigger] final(native).action(n) == old(native).action(n),
{
    let target = native.linux_target();
    let raw = native.syscall(number,[a,b,c,d,e,f]);
    let (value,_) = match target { Target::Gnu(_) => gnu_return(raw), Target::Musl(_) => musl_return(raw) };
    value as i64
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
        final(io).blocked() == old(io).blocked(), final(io).chld_handler() == old(io).chld_handler(), final(io).chld_flags() == old(io).chld_flags(),
        forall|n: i32| #[trigger] final(io).action(n) == old(io).action(n),
        final(io).target() == old(io).target(), final(io).pid() == old(io).pid(), final(io).tid() == old(io).tid(),
)]
fn check_errno<K: Kernel>(io: &mut K, raw: i32) -> Outcome {
    // The generated production function calls its result argument 'result'.
    let result = raw;
    proof_decl! { let ghost expected = io.calls().last().1; }
    proof! {
        match expected {
            Ok(()) => { assert(raw >= 0); },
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
    requires admitted_call(old(native).target().abi(),old(native).pid(),old(native).tid(),number,[args[0],args[1],args[2],0,0,0]),
    ensures wake::undisturbed(old(native),final(native)),
        final(native).target() == old(native).target(),
        final(native).pid() == old(native).pid(), final(native).tid() == old(native).tid(),
        final(native).calls() == old(native).calls().push((Attempt::Syscall(number,[args[0],args[1],args[2],0,0,0]),
            match r { Ok(_) => Ok(()), Err(e) => Err(e) })),
        r matches Ok(value) ==> value == success_value(old(native).target().abi(),old(native).pid(),old(native).tid(),number),
)]
fn stop_syscall<K: Kernel>(native: &mut K, number: i64, args: [i64; 3]) -> Result<i64, i32> {
    include!(concat!(env!("NATIVE_STOP"), "/syscall.rs"))
}

#[verus_spec(r =>
    requires catchable_stop(signal),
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
    closed spec fn connected(&self) -> bool {
        catchable_stop(self.signal) && self.only.members() == ISet::<i32>::empty().insert(self.signal)
    }

    closed spec fn child_signal(&self) -> (bool,usize,u32) {
        (self.native.blocked().contains(17),self.native.chld_handler(),self.native.chld_flags())
    }

    fn install_default(&mut self) -> Result<Action, i32> {
        let result = install_default(&mut self.native, self.signal);
        self.stage = Ghost(match result {
            Ok(saved) => StopPhase::Installed(saved),
            Err(errno) => StopPhase::InstallFailed(errno),
        });
        result
    }

    fn raise(&mut self) -> Outcome {
        let result = queue(&mut self.native,self.signal);
        self.stage = Ghost(StopPhase::Raised(self.stage@->Installed_0,result));
        result
    }

    fn unblock(&mut self) -> Outcome {
        let native = &mut self.native;
        let signal = self.signal;
        let only = &self.only;
        proof! {
            assert(only.members() == ISet::<i32>::empty().insert(signal));
            assert(forall|musl:bool| !effective(only.members(),musl).contains(17));
        }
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
        proof! {
            assert(only.members() == ISet::<i32>::empty().insert(signal));
            assert(forall|musl:bool| !effective(only.members(),musl).contains(17));
        }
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

spec fn queued<K:Kernel>(a:&K,b:&K,signal:i32,result:Outcome) -> bool {
    let n = opcodes(a.target().abi());
    let pid = Attempt::Syscall(n.pid,[0i64,0,0,0,0,0]);
    let tid = Attempt::Syscall(n.tid,[0i64,0,0,0,0,0]);
    let send = Attempt::Syscall(n.send,[a.pid(),a.tid(),signal as i64,0,0,0]);
    ||| b.calls() == a.calls().push((pid,result)) && result is Err
    ||| b.calls() == a.calls().push((pid,Ok(()))).push((tid,result)) && result is Err
    ||| b.calls() == a.calls().push((pid,Ok(()))).push((tid,Ok(()))).push((send,result))
}

fn queue<K:Kernel>(native:&mut K,signal:i32) -> (r:Outcome)
    ensures wake::undisturbed(old(native),final(native)), queued(old(native),final(native),signal,r),
{
    let numbers = machine_numbers(native.linux_target().architecture());
    queue_source(native,signal,numbers)
}

fn queue_source<K:Kernel>(native:&mut K,signal:i32,numbers:Numbers) -> (r:Outcome)
    requires numbers == opcodes(old(native).target().abi()),
    ensures wake::undisturbed(old(native),final(native)), queued(old(native),final(native),signal,r),
{
    include!(concat!(env!("NATIVE_STOP"), "/raise.rs"))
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
        io.phase() is Ready, io.native == native, io.connected(),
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
        wake::undisturbed(&native,&r.1.native),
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
