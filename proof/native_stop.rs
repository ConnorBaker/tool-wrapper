//! Returning job-control attempts preserve the selected signal and both reports.

use crate::native_commit::Abi;
use crate::native_fcntl::Target;
use crate::native_task::{Current, Participant};
pub(super) use crate::raw_sigaction::Action;
use crate::raw_sigaction::{self, Restorer, observed_action};
use crate::signals::{self, Mask, StopFailure, StopIo, StopPhase, UnrestoredStop};
use crate::supervision::{Slot, current};
use crate::wake::{self, Observation, Schedule, Scheduled, Timeline};
use vstd::prelude::*;

verus! {

pub(super) open spec fn catchable_stop(signal: i32) -> bool {
    signal == 20 || signal == 21 || signal == 22
}

pub(super) struct Syscall {
    pub(super) number: i64,
    pub(super) args: [i64;6],
    pub(super) raw: i64,
}

type Outcome = Result<(), i32>;

// Returning LinuxStop adapter contracts. The shared Rust driver establishes
// when each operation is reached. The ABI harness calls the production adapter
// with modeled libc replies and checks its arguments and failure projection.
pub(super) trait Kernel: raw_sigaction::Kernel + crate::native_task::Participant {
    fn linux_target(&self) -> (target:Target) ensures target == self.target();

    fn install_default_for_stop(&mut self, signal:i32) -> (r:Result<Action,i32>)
        requires catchable_stop(signal), wake::guarded(old(self)),
        ensures wake::undisturbed(old(self),final(self)),
            final(self).chronology() == old(self).chronology().push(final(self).chronology().last()),
            ({
                let event = final(self).chronology().last();
                let action = Action { sa_sigaction:0, sa_mask:Mask { word:0 }, sa_flags:0, sa_restorer:Restorer::Absent };
                &&& event matches Observation::Action(call,raw,_)
                &&& call == raw_sigaction::action_call(old(self).target(),signal,action,true)
                &&& match r {
                    Ok(saved) => raw >= 0 && saved == observed_action(old(self).target(),old(self).disposition(signal),Restorer::Absent),
                    Err(errno) => raw < 0 && unit(raw) == Err(errno),
                }
            }),
            final(self).blocked() == old(self).blocked(),
            r is Err ==> final(self).disposition(signal) == old(self).disposition(signal);

    // getpid, gettid, then tgkill on the current thread, stopping at the first
    // error and sampling that call's errno. The schedule may acquire signals.
    fn queue_stop_on_thread(&mut self, signal:i32) -> (r:Outcome)
        requires catchable_stop(signal), wake::guarded(old(self)),
        ensures wake::undisturbed(old(self),final(self)),
            queued(old(self),final(self),signal,r),
            wake::prefix(old(self).chronology(),final(self).chronology()),
            final(self).blocked() == old(self).blocked();

    // LinuxStop uses the same one-signal mask in both calls and requests no
    // previous mask. A failed call leaves the mask unchanged.
    fn set_stop_mask(&mut self, signal:i32, block:bool) -> (r:Outcome)
        requires catchable_stop(signal), wake::guarded(old(self)),
        ensures wake::undisturbed(old(self),final(self)),
            wake::prefix(old(self).chronology(),final(self).chronology()),
            signals::stop_mask_call(old(self).chronology(),final(self).chronology(),if block { 0 } else { 1 },signal),
            r == unit(final(self).chronology().last()->Mask_1),
            r is Err ==> final(self).blocked() == old(self).blocked(),
            r is Ok ==> final(self).blocked().members() =~= (if block {
                old(self).blocked().members().insert(signal)
            } else {
                old(self).blocked().members().remove(signal)
            });

    fn restore_stop_action(&mut self, signal:i32, action:&Action) -> (r:Outcome)
        requires catchable_stop(signal), wake::guarded(old(self)),
        ensures wake::undisturbed(old(self),final(self)),
            wake::prefix(old(self).chronology(),final(self).chronology()),
            signals::stop_restore(old(self).chronology(),final(self).chronology(),signal),
            final(self).chronology().last() matches Observation::Action(call,raw,_) &&
                call == raw_sigaction::action_call(old(self).target(),signal,*action,false) && r == unit(raw),
            final(self).blocked().members().contains(signal) == old(self).blocked().members().contains(signal);
}

#[derive(Clone,Copy)]
pub(super) struct Numbers { pub(super) pid:i64, pub(super) tid:i64, pub(super) send:i64 }

pub(super) open spec fn opcodes(abi:Abi) -> Numbers {
    match abi {
        Abi::Arm => Numbers { pid:172,tid:178,send:131 },
        Abi::X86 => Numbers { pid:39,tid:186,send:234 },
    }
}

pub(super) open spec fn unit(raw:i64) -> Outcome { if raw < 0 { Err(-raw as i32) } else { Ok(()) } }

pub(super) open spec fn syscall_trace(number:i64,args:[i64;6],raw:i64) -> Seq<Observation> {
    let call = Observation::StopSyscall(Syscall { number,args,raw });
    if raw < 0 { seq![call,Observation::ReadErrno(-raw as i32)] } else { seq![call] }
}

pub(super) struct Stop<K> {
    pub(super) native: K,
    pub(super) signal: i32,
    pub(super) stage: Ghost<StopPhase<Action, i32>>,
}

impl<K: Kernel> StopIo for Stop<K> {
    type Action = Action;

    closed spec fn phase(&self) -> StopPhase<Action, i32> {
        self.stage@
    }

    closed spec fn schedule(&self) -> Schedule { self.native.schedule() }
    closed spec fn chronology(&self) -> Seq<Observation> { self.native.chronology() }
    closed spec fn owner(&self) -> (int,i32) { self.native.owner() }
    closed spec fn connected(&self) -> bool {
        catchable_stop(self.signal) && wake::guarded(&self.native)
    }

    closed spec fn child_signal(&self) -> (bool,crate::signals::KernelAction) {
        wake::child_guard(&self.native)
    }

    closed spec fn stop_signal(&self) -> i32 { self.signal }
    closed spec fn mask(&self) -> Mask { self.native.blocked() }

    fn install_default(&mut self) -> Result<Action, i32> {
        let ghost history = self.native.chronology();
        let result = self.native.install_default_for_stop(self.signal);
        proof { wake::prefix_push(history,self.native.chronology().last()); }
        self.stage = Ghost(match result {
            Ok(saved) => StopPhase::Installed(saved),
            Err(errno) => StopPhase::InstallFailed(errno),
        });
        result
    }

    fn raise(&mut self) -> Outcome {
        let result = self.native.queue_stop_on_thread(self.signal);
        self.stage = Ghost(StopPhase::Raised(self.stage@->Installed_0,result));
        result
    }

    fn unblock(&mut self) -> Outcome {
        let result = self.native.set_stop_mask(self.signal,false);
        self.stage = Ghost(StopPhase::Unblocked(self.stage@->Raised_0,result));
        result
    }

    fn reblock(&mut self) -> Outcome {
        let result = self.native.set_stop_mask(self.signal,true);
        self.stage = Ghost(match self.stage@ {
            StopPhase::Raised(saved,stopped) | StopPhase::Unblocked(saved,stopped) =>
                StopPhase::Reblocked(saved,stopped,result),
            _ => arbitrary(),
        });
        result
    }

    fn restore(&mut self, action: &Action) -> Outcome {
        let result = self.native.restore_stop_action(self.signal,action);
        self.stage = Ghost(StopPhase::Restored(self.stage@->Reblocked_1,self.stage@->Reblocked_2,result));
        result
    }
}

// The same raw syscall prefix is visible in the final stop receipt.
pub(super) open spec fn stop_queue(prior:Seq<Observation>,log:Seq<Observation>,signal:i32,result:Outcome) -> bool {
    let n = opcodes(crate::native_task::HOST);
    let at = prior.len() as int;
    let pid = log[at]->StopSyscall_0.raw;
    let tid = log[at + 1]->StopSyscall_0.raw;
    let sent = log[at + 2]->StopSyscall_0.raw;
    let first = prior + syscall_trace(n.pid,[0i64,0,0,0,0,0],pid);
    let second = first + syscall_trace(n.tid,[0i64,0,0,0,0,0],tid);
    &&& log[at] is StopSyscall && -4095 <= pid <= i32::MAX && pid != 0
    &&& if pid < 0 { log == first && result == unit(pid) } else {
        &&& log[at + 1] is StopSyscall && -4095 <= tid <= i32::MAX && tid != 0
        &&& if tid < 0 { log == second && result == unit(tid) } else {
            &&& log[at + 2] is StopSyscall && -4095 <= sent <= 0
            &&& log == second + syscall_trace(n.send,[pid,tid,signal as i64,0,0,0],sent)
            &&& result == unit(sent)
        }
    }
}

pub(super) open spec fn queued<K:Timeline + Participant + ?Sized>(a:&K,b:&K,signal:i32,result:Outcome) -> bool {
    let at = a.chronology().len() as int;
    let pid = b.chronology()[at]->StopSyscall_0.raw;
    let tid = b.chronology()[at+1]->StopSyscall_0.raw;
    &&& stop_queue(a.chronology(),b.chronology(),signal,result)
    &&& pid >= 0 ==> pid == a.caller() && (tid >= 0 ==> tid == a.caller_tid())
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
    requires driver_result(stage,driver), result == signals::stop_outcome(driver),
        after == match signals::stop_unrestored(driver,signal) { Some(stop) => Some(stop), None => before },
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
    requires catchable_stop(signal), wake::guarded(&native),
    ensures io.signal == signal, io.phase() is Ready, io.native == native, io.connected(),
)]
fn new_stop<K: Kernel>(native: K, signal: i32) -> Stop<K> {
    Stop {
        native,
        signal,
        stage: verus_exec_expr!(Ghost(StopPhase::Ready)),
    }
}

#[verus_spec(r =>
    requires catchable_stop(signal), wake::guarded(&native),
    ensures reports(r.1.phase(),signal,*old(unrestored_stop),*final(unrestored_stop),r.0),
        wake::undisturbed(&native,&r.1.native),
        signals::stop_history(native.chronology(),r.1.native.chronology(),signal,r.1.phase()),
        current(r.1.native.chronology(),native.chronology().len()-1,Slot::Stop),
        r.1.signal == signal,
        signals::stop_mask(r.1.phase(),signal,native.blocked(),r.1.native.blocked()),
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
    let mut io = new_stop(native, signal);
    let driver = signals::suspend(&mut io);
    proof_decl! { let ghost stop = driver; }
    let (outcome, failed) = signals::report_stop(driver, signal);
    if let Some(failed) = failed {
        *unrestored_stop = Some(failed);
    }
    proof! { report_law(io.phase(),stop,signal,before,*unrestored_stop,outcome); }
    (outcome, io)
}
