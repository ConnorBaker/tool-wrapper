//! Returning job-control attempts preserve the selected signal and both reports.

use crate::native_commit::Abi;
use crate::native_fcntl::Target;
use crate::native_task::{Current, Participant};
use crate::raw_sigaction::{self, Action, Restorer, observed_action};
use crate::signals::{self, StopReport, UnrestoredStop};
use crate::wake::{self, Observation, Timeline};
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

// Returning Linux stop contracts. The shared Rust driver establishes
// when each operation is reached. The ABI harness calls the production adapter
// with modeled libc replies and checks its arguments and failure projection.
pub(super) trait Kernel: raw_sigaction::Kernel + crate::native_task::Participant {
    fn linux_target(&self) -> (target:Target) ensures target == self.target();

    fn save_and_default(&mut self, signal:i32) -> (r:Result<Action,i32>)
        requires catchable_stop(signal), wake::guarded(old(self)),
        ensures wake::undisturbed(old(self),final(self)),
            final(self).chronology() == old(self).chronology().push(final(self).chronology().last()),
            ({
                let event = final(self).chronology().last();
                &&& event matches Observation::Action(call,raw,_)
                &&& call == raw_sigaction::action_call(old(self).target(),signal,raw_sigaction::default_input(),true)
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

    // The driver uses the same one-signal mask in both calls and requests no
    // previous mask. A failed call leaves the mask unchanged.
    fn set_stop_mask(&mut self, only:&i32, block:bool) -> (r:Outcome)
        requires catchable_stop(*only), wake::guarded(old(self)),
        ensures wake::undisturbed(old(self),final(self)),
            wake::prefix(old(self).chronology(),final(self).chronology()),
            signals::stop_mask_call(old(self).chronology(),final(self).chronology(),if block { 0 } else { 1 },*only),
            r == unit(final(self).chronology().last()->Mask_1),
            r is Err ==> final(self).blocked() == old(self).blocked(),
            r is Ok ==> final(self).blocked().members() =~= (if block {
                old(self).blocked().members().insert(*only)
            } else {
                old(self).blocked().members().remove(*only)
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

// Verus models a successfully constructed singleton by its only member.
pub(super) fn singleton(signal:i32)->(r:i32) ensures r==signal, {signal}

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

pub(super) open spec fn reports(report: StopReport, signal: i32,
    before: Option<UnrestoredStop<i32>>, after: Option<UnrestoredStop<i32>>, result: Outcome) -> bool {
    match report {
        StopReport::InstallFailed(errno) => result == Err(errno) && before == after,
        StopReport::Restored(stop,block,restore) => {
            &&& result == first(first(stop,block),restore)
            &&& (restore is Ok ==> after == before)
            &&& (restore is Err ==> after == Some(UnrestoredStop { signal,error:restore->Err_0 }))
        },
    }
}

}
