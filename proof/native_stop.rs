//! Returning job-control attempts preserve the selected signal and both reports.

use crate::native_commit::{Abi, musl_return};
use crate::native_delivery::{Libc, Mask, sigaddset, sigemptyset};
use crate::native_fcntl::Target;
use crate::native_pipes::gnu_return;
pub(super) use crate::raw_sigaction::Action;
use crate::raw_sigaction::{self, Restorer, observed_action};
use crate::raw_signals::{self, effective};
include!(concat!(env!("NATIVE_DELIVERY"), "/mask-operations.rs"));
use crate::signals::{self, StopFailure, StopIo, StopPhase, UnrestoredStop};
use crate::wake::{self, Observation, Schedule, Scheduled};
use vstd::prelude::*;

verus! {

spec fn default_action(action: Action) -> bool {
    action == Action { sa_sigaction:0, sa_mask:Mask { word:0 }, sa_flags:0, sa_restorer:Restorer::Absent }
}

pub(super) open spec fn catchable_stop(signal: i32) -> bool {
    signal == 20 || signal == 21 || signal == 22
}

pub(super) struct Syscall {
    pub(super) number: i64,
    pub(super) args: [i64;6],
    pub(super) raw: i64,
}

type Outcome = Result<(), i32>;

pub(super) open spec fn raw_observation(log: Seq<Observation>, raw: i64) -> bool {
    &&& log.len() > 0
    &&& log.last() matches Observation::StopSyscall(call)
    &&& -4095 <= call.raw <= i32::MAX
    &&& raw == if call.raw < 0 { -1i64 } else { call.raw }
}

// Signal state is the state observed by the same raw ABI used for setup.
pub(super) trait Kernel: raw_sigaction::Kernel {
    spec fn target(&self) -> Target;
    spec fn pid(&self) -> i64;
    spec fn tid(&self) -> i64;

    fn linux_target(&self) -> (target:Target) ensures target == self.target();

    fn syscall(&mut self, number:i64, args:[i64;6]) -> (raw:i64)
        requires admitted_call(old(self).target().abi(),old(self).pid(),old(self).tid(),number,args),
        ensures final(self).owner() == old(self).owner(), wake::undrained(old(self).schedule(),final(self).schedule()),
            final(self).disposition(17) == old(self).disposition(17),
            final(self).target() == old(self).target(),
            final(self).pid() == old(self).pid(), final(self).tid() == old(self).tid(),
            final(self).blocked() == old(self).blocked(),
            final(self).chronology() == old(self).chronology().push(Observation::StopSyscall(Syscall { number,args,raw })),
            -4095 <= raw <= i32::MAX,
            raw >= 0 ==> raw == success_value(old(self).target().abi(),old(self).pid(),old(self).tid(),number),
            forall|n:i32| #[trigger] final(self).disposition(n) == old(self).disposition(n);
    fn errno(&mut self) -> (error: i32)
        requires raw_observation(old(self).chronology(),-1i64),
        ensures final(self).owner() == old(self).owner(), final(self).schedule() == old(self).schedule(),
            final(self).chronology() == old(self).chronology().push(Observation::ReadErrno(error)),
            unit(old(self).chronology().last()->StopSyscall_0.raw) == Err(error),
            final(self).blocked() == old(self).blocked(),
            forall|n: i32| #[trigger] final(self).disposition(n) == old(self).disposition(n),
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

fn libc_family(target:Target) -> Libc {
    match target { Target::Gnu(_) => Libc::Gnu, Target::Musl(_) => Libc::Musl }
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

spec fn syscall_trace(number:i64,args:[i64;6],raw:i64) -> Seq<Observation> {
    let call = Observation::StopSyscall(Syscall { number,args,raw });
    if raw < 0 { seq![call,Observation::ReadErrno(-raw as i32)] } else { seq![call] }
}

spec fn syscall_result(raw:i64) -> Result<i64,i32> {
    if raw < 0 { Err(-raw as i32) } else { Ok(raw) }
}

fn linux_call<K:Kernel>(native:&mut K,number:i64,a:i64,b:i64,c:i64,d:i64,e:i64,f:i64) -> (r:i64)
    requires admitted_call(old(native).target().abi(),old(native).pid(),old(native).tid(),number,[a,b,c,d,e,f]),
    ensures wake::undisturbed(old(native),final(native)),
        final(native).target() == old(native).target(),
        final(native).pid() == old(native).pid(), final(native).tid() == old(native).tid(),
        ({
            let event = final(native).chronology().last();
            &&& final(native).chronology() == old(native).chronology().push(event)
            &&& event->StopSyscall_0.number == number
            &&& event->StopSyscall_0.args == [a,b,c,d,e,f]
        }),
        raw_observation(final(native).chronology(),r), -1 <= r <= i32::MAX,
        r >= 0 ==> r == success_value(old(native).target().abi(),old(native).pid(),old(native).tid(),number),
        final(native).blocked() == old(native).blocked(),
        forall|n:i32| #[trigger] final(native).disposition(n) == old(native).disposition(n),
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

#[verus_spec(r => ensures r.word == 0, r.members() == ISet::<i32>::empty(),)]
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
fn only_signal(signal: i32, libc: Libc) -> Mask {
    include!(concat!(env!("NATIVE_STOP"), "/new.rs"))
}

#[verus_spec(r =>
    requires raw_observation(old(io).chronology(),raw as i64),
    ensures final(io).owner() == old(io).owner(), final(io).schedule() == old(io).schedule(),
        r == unit(old(io).chronology().last()->StopSyscall_0.raw),
        final(io).chronology() == match r {
            Ok(()) => old(io).chronology(),
            Err(error) => old(io).chronology().push(Observation::ReadErrno(error)),
        },
        final(io).blocked() == old(io).blocked(), final(io).disposition(17) == old(io).disposition(17),
        forall|n: i32| #[trigger] final(io).disposition(n) == old(io).disposition(n),
        final(io).target() == old(io).target(), final(io).pid() == old(io).pid(), final(io).tid() == old(io).tid(),
)]
fn check_errno<K: Kernel>(io: &mut K, raw: i32) -> Outcome {
    // The generated production function calls its result argument 'result'.
    let result = raw;
    include!(concat!(env!("NATIVE_DELIVERY"), "/errno.rs"))
}

#[verus_spec(r =>
    requires admitted_call(old(native).target().abi(),old(native).pid(),old(native).tid(),number,[args[0],args[1],args[2],0,0,0]),
    ensures wake::undisturbed(old(native),final(native)),
        final(native).target() == old(native).target(),
        final(native).pid() == old(native).pid(), final(native).tid() == old(native).tid(),
        ({
            let prior = old(native).chronology();
            let log = final(native).chronology();
            let first = log[prior.len() as int];
            &&& first is StopSyscall
            &&& r == syscall_result(first->StopSyscall_0.raw)
            &&& log == prior + syscall_trace(number,[args[0],args[1],args[2],0,0,0],first->StopSyscall_0.raw)
        }),
        final(native).blocked() == old(native).blocked(),
        r matches Ok(value) ==> value == success_value(old(native).target().abi(),old(native).pid(),old(native).tid(),number),
)]
fn stop_syscall<K: Kernel>(native: &mut K, number: i64, args: [i64; 3]) -> Result<i64, i32> {
    include!(concat!(env!("NATIVE_STOP"), "/syscall.rs"))
}

verus! {

// These adapters interpret the libc return and the exact errno together.
// The shared production check_errno body is checked by the syscall adapter.
fn install_action<K:Kernel>(native:&mut K,signal:i32,action:&Action,saved:&mut Action) -> (r:Outcome)
    requires catchable_stop(signal), default_action(*action), wake::guarded(old(native)),
    ensures wake::undisturbed(old(native),final(native)),
        final(native).blocked() == old(native).blocked(),
        final(native).chronology() == old(native).chronology().push(final(native).chronology().last()),
        final(native).chronology().last() matches Observation::Action(call,raw,_) &&
            call == raw_sigaction::action_call(old(native).target(),signal,*action,true) && r == unit(raw),
        r is Err ==> final(native).disposition(signal) == old(native).disposition(signal),
        r is Ok ==> *final(saved) == observed_action(old(native).target(),old(native).disposition(signal),old(saved).sa_restorer),
{
    let target = native.linux_target();
    let (result,_) = raw_sigaction::change_action(native,target,signal,*action,Some(*saved));
    match result {
        Ok(Some(value)) => { *saved = value; Ok(()) },
        Err(e) => Err(e),
        Ok(None) => { proof { assert(false); } unreachable!() },
    }
}

fn restore_action<K:Kernel>(native:&mut K,signal:i32,action:&Action,null:bool) -> (r:Outcome)
    requires catchable_stop(signal), null, wake::guarded(old(native)),
    ensures wake::undisturbed(old(native),final(native)),
        wake::prefix(old(native).chronology(),final(native).chronology()),
        signals::stop_restore(old(native).chronology(),final(native).chronology(),signal),
        final(native).chronology().last() matches Observation::Action(call,raw,_) &&
            call == raw_sigaction::action_call(old(native).target(),signal,*action,false) && r == unit(raw),
        final(native).blocked().members().contains(signal) == old(native).blocked().members().contains(signal),
{
    let target = native.linux_target();
    let ghost start = *native;
    let result = raw_sigaction::change_action(native,target,signal,*action,None).0;
    proof {
        let prior = start.blocked().word;
        let next = native.blocked().word;
        if next != prior {
            assert(next == prior & !(0x300000000u64 & !0x40100u64));
            let bit = (signal - 1) as u32;
            assert((prior & (1u64 << bit) != 0) == (next & (1u64 << bit) != 0))
                by(bit_vector) requires 19 <= bit <= 21, next == prior & !(0x300000000u64 & !0x40100u64);
        }
    }
    match result {
        Ok(_) => Ok(()),
        Err(e) => Err(e),
    }
}

fn change_mask<K:Kernel>(native:&mut K, signal:i32,how:i32,only:&Mask,null:bool) -> (r:Outcome)
    requires catchable_stop(signal), how == 0 || how == 1, null, wake::guarded(old(native)),
        only.members() == ISet::<i32>::empty().insert(signal),
    ensures wake::undisturbed(old(native),final(native)),
        wake::prefix(old(native).chronology(),final(native).chronology()),
        final(native).chronology() == old(native).chronology().push(final(native).chronology().last()),
        final(native).chronology().last() matches Observation::Mask(call,raw,_) &&
            call == raw_signals::mask_call(old(native).target(),how,*only,false) && r == unit(raw)
            && call.input.members() == ISet::<i32>::empty().insert(signal),
        r is Err ==> final(native).blocked() == old(native).blocked(),
        r is Ok ==> final(native).blocked().members() =~= (if how == 0 {
            old(native).blocked().members().insert(signal)
        } else {
            old(native).blocked().members().remove(signal)
        }),
{
    let ghost before = *native;
    let target = native.linux_target();
    let (r,_) = raw_signals::change_mask(native,target,how,*only,false);
    proof {
        raw_signals::mask_members(target,before.blocked(),how,*only,false);
        let singleton = only.members();
        assert(!raw_signals::internal(false).contains(signal));
        assert(raw_signals::mask_call(target,how,*only,false).input.members() =~= singleton);
        let eligible = effective(singleton,target is Musl);
        assert(eligible =~= singleton) by {
            assert forall|n:i32| #[trigger] eligible.contains(n) == singleton.contains(n) by { }
        }
        assert(!eligible.contains(17));
        assert(wake::same_guard(&before,native));
    }
    match r { Ok(_) => Ok(()), Err(e) => Err(e) }
}

}

#[verus_spec(r =>
    requires catchable_stop(signal), wake::guarded(old(native)),
    ensures wake::undisturbed(old(native),final(native)),
        final(native).chronology() == old(native).chronology().push(final(native).chronology().last()),
        ({
            let step = final(native).chronology().last();
            let action = Action { sa_sigaction:0, sa_mask:Mask { word:0 }, sa_flags:0, sa_restorer:Restorer::Absent };
            &&& step matches Observation::Action(call,raw,_)
            &&& call == raw_sigaction::action_call(old(native).target(),signal,action,true)
            &&& match r {
                Ok(saved) => unit(raw) is Ok
                    && saved == observed_action(old(native).target(),old(native).disposition(signal),Restorer::Absent),
                Err(errno) => unit(raw) == Err(errno),
            }
        }),
        final(native).blocked() == old(native).blocked(),
        r is Err ==> final(native).disposition(signal) == old(native).disposition(signal),
)]
fn install_default<K: Kernel>(native: &mut K, signal: i32) -> Result<Action, i32> {
    let libc = libc_family(native.linux_target());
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
    closed spec fn chronology(&self) -> Seq<Observation> { self.native.chronology() }
    closed spec fn owner(&self) -> (int,i32) { self.native.owner() }
    closed spec fn connected(&self) -> bool {
        catchable_stop(self.signal) && self.only.members() == ISet::<i32>::empty().insert(self.signal)
            && wake::guarded(&self.native)
    }

    closed spec fn child_signal(&self) -> (bool,usize,u64) {
        wake::child_guard(&self.native)
    }

    closed spec fn stop_signal(&self) -> i32 { self.signal }
    closed spec fn mask(&self) -> Mask { self.native.blocked() }

    fn install_default(&mut self) -> Result<Action, i32> {
        let ghost history = self.native.chronology();
        let result = install_default(&mut self.native, self.signal);
        proof { wake::prefix_push(history,self.native.chronology().last()); }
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
        proof_decl! { let ghost before = *native; }
        let result = include!(concat!(env!("NATIVE_STOP"), "/unblock.rs"));
        proof! {
            let step = native.chronology().last();
            assert(native.chronology() == before.chronology().push(step));
            assert(step->Mask_0 == raw_signals::mask_call(before.target(),1,*only,false));
        }
        self.stage = Ghost(StopPhase::Unblocked(self.stage@->Raised_0,result));
        result
    }

    fn reblock(&mut self) -> Outcome {
        let native = &mut self.native;
        let signal = self.signal;
        let only = &self.only;
        proof_decl! { let ghost before = *native; }
        let result = include!(concat!(env!("NATIVE_STOP"), "/reblock.rs"));
        proof! {
            let step = native.chronology().last();
            assert(native.chronology() == before.chronology().push(step));
            assert(step->Mask_0 == raw_signals::mask_call(before.target(),0,*only,false));
        }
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
        proof_decl! { let ghost before = *native; }
        let result = include!(concat!(env!("NATIVE_STOP"), "/restore.rs"));
        proof! {
            let step = native.chronology().last();
            assert(step->Action_0 == raw_sigaction::action_call(before.target(),signal,*action,false));
        }
        self.stage = Ghost(StopPhase::Restored(self.stage@->Reblocked_1,self.stage@->Reblocked_2,result));
        result
    }
}

spec fn queued<K:Kernel>(a:&K,b:&K,signal:i32,result:Outcome) -> bool {
    let n = opcodes(a.target().abi());
    let prior = a.chronology();
    let log = b.chronology();
    let at = prior.len() as int;
    let pid = log[at]->StopSyscall_0.raw;
    let tid = log[at + 1]->StopSyscall_0.raw;
    let sent = log[at + 2]->StopSyscall_0.raw;
    let first = prior + syscall_trace(n.pid,[0i64,0,0,0,0,0],pid);
    let second = first + syscall_trace(n.tid,[0i64,0,0,0,0,0],tid);
    &&& log[at] is StopSyscall
    &&& if pid < 0 { log == first && result == unit(pid) } else {
        &&& pid == a.pid() && log[at + 1] is StopSyscall
        &&& if tid < 0 { log == second && result == unit(tid) } else {
            &&& tid == a.tid() && log[at + 2] is StopSyscall
            &&& log == second + syscall_trace(n.send,[pid,tid,signal as i64,0,0,0],sent)
            &&& result == unit(sent)
        }
    }
}

fn queue<K:Kernel>(native:&mut K,signal:i32) -> (r:Outcome)
    ensures wake::undisturbed(old(native),final(native)), queued(old(native),final(native),signal,r),
        signals::stop_queue(old(native).chronology(),final(native).chronology(),r is Ok),
        final(native).blocked() == old(native).blocked(),
{
    let numbers = machine_numbers(native.linux_target().architecture());
    let r = queue_source(native,signal,numbers);
    proof {
        let prior = old(native).chronology();
        let log = native.chronology();
        assert forall|i:int| 0 <= i < prior.len() implies #[trigger] log[i] == prior[i] by { }
        let at = prior.len() as int;
        let calls = if r is Ok { log.len() - at } else { log.len() - at - 1 };
        assert(1 <= calls <= 3);
        assert forall|i:int| at <= i < at + calls implies #[trigger] log[i] is StopSyscall by {
            let pid = log[at]->StopSyscall_0.raw;
            let tid = log[at + 1]->StopSyscall_0.raw;
            if i == at + 1 { assert(pid >= 0); }
            if i == at + 2 { assert(pid >= 0 && tid >= 0); }
        }
    }
    r
}

fn queue_source<K:Kernel>(native:&mut K,signal:i32,numbers:Numbers) -> (r:Outcome)
    requires numbers == opcodes(old(native).target().abi()),
    ensures wake::undisturbed(old(native),final(native)), queued(old(native),final(native),signal,r),
        final(native).blocked() == old(native).blocked(),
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
    requires catchable_stop(signal), wake::guarded(&native),
    ensures io.signal == signal, io.only.members() =~= ISet::empty().insert(signal),
        io.phase() is Ready, io.native == native, io.connected(),
)]
fn new_stop<K: Kernel>(native: K, signal: i32) -> Stop<K> {
    let libc = libc_family(native.linux_target());
    Stop {
        native,
        signal,
        only: only_signal(signal, libc),
        stage: verus_exec_expr!(Ghost(StopPhase::Ready)),
    }
}

#[verus_spec(r =>
    requires catchable_stop(signal), wake::guarded(&native),
    ensures reports(r.1.phase(),signal,*old(unrestored_stop),*final(unrestored_stop),r.0),
        wake::undisturbed(&native,&r.1.native),
        signals::stop_history(native.chronology(),r.1.native.chronology(),signal),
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
    include!(concat!(env!("NATIVE_STOP"), "/report.rs"))
}
