//! A primary history may end at its first terminal wait or failure.
//! Only a live observation can justify further child supervision.

use crate::child::{self, Child, WaitError, WaitStatus};
use crate::job;
use crate::launch::{CommandResult, Report, Stage};
use crate::native_delivery as receive;
use crate::native_signals::LinuxSignalIo;
use crate::raw_sigaction::Kernel as SignalKernel;
use crate::native_wait as wait;
use crate::reap::{self, ChildCleanup};
use crate::signals::SignalIo;
use crate::signals::UnrestoredStop;
use crate::supervision::{self, Admission, owned_poll};
use crate::wake::{self, Observation};
use vstd::prelude::*;

verus! {
type Log = Seq<Observation>;

// A second poll without an intervening receipt is justified only by
// EINTR or a completed shared CONT repoll which needed no send.
pub(super) open spec fn poll_due(a:Admission,p:Log)->bool {
    a.first==p.len() || (a.first<p.len() && match p.last() {
        Observation::Receive(r) => r.raw>0,
        Observation::ReadErrno(e) => e==4 && p[p.len()-2] is Receive,
        Observation::Kill(_) => true,
        Observation::Wait(w) => w.raw == -4 || exists|got:Log| got.len()<p.len()
            && #[trigger] crate::routing::interval(a,got,p,p),
        _ => false,
    })
}

pub(super) open spec fn allowed(a:Admission,log:Log,i:int)->bool {
    let event=log[i];
    &&& i==a.first ==> event is Wait
    &&& event matches Observation::Wait(w) ==> {
        &&& w.owner==(a.handle,a.pid) && w.flags==wait::FLAGS && wait::valid_poll(w)
        &&& if w.raw == -4 { i+1<log.len() && log[i+1] is Wait }
            else { i+1==log.len() || owned_poll(log,i,a) }
    }
    &&& origin(a,log,i)
    &&& event matches Observation::ReadErrno(e) ==> e==4 || !(log[i-1] is Receive) || i+1==log.len()
}

pub(super) open spec fn origin(a:Admission,log:Log,i:int)->bool {
    let event=log[i];
    &&& !(event matches Observation::Wait(w) && w.flags!=11) ==>
        forall|s:i32| #[trigger] job::due(a,log.take(i),s)==crate::signals::stop_action(event,s,true)
    &&& event is Receive ==> a.first<i && match log[i-1] {
        Observation::Wait(_) => owned_poll(log,i-1,a),
        Observation::Action(..) => true,
        Observation::Receive(r) => a.target is Musl && r.raw == -4,
        _ => false,
    }
    &&& event matches Observation::Wait(w) ==> w.flags==11 ==> poll_due(a,log.take(i))
    &&& event matches Observation::Receive(r) ==> {
        &&& r.request==receive::request(crate::native_task::HOST,r.request.mask)
        &&& r.request.mask.members()==receive::watched() && receive::answer(r)
        &&& r.raw<0 ==> i+1<log.len() && if r.raw == -4 && a.target is Musl {
            log[i+1] matches Observation::Receive(next) && next.request==r.request
        } else { log[i+1]==Observation::ReadErrno((-r.raw) as i32) }
    }
    &&& event matches Observation::ReadErrno(e) ==> a.first<i && 0<e<=4095 && match log[i-1] {
        Observation::Receive(r) => r.raw == -e && (e==4 ==> a.target is Gnu),
        Observation::StopSyscall(c) => c.raw == -e,
        _ => false,
    }
}

#[verifier::opaque]
pub(super) open spec fn sequence(a:Admission,log:Log)->bool {
    &&& a.first<=log.len()
    &&& forall|i:int| a.first<=i<log.len() ==> #[trigger] allowed(a,log,i)
}

pub(super) open spec fn history(a:Admission,log:Log)->bool {
    a.first<log.len() && sequence(a,log) && crate::routing::routed(a,log)
}

// The only error before the first poll is refusal of implicit output pipes.
pub(super) open spec fn failed<E:WaitError>(a:Admission,log:Log,error:E,stop:Option<UnrestoredStop<E>>)->bool {
    if a.pipes()!=(false,false) { log.len()==a.first }
    else { supervision::primary(a,log,error,stop) && history(a,log) }
}

pub(super) proof fn before_cleanup<E:WaitError>(a:Admission,log:Log,error:E,cleanup:ChildCleanup<E>,
    stop:Option<UnrestoredStop<E>>)->(cut:Log)
    requires supervision::failure(a,error,cleanup,log,stop),
    ensures a.first<=cut.len(), failed(a,cut,error,stop),
        reap::cleanup(a,cut,log,error,cleanup), wake::prefix(cut,log),
{
    reveal(supervision::failure);
    choose|p:Log| #[trigger] reap::cleanup(a,p,log,error,cleanup) && failed(a,p,error,stop)
}

pub(super) open spec fn live(a:Admission,log:Log)->bool {
    &&& a.first<=log.len() && sequence(a,log)
    &&& a.first<log.len() ==> match log.last() {
        Observation::Wait(_) => owned_poll(log,log.len()-1,a),
        Observation::ReadErrno(e) if log[log.len()-2] is Receive => e==4,
        _ => true,
    }
}

pub(super) proof fn begin(a:Admission,log:Log)
    requires a.first==log.len(),
    ensures live(a,log), poll_due(a,log),
{ reveal(sequence); }

proof fn append(a:Admission,prior:Log,log:Log)
    requires live(a,prior), wake::prefix(prior,log),
        forall|i:int| prior.len()<=i<log.len() ==> #[trigger] allowed(a,log,i),
    ensures sequence(a,log),
{
    reveal(sequence);
    assert forall|i:int| a.first<=i<log.len() implies #[trigger] allowed(a,log,i) by {
        if i<prior.len() {
            assert(allowed(a,prior,i));
            assert(log[i]==prior[i]);
            assert(log.take(i) =~= prior.take(i));
            if i>a.first { assert(log[i-1]==prior[i-1]); }
            if i+1<prior.len() { assert(log[i+1]==prior[i+1]); }
            else { assert(log[i]==prior.last()); }
        }
    }
}

pub(super) proof fn polled(a:Admission,prior:Log,log:Log)
    requires a.pid>0, live(a,prior), poll_due(a,prior), wait::complete(prior,log,(a.handle,a.pid),wait::FLAGS),
    ensures sequence(a,log),
{
    wait::poll_events(prior,log,(a.handle,a.pid));
    if a.first<prior.len() { assert(prior[prior.len()-1]==prior.last()); }
    if a.first<prior.len() && (prior.last() matches Observation::Wait(w) && w.raw != -4) {
        let got=choose|p:Log| p.len()<prior.len() && #[trigger] crate::routing::interval(a,p,prior,prior);
        job::repoll(a,got,prior);
    }
    assert forall|i:int| prior.len()<=i<log.len() implies #[trigger] allowed(a,log,i) by {
        if i==prior.len() { assert(log.take(i) =~= prior); }
        else { assert(log.take(i)[i-1]==log[i-1] && log.take(i).last()==log[i-1]); }
        if i+1<log.len() { assert(log[i+1] is Wait); }
        else { assert(log[i]==log.last()); }
    }
    append(a,prior,log);
}

pub(super) proof fn between(a:Admission,prior:Log,log:Log)
    requires a.first<prior.len(), live(a,prior), wake::prefix(prior,log),
        prior.len()<log.len() ==> forall|s:i32| #[trigger] job::due(a,prior,s)
            ==crate::signals::stop_action(log[prior.len() as int],s,true),
        forall|i:int| prior.len()<=i<log.len() ==> {
            let event=#[trigger] log[i];
            &&& !(event is Wait || event is Receive)
            &&& event matches Observation::Action(c,_,_) ==> c.collect ==> i==prior.len()
            &&& event matches Observation::ReadErrno(e) ==> prior.len()<i && 0<e<=4095
                && (log[i-1] matches Observation::StopSyscall(c) && c.raw == -e)
        },
    ensures live(a,log),
{
    assert forall|i:int| prior.len()<=i<log.len() implies #[trigger] allowed(a,log,i) by {
        if i==prior.len() { assert(log.take(i) =~= prior); }
        else { assert(log.take(i)[i-1]==log[i-1]); }
    }
    append(a,prior,log);
    if log.len()>prior.len() { assert(log[log.len()-1]==log.last()); }
    else { assert(log =~= prior); }
}

pub(super) proof fn received(a:Admission,prior:Log,log:Log)
    requires a.first<prior.len(), live(a,prior),
        prior.last() is Wait || prior.last() is Action,
        forall|s:i32| !#[trigger] job::due(a,prior,s),
        receive::receive_events(prior,log,log[prior.len() as int]->Receive_0.request,a.target),
    ensures sequence(a,log), receive::notice(receive::signal_calls(log).last()->Receive_0) is Ok ==>
        live(a,log) && poll_due(a,log),
{
    let calls=receive::signal_calls(log);
    assert(log[prior.len() as int] is Receive);
    assert forall|i:int| prior.len()<=i<log.len() implies #[trigger] allowed(a,log,i) by {
        if i==prior.len() { assert(log[i-1]==prior.last() && log.take(i) =~= prior); }
        else { assert(log.take(i)[i-1]==log[i-1]); }
        if i+1<calls.len() { assert(log[i+1] is Receive); }
        if i+1==calls.len() { assert(log[i]==calls.last()); }
        if i==calls.len() { assert(log[i-1]==calls.last()); }
    }
    append(a,prior,log);
    receive::interruption(calls.last()->Receive_0);
    assert(log[calls.len()-1]==calls.last());
}

// Count any consuming raw answer before assuming which child or
// command it belongs to. Only the report determines the expected word.
pub(super) open spec fn terminal(event:Observation,word:WaitStatus)->bool {
    event matches Observation::Wait(w) && w.raw>0 && w.status==Some(word.0)
        && child::decoded(word.0)==Some(Child::Exited(word))
}

pub(super) open spec fn targeted(a:Admission,event:Observation)->bool {
    event matches Observation::Wait(w) ==> w.owner==(a.handle,a.pid)
        && (w.flags==11 || w.flags==1 || w.flags==0) && wait::valid_poll(w)
}

pub(super) open spec fn reaped<E>(r:reap::Completed<E>,word:WaitStatus)->bool {
    r==Ok(word) || (r matches Err((_,ChildCleanup::Reaped(s))) && s==word)
}

// The same errno has different consequences at the ordinary poll,
// ownership probe and blocking reap. Only the probe returns EINTR.
pub(super) open spec fn explained<E:WaitError>(a:Admission,log:Log,i:int,outcome:CommandResult<E>)->bool {
    let event=log[i];
    &&& origin(a,log,i) && targeted(a,event)
    &&& event matches Observation::Wait(w) ==> w.raw<0 ==> {
        let e=E::os((-w.raw) as i32);
        if w.raw == -4 && w.flags!=1 {
            i+1<log.len() && (log[i+1] matches Observation::Wait(next) && next.flags==w.flags && next.owner==w.owner)
        } else {
            outcome matches CommandResult::SupervisionFailed {error,cleanup,..}
                && match w.flags {
                    1 => cleanup==ChildCleanup::ProbeFailed(e),
                    0 => cleanup==ChildCleanup::WaitFailed(e),
                    _ => error==e,
                }
        }
    }
    &&& event matches Observation::Receive(r) ==> r.raw<0 && r.raw != -4 ==>
        (outcome matches CommandResult::SupervisionFailed {error,..} && error==E::os((-r.raw) as i32))
}

proof fn last_error<E:WaitError>(a:Admission,log:Log,error:E,stop:Option<UnrestoredStop<E>>)
    requires a.pid>0, history(a,log), supervision::primary(a,log,error,stop),
    ensures !no_fault(a.first,log), log.last() is Wait ==> supervision::observed_wait(a,log,wait::FLAGS,Err(error)),
        log.last() matches Observation::ReadErrno(e) ==> error==E::os(e),
{
    reveal(sequence);
    let i=log.len()-1;
    assert(allowed(a,log,i));
    assert(log[i]==log.last());
    if supervision::received(log,Err(error)) {
        let calls=receive::signal_calls(log);
        receive::interruption(calls.last()->Receive_0);
        assert(log[i-1]==calls.last());
        if let Observation::ReadErrno(e)=log.last() { receive::last_error(log,e); }
    } else if !supervision::observed_wait(a,log,wait::FLAGS,Err(error)) {
        let (p,s)=choose|p:Log,s:i32| #[trigger] supervision::observed_suspend(a,p,log,s,Err(error),stop);
        stop_result(a,p,log,s,Err(error),stop);
    }
}

proof fn recovery<E:WaitError>(a:Admission,cut:Log,log:Log,error:E,cleanup:ChildCleanup<E>,
    stop:Option<UnrestoredStop<E>>,i:int,word:WaitStatus)
    requires a.pid>0, cut.len()<=i<log.len(), reap::cleanup(a,cut,log,error,cleanup),
    ensures explained(a,log,i,crate::launch::command_result(Err((error,cleanup)),stop)),
        terminal(log[i],word)==(i+1==log.len() && cleanup==ChildCleanup::Reaped(word)),
        terminal(log[i],word) ==> log[i]->Wait_0.flags!=11,
{
    wait::poll_abi();
    let probe=cut.push(log[cut.len() as int]);
    let kill=probe.push(log[probe.len() as int]);
    if wait::reaping(kill,log,(a.handle,a.pid)) {
        wait::reap_events(kill,log,(a.handle,a.pid));
        if kill.len()<=i && i+1<log.len() { assert(log[i+1] is Wait); }
    }
    if i==cut.len() { assert(log[i]==probe.last()); }
    if i==probe.len() { assert(log[i]==kill.last()); }
    if i+1==log.len() { assert(log[i]==log.last()); }
}

pub(super) proof fn at<E:WaitError>(a:Admission,r:reap::Completed<E>,log:Log,end:wake::Schedule,
    stop:Option<UnrestoredStop<E>>,i:int,word:WaitStatus)
    requires a.pid>0, supervision::accounted(a,r,log,end,stop), a.first<=i<log.len(),
    ensures explained(a,log,i,crate::launch::command_result(r,stop)),
        terminal(log[i],word)==(i+1==log.len() && reaped(r,word)),
        terminal(log[i],word) ==> (log[i]->Wait_0.flags==11)==(r==Ok(word)),
{
    wait::poll_abi();
    reveal(sequence);
    if let Err((e,cleanup))=r {
        let cut=before_cleanup(a,log,e,cleanup,stop);
        if i<cut.len() {
            assert(allowed(a,cut,i));
            assert(log[i]==cut[i]);
            assert(log.take(i) =~= cut.take(i));
            if a.first<i { assert(log[i-1]==cut[i-1]); }
            if i+1<cut.len() {
                assert(allowed(a,cut,i+1));
                assert(log[i+1]==cut[i+1]);
                if i+2==cut.len() { assert(log[i+1]==cut.last()); }
            } else { assert(log[i]==cut.last()); }
            last_error(a,cut,e,stop);
        } else { recovery(a,cut,log,e,cleanup,stop,i,word); }
    } else {
        assert(allowed(a,log,i));
        if i+1==log.len() { assert(log[i]==log.last()); }
        else {
            assert(allowed(a,log,i+1));
            if i+2==log.len() { assert(log[i+1]==log.last()); }
        }
    }
}

// Wait and receive interruptions remain retryable. Forwarding errors and
// musl's internal unmask before sigaction do not abort supervision.
pub(super) open spec fn fatal(event:Observation)->bool {
    match event {
        Observation::Wait(w) => w.flags==wait::FLAGS && w.raw<0 && w.raw != -4,
        Observation::Receive(r) => r.raw<0 && r.raw != -4,
        Observation::StopSyscall(c) => c.raw<0,
        Observation::Action(_,raw,_) => raw<0,
        Observation::Mask(m,raw,_) => raw<0 && m.input!=crate::signals::private_unmask(),
        _ => false,
    }
}

pub(super) open spec fn no_fault(first:nat,log:Log)->bool {
    forall|i:int| first<=i<log.len() ==> !fatal(#[trigger] log[i])
}

proof fn tail_fault(installed:Log,queued:Log,eligible:Log,blocked:Log,log:Log,s:i32,
    phase:crate::signals::StopPhase<crate::native_stop::Action,i32>)
    requires crate::signals::stop_tail(installed,queued,eligible,blocked,log,s,phase),
    ensures log.last() is Action, phase is Restored,
        no_fault(installed.len(),log) <==> phase->Restored_0 is Ok && phase->Restored_1 is Ok && phase->Restored_2 is Ok,
{
    let reserved = crate::signals::private_unmask();
    assert((crate::signals::private_unmask().word & (1u64 << 32u32)) != 0 && (crate::signals::private_unmask().word & (1u64 << 33u32)) != 0) by (compute);
    assert(reserved.members().contains(33) && reserved.members().contains(34));
    assert(reserved.members()!=ISet::<i32>::empty().insert(s));
    assert(log[log.len()-1]==log.last());
    assert(log[blocked.len()-1]==blocked.last());
    assert(log[eligible.len()-1]==eligible.last());
    // A failed identity query or tgkill ends with the syscall and one errno read.
    assert(log[queued.len()-2]==queued[queued.len()-2]);
}

proof fn stop_result<E:WaitError>(a:Admission,prior:Log,log:Log,s:i32,
    r:Result<(),E>,stop:Option<UnrestoredStop<E>>)
    requires supervision::observed_suspend(a,prior,log,s,r,stop),
    ensures log.last() is Action, r is Ok <==> no_fault(prior.len(),log),
{
    hide(crate::signals::stop_tail);
    let (phase,raw,restore)=choose|phase:crate::signals::StopPhase<crate::native_stop::Action,i32>,
        raw:Result<(),i32>,restore:Option<UnrestoredStop<i32>>|
        crate::signals::stop_history(prior,log,s,phase)
        && #[trigger] crate::native_stop::reports(phase,s,None,restore,raw)
        && r==supervision::from_os(raw) && stop==supervision::stop_error(restore);
    if log[prior.len() as int]->Action_1 >= 0 {
        let installed=prior.push(log[prior.len() as int]);
        let (q,u,b)=choose|q:Log,u:Log,b:Log| #[trigger] crate::signals::stop_tail(installed,q,u,b,log,s,phase);
        tail_fault(installed,q,u,b,log,s,phase);
    }
}

pub(super) proof fn exit_criterion<E:WaitError>(a:Admission,r:reap::Completed<E>,log:Log,end:wake::Schedule,
    stop:Option<UnrestoredStop<E>>)
    requires a.pid>0, a.pipes()==(false,false), supervision::accounted(a,r,log,end,stop),
    ensures r==Ok(end.terminal) <==> no_fault(a.first,log),
{
    if let Err((e,cleanup))=r {
        let cut=before_cleanup(a,log,e,cleanup,stop);
        last_error(a,cut,e,stop);
        assert forall|j:int| a.first<=j<cut.len() implies #[trigger] cut[j]==log[j] by {}
    } else {
        reveal(supervision::returned_stops);
        assert forall|i:int| a.first<=i<log.len() implies !fatal(#[trigger] log[i]) by {
            if supervision::ordinary(log[i]) { at(a,r,log,end,stop,i,end.terminal); }
            else {
                let (p,q,s)=choose|p:Log,q:Log,s:i32| #[trigger] supervision::returned_at::<E>(a,log,i,p,q,s);
                stop_result::<E>(a,p,q,s,Ok(()),None);
                assert(log[i]==q[i]);
            }
        }
    }
}

pub(super) open spec fn reports<E>(outcome:CommandResult<E>,word:WaitStatus)->bool {
    outcome==CommandResult::Exited(word) || (outcome matches CommandResult::SupervisionFailed {
        cleanup:ChildCleanup::Reaped(w), .. } && w==word)
}

// A wait on an already waitable child leaves no reason to enter
// signal service again, even after an interruption or during cleanup.
pub(super) open spec fn reached_waitability(a:Admission,log:Log,i:int)->bool {
    a.start.waitable_at<=a.start.now || exists|j:int| a.first<=j<=i &&
        (#[trigger] log[j] matches Observation::Wait(w) && a.start.waitable_at<=w.at)
}

pub(super) open spec fn wait_only(a:Admission,log:Log,i:int)->bool {
    log[i] matches Observation::Wait(w) && a.start.waitable_at<=w.at && w.owner==(a.handle,a.pid)
        && (w.raw<0 || terminal(log[i],a.start.terminal)) && {
            if w.raw == -4 && w.flags!=1 {
                i+1<log.len() && (log[i+1] matches Observation::Wait(next) && next.flags==w.flags)
            } else if w.raw<0 && w.raw != -10 && w.flags==11 {
                i+2==log.len() && (log[i+1] matches Observation::Wait(next) && next.flags==1)
            } else { i+1==log.len() }
        }
}

proof fn only_waits(a:Admission,r:reap::Completed<wait::Error>,log:Log,end:wake::Schedule,
    stop:Option<UnrestoredStop<wait::Error>>,i:int)
    requires a.pid>0, supervision::accounted(a,r,log,end,stop), a.first<=i<log.len(), reached_waitability(a,log,i),
    ensures wait_only(a,log,i),
    decreases i,
{
    wait::poll_abi();
    reveal(sequence);
    if i>a.first && reached_waitability(a,log,i-1) {
        only_waits(a,r,log,end,stop,i-1);
        assert(log[i-1]->Wait_0.at<log[i]->Wait_0.at);
    }
    at(a,r,log,end,stop,i,a.start.terminal);
    if let Err((e,cleanup))=r {
        let cut=before_cleanup(a,log,e,cleanup,stop);
        let j=cut.len() as int;
        if i<j {
            assert(allowed(a,cut,i));
            assert(log[i]==cut[i]);
        }
        if j<log.len() {
            let probe=cut.push(log[j]);
            if j<i {
                wait::reap_events(probe.push(log[j+1]),log,(a.handle,a.pid));
            } else if j<=i+1 {
                assert(probe.last()==log[j]);
                assert(a.start.waitable_at<=log[j]->Wait_0.at);
                assert(log==probe);
            }
        }
    } else { assert(allowed(a,log,i)); }
    assert(log[i] is Wait && a.start.waitable_at<=log[i]->Wait_0.at);
}

// At the public boundary there is a unique position for each reported
// terminal word. It precedes restoration, including on cleanup.
pub(super) proof fn caller<S:SignalKernel,K:crate::native_pipes::native_parent::ForkTimeline,const MUSL:bool>(
    before:&K, command:&crate::native_pipes::Command, leased:bool, prior:&LinuxSignalIo<S,MUSL>,
    release:&crate::native_pipes::native_parent::ParentRelease<LinuxSignalIo<S,MUSL>,K>,
    report:Report<wait::Error>, j:int,word:WaitStatus)
    requires release.session(before,command,leased,prior,report),
    ensures ({
        let log=release.restored.chronology();
        let start=prior.chronology().len();
        &&& crate::launch::notifications(&release.restored,release.stage)
        &&& !(release.stage is Initial) ==> {
            let calls=release.restored.observations();
            let pending=calls[calls.len()-3].schedules().1.pending;
            let sample=log[log.len()-2]->Action_2;
            match release.stage {
                Stage::Spawned(a,_,Some(done)) => pending || a.start.notify_at() <= sample.at ==>
                    sample.signals.contains(17) || wake::may_drain(a.first,done.chronology),
                _ => pending ==> sample.signals.contains(17),
            }
        }
        &&& release.stage matches Stage::Spawned(a,_,Some(done)) ==>
            wake::offered(a.start) && wait::timed(a.first,log.take(done.chronology.len() as int),a.start,done.schedule)
            && (report.outcome==CommandResult::Exited(done.schedule.terminal) <==>
                a.pipes()==(false,false) && no_fault(a.first,done.chronology))
        &&& reports(report.outcome,word) ==> (release.stage matches Stage::Spawned(a,_,Some(done))
            && start<=a.first<done.chronology.len()<=log.len() && terminal(log[done.chronology.len()-1],word)
            && (log[done.chronology.len()-1]->Wait_0.flags==11)==(report.outcome==CommandResult::Exited(word)))
        &&& release.stage matches Stage::Spawned(a,_,Some(done)) ==>
            a.first<=j<done.chronology.len() ==> explained(a,log,j,report.outcome)
                && (reached_waitability(a,done.chronology,j) ==> wait_only(a,done.chronology,j))
        &&& start<=j<log.len() && !(log[j] is Action || log[j] is Mask) ==> (release.stage matches Stage::Spawned(a,_,Some(done))
            && start<=a.first<=j<done.chronology.len() && explained(a,log,j,report.outcome)
            && (terminal(log[j],word)==(j+1==done.chronology.len() && reports(report.outcome,word)))
            && (terminal(log[j],word) ==> (log[j]->Wait_0.flags==11)==(report.outcome==CommandResult::Exited(word))))
    }),
{
    reveal(crate::launch::signal_reported);
    crate::routing::supervised(prior,&release.restored,release.stage,j);
    let log=release.restored.chronology();
    if let Stage::Spawned(a,_,Some(done))=release.stage {
        let cut=done.chronology;
        assert(log.take(cut.len() as int) =~= cut);
        if a.pipes()==(false,false) { exit_criterion(a,done.completed,cut,done.schedule,done.stop); }
        if reports(report.outcome,word) {
            let i=cut.len()-1;
            at(a,done.completed,cut,done.schedule,done.stop,i,word);
            assert(cut[i]==log[i]);
        }
        if a.first<=j<cut.len() {
            at(a,done.completed,cut,done.schedule,done.stop,j,word);
            if reached_waitability(a,cut,j) { only_waits(a,done.completed,cut,done.schedule,done.stop,j); }
            assert(cut[j]==log[j]);
            assert(cut.take(j) =~= log.take(j));
            if a.first<j { assert(cut[j-1]==log[j-1]); }
            if j+1<cut.len() { assert(cut[j+1]==log[j+1]); }
        }
    }
}

}
