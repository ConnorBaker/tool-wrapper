//! A primary history may end at its first terminal wait or failure.
//! Only a live observation can justify further child supervision.

use crate::child::{self, Child, WaitError, WaitStatus};
use crate::launch::{CommandResult, Report, Stage};
use crate::native_delivery as receive;
use crate::native_signals::{Linux, LinuxSignalIo};
use crate::native_wait as wait;
use crate::reap::{self, ChildCleanup};
use crate::signals::SignalIo;
use crate::signals::UnrestoredStop;
use crate::supervision::{self, Admission, owned_poll};
use crate::wake::{self, Observation};
use vstd::prelude::*;

verus! {
type Log = Seq<Observation>;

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
    ensures live(a,log),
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
            if i>a.first { assert(log[i-1]==prior[i-1]); }
            if i+1<prior.len() { assert(log[i+1]==prior[i+1]); }
            else { assert(log[i]==prior.last()); }
        }
    }
}

pub(super) proof fn polled(a:Admission,prior:Log,log:Log)
    requires live(a,prior), wait::complete(prior,log,(a.handle,a.pid),wait::FLAGS),
    ensures sequence(a,log),
{
    wait::poll_events(prior,log,(a.handle,a.pid));
    assert forall|i:int| prior.len()<=i<log.len() implies #[trigger] allowed(a,log,i) by {
        if i+1<log.len() { assert(log[i+1] is Wait); }
        else { assert(log[i]==log.last()); }
    }
    append(a,prior,log);
}

pub(super) proof fn between(a:Admission,prior:Log,log:Log)
    requires a.first<prior.len(), live(a,prior), wake::prefix(prior,log),
        forall|i:int| prior.len()<=i<log.len() ==> {
            let event=#[trigger] log[i];
            &&& !(event is Wait || event is Receive)
            &&& event matches Observation::ReadErrno(e) ==> prior.len()<i && 0<e<=4095
                && (log[i-1] matches Observation::StopSyscall(c) && c.raw == -e)
        },
    ensures live(a,log),
{
    append(a,prior,log);
    if log.len()>prior.len() { assert(log[log.len()-1]==log.last()); }
    else { assert(log =~= prior); }
}

pub(super) proof fn received(a:Admission,prior:Log,log:Log)
    requires a.first<prior.len(), live(a,prior),
        receive::receive_events(prior,log,log[prior.len() as int]->Receive_0.request,a.target),
    ensures sequence(a,log), receive::notice(receive::signal_calls(log).last()->Receive_0) is Ok ==> live(a,log),
{
    let calls=receive::signal_calls(log);
    assert(log[prior.len() as int] is Receive);
    assert forall|i:int| prior.len()<=i<log.len() implies #[trigger] allowed(a,log,i) by {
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
    requires supervision::primary(a,log,error,stop),
    ensures log.last() is Wait ==> supervision::observed_wait(a,log,wait::FLAGS,Err(error)),
        log.last() matches Observation::ReadErrno(e) ==> error==E::os(e),
{
    if supervision::received(log,Err(error)) {
        if let Observation::ReadErrno(e)=log.last() { receive::last_error(log,e); }
    } else if !supervision::observed_wait(a,log,wait::FLAGS,Err(error)) {
        let (p,s)=choose|p:Log,s:i32| #[trigger] supervision::observed_suspend(a,p,log,s,Err(error),stop);
        let phase=choose|phase:crate::signals::StopPhase<crate::native_stop::Action,i32>|
            crate::signals::stop_history(p,log,s,phase);
        crate::signals::stop_events(p,log,s,phase);
        assert(log.last() is Action);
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

pub(super) open spec fn reports<E>(outcome:CommandResult<E>,word:WaitStatus)->bool {
    outcome==CommandResult::Exited(word) || (outcome matches CommandResult::SupervisionFailed {
        cleanup:ChildCleanup::Reaped(w), .. } && w==word)
}

// At the public boundary there is a unique position for each reported
// terminal word. It precedes restoration, including on cleanup.
#[cfg(pinned_response)]
pub(super) proof fn caller<S:Linux,K:crate::native_pipes::native_parent::ForkTimeline>(
    before:&K, command:&crate::native_pipes::Command, leased:bool, prior:&LinuxSignalIo<S>,
    release:&crate::native_pipes::native_parent::ParentRelease<LinuxSignalIo<S>,K>,
    report:Report<wait::Error>, j:int,word:WaitStatus)
    requires release.session(before,command,leased,prior,report),
    ensures ({
        let log=release.restored.chronology();
        let start=prior.chronology().len();
        &&& reports(report.outcome,word) ==> (release.stage matches Stage::Spawned(a,_,Some(done))
            && start<=a.first<done.chronology.len()<=log.len() && terminal(log[done.chronology.len()-1],word)
            && (log[done.chronology.len()-1]->Wait_0.flags==11)==(report.outcome==CommandResult::Exited(word)))
        &&& start<=j<log.len() && !(log[j] is Action || log[j] is Mask) ==> (release.stage matches Stage::Spawned(a,_,Some(done))
            && start<=a.first<=j<done.chronology.len() && explained(a,log,j,report.outcome)
            && (terminal(log[j],word)==(j+1==done.chronology.len() && reports(report.outcome,word)))
            && (terminal(log[j],word) ==> (log[j]->Wait_0.flags==11)==(report.outcome==CommandResult::Exited(word))))
    }),
{
    crate::routing::supervised(prior,&release.restored,release.stage,j);
    let log=release.restored.chronology();
    if let Stage::Spawned(a,_,Some(done))=release.stage {
        let cut=done.chronology;
        if reports(report.outcome,word) {
            let i=cut.len()-1;
            at(a,done.completed,cut,done.schedule,done.stop,i,word);
            assert(cut[i]==log[i]);
        }
        if prior.chronology().len()<=j<log.len() && !(log[j] is Action || log[j] is Mask) {
            at(a,done.completed,cut,done.schedule,done.stop,j,word);
            assert(cut[j]==log[j]);
            if a.first<j { assert(cut[j-1]==log[j-1]); }
            if j+1<cut.len() { assert(cut[j+1]==log[j+1]); }
        }
    }
}

}
