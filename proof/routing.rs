//! A delivery and its optional forwarding attempt form one interval of the
//! child's primary history. Cleanup has a separate terminal action.

use crate::child::{Child, WaitError};
use crate::launch::{self, CommandResult, Report, Stage};
use crate::native_delivery as receive;
use crate::native_forward as send;
use crate::native_signals::{Call, Linux, LinuxSignalIo};
use crate::native_wait as wait;
use crate::primary;
use crate::reap::{self, ChildCleanup};
use crate::signals::{self, SignalIo, UnrestoredStop};
use crate::supervision::{self as child_io, Admission, Delivery, Slot, Target};
use crate::wake::{self, Observation};
use vstd::prelude::*;

verus! {
type Log = Seq<Observation>;

pub(super) open spec fn message(event:Observation) -> bool {
    event matches Observation::Receive(r) && r.raw>0 && r.raw!=17
}

pub(super) open spec fn delivered(event:Observation) -> bool {
    message(event) && (event matches Observation::Receive(r) && r.code is Some && r.raw<=64
        && r.request==receive::request(crate::native_task::HOST,r.request.mask)
        && r.request.mask.members()==receive::watched() && receive::watched().contains(r.raw as i32))
}

pub(super) open spec fn seen(event:Observation,d:Delivery<i32>)->bool {
    delivered(event) && (event matches Observation::Receive(r) && r.raw==d.signal
        && d.from_kernel==(r.code==Some(128i32)) && d.kind==crate::native_delivery::kind(d.signal))
}

pub(super) open spec fn arrival(prior:Log, log:Log, target:crate::native_fcntl::Target, delivery:Option<Delivery<i32>>) -> bool {
    &&& receive::receive_events(prior,log,log[prior.len() as int]->Receive_0.request,target)
    &&& forall|i:int| prior.len()<=i<log.len() ==> {
        let event=#[trigger] log[i];
        &&& !(event is Wait || event is Kill)
        &&& message(event) == (i+1==log.len() && delivery is Some)
    }
    &&& delivery matches Some(d) ==> log.len()>prior.len() && seen(log.last(),d)
}

pub(super) closed spec fn resting(a:Admission, log:Log) -> bool {
    exists|s:i32| #[trigger] child_io::stopped(log,a,s)
}

// A terminal or failed repoll ends the interval without a send. On
// return to a live shared child, terminal broadcasts already reached
// the group. A user CONT requires a still-current stopped wait.
pub(super) open spec fn interval(a:Admission, got:Log, checked:Log, end:Log) -> bool {
    let r=got.last()->Receive_0;
    let shared=a.group is Shared;
    let cont=shared && r.raw==18;
    let kernel=r.code==Some(128i32);
    let tty=shared && kernel && matches!(r.raw,2|3|20|21|22);
    let live=child_io::owned_poll(checked,checked.len()-1,a);
    let target=if shared { Target::Process } else { Target::Group };
    &&& a.first<got.len() && delivered(got.last())
    &&& if cont { wait::complete(got,checked,(a.handle,a.pid),wait::FLAGS) } else { checked==got }
    &&& match send::address(a.pid,target) {
        Some(pid) if !tty && (!cont || (live && (kernel || resting(a,checked)))) =>
            send::attempted(end,checked,pid,r.raw as i32),
        _ => end==checked,
    }
}

pub(super) open spec fn covers(a:Admission,log:Log,i:int,got:Log,checked:Log,end:Log) -> bool {
    &&& interval(a,got,checked,end) && wake::prefix(end,log)
    &&& i+1==got.len() || (i+1==end.len() && checked.len()<end.len())
}

#[verifier::opaque]
pub(super) open spec fn routed(a:Admission,log:Log) -> bool {
    &&& a.first<=log.len()
    &&& forall|i:int| a.first<=i<log.len() && (message(#[trigger] log[i]) || log[i] is Kill) ==>
        exists|got:Log,checked:Log,end:Log| #[trigger] covers(a,log,i,got,checked,end)
}

pub(super) proof fn empty(a:Admission,log:Log)
    requires log.len()==a.first,
    ensures routed(a,log), !resting(a,log),
{ reveal(routed); }

proof fn keep(a:Admission,prior:Log,log:Log, i:int)
    requires routed(a,prior), wake::prefix(prior,log), a.first<=i<prior.len(), message(log[i]) || log[i] is Kill,
    ensures exists|got:Log,checked:Log,end:Log| #[trigger] covers(a,log,i,got,checked,end),
{
    reveal(routed);
    assert(log[i]==prior[i]);
    let (p,q,r)=choose|p:Log,q:Log,r:Log| #[trigger] covers(a,prior,i,p,q,r);
    wake::prefix_transitive(r,prior,log);
    assert(covers(a,log,i,p,q,r));
}

pub(super) proof fn silent(a:Admission,prior:Log,log:Log)
    requires routed(a,prior), wake::prefix(prior,log),
        forall|i:int| prior.len()<=i<log.len() ==> !(message(#[trigger] log[i]) || log[i] is Kill),
    ensures routed(a,log),
{
    reveal(routed);
    assert forall|i:int| a.first<=i<log.len() && (message(#[trigger] log[i]) || log[i] is Kill) implies
        exists|got:Log,checked:Log,end:Log| #[trigger] covers(a,log,i,got,checked,end) by {
        keep(a,prior,log,i);
    }
}

pub(super) open spec fn exchange(a:Admission,got:Log,end:Log) -> bool {
    exists|checked:Log| #[trigger] interval(a,got,checked,end)
}

pub(super) proof fn dispatch(a:Admission,prior:Log,got:Log,end:Log)
    requires routed(a,prior), wake::prefix(prior,got), exchange(a,got,end),
        forall|i:int| prior.len()<=i<got.len()-1 ==> !(message(#[trigger] got[i]) || got[i] is Kill),
    ensures routed(a,end), primary::poll_due(a,end),
{
    reveal(routed);
    let checked=choose|p:Log| interval(a,got,p,end);
    if got!=checked { wait::poll_events(got,checked,(a.handle,a.pid)); }
    assert(wake::prefix(checked,end));
    wake::prefix_transitive(got,checked,end);
    wake::prefix_transitive(prior,got,end);
    if got!=checked && checked==end { assert(interval(a,got,end,end)); }
    assert forall|i:int| a.first<=i<end.len() && (message(#[trigger] end[i]) || end[i] is Kill) implies
        exists|p:Log,q:Log,r:Log| #[trigger] covers(a,end,i,p,q,r) by {
        if i<prior.len() { keep(a,prior,end,i); }
        else {
            if i<got.len() { assert(end[i]==got[i]); }
            if i<checked.len() { assert(end[i]==checked[i]); }
            assert(covers(a,end,i,got,checked,end));
        }
    }
}

proof fn earlier(a:Admission,prior:Log,log:Log,i:int,s:i32)
    requires wake::prefix(prior,log), i<prior.len(), child_io::observed_stop(log,i,a,s),
    ensures resting(a,prior),
{
    assert(log[i]==prior[i]);
    assert forall|j:int| i<j<prior.len() implies !child_io::replaces(#[trigger] prior[j],Slot::Stop) by {
        assert(prior[j]==log[j]);
    }
    assert(child_io::observed_stop(prior,i,a,s));
    assert(child_io::stopped(prior,a,s));
}

pub(super) proof fn unchanged(a:Admission,prior:Log,log:Log)
    requires wake::prefix(prior,log),
        forall|i:int| prior.len()<=i<log.len() ==> !(#[trigger] log[i] is Wait),
    ensures !resting(a,prior) ==> !resting(a,log),
{
    if resting(a,log) {
        let s=choose|s:i32| child_io::stopped(log,a,s);
        let i=choose|i:int| child_io::observed_stop(log,i,a,s);
        earlier(a,prior,log,i,s);
    }
}

// Interruptions cannot add or supersede a stopped wait. A continued
// status invalidates every earlier stopped observation of this child.
pub(super) proof fn polled<E:WaitError>(a:Admission,prior:Log,log:Log,result:Result<Child,E>)
    requires a.pid>0, primary::live(a,prior), primary::poll_due(a,prior), wait::complete(prior,log,(a.handle,a.pid),wait::FLAGS),
        child_io::observed_wait(a,log,wait::FLAGS,result),
    ensures primary::sequence(a,log), routed(a,prior) ==> routed(a,log),
        child_io::owned_poll(log,log.len()-1,a) ==> (result matches Ok(c) && !(c is Exited)),
        result==Ok(Child::Continued) || (result==Ok(Child::Unchanged) && !resting(a,prior)) ==> !resting(a,log),
{
    wait::poll_events(prior,log,(a.handle,a.pid));
    primary::polled(a,prior,log);
    if routed(a,prior) { silent(a,prior,log); }
    assert(log[log.len()-1]==log.last());
    if resting(a,log) && (result==Ok(Child::Continued) || result==Ok(Child::Unchanged)) {
        let s=choose|s:i32| child_io::stopped(log,a,s);
        let i=choose|i:int| child_io::observed_stop(log,i,a,s);
        let last=log.len()-1;
        assert(log[last]==log.last());
        assert(i<last);
        assert(!child_io::replaces(log[last],Slot::Stop));
        assert(result!=Ok(Child::Continued));
        earlier(a,prior,log,i,s);
    }
}

pub(super) proof fn suspension<E:WaitError>(a:Admission,prior:Log,log:Log,signal:i32,
    result:Result<(),E>, stop:Option<crate::signals::UnrestoredStop<E>>)
    requires routed(a,prior), primary::live(a,prior), child_io::observed_suspend(a,prior,log,signal,result,stop),
        forall|s:i32| #[trigger] crate::job::due(a,prior,s)==(signal==s),
    ensures routed(a,log), primary::live(a,log), log.last() is Action,
        forall|i:int| prior.len()<=i<log.len() ==> !(#[trigger] log[i] is Wait || log[i] is Receive),
{
    let phase=choose|phase:crate::signals::StopPhase<crate::native_stop::Action,i32>|
        crate::signals::stop_history(prior,log,signal,phase);
    crate::signals::stop_events(prior,log,signal,phase);
    primary::between(a,prior,log);
    silent(a,prior,log);
}

pub(super) proof fn stopped(a:Admission,log:Log,s:i32)
    requires child_io::stopped(log,a,s),
    ensures resting(a,log),
{}

// A caller can identify the matching receipt in the original log. The
// interval between receipt and send contains just the optional repoll.
pub(super) open spec fn paired(a:Admission,log:Log,i:int,j:int) -> bool {
    let signal=log[i]->Receive_0.raw;
    &&& a.first<=i<j<log.len() && delivered(log[i])
    &&& log[j] matches Observation::Kill(k) && k.number==send::KILL && send::valid_reply(k.raw)
        && k.signal==signal && (if a.group is Shared { k.address==a.pid } else { a.pid>1 && k.address== -a.pid })
    &&& (j>i+1)==(a.group is Shared && signal==18)
    &&& forall|t:int| i<t<j ==> (#[trigger] log[t] matches Observation::Wait(w)
        && w.owner==(a.handle,a.pid) && w.flags==wait::FLAGS)
}

pub(super) proof fn ordered(a:Admission,log:Log,i:int,j:int,p:int,q:int)
    requires paired(a,log,i,j), paired(a,log,p,q),
    ensures (i==p)==(j==q), (i<p)==(j<q),
{}

proof fn forwarded(a:Admission,cut:Log,log:Log,j:int)
    requires routed(a,cut), wake::prefix(cut,log), a.first<=j<cut.len(), log[j] is Kill,
    ensures exists|i:int| #[trigger] paired(a,log,i,j),
{
    reveal(routed);
    assert(cut[j]==log[j]);
    let (got,checked,end)=choose|p:Log,q:Log,r:Log| #[trigger] covers(a,cut,j,p,q,r);
    let i=got.len()-1;
    if got!=checked { wait::poll_events(got,checked,(a.handle,a.pid)); }
    assert(wake::prefix(checked,end));
    wake::prefix_transitive(end,cut,log);
    wake::prefix_transitive(checked,end,log);
    wake::prefix_transitive(got,checked,log);
    assert(log[i]==got.last());
    assert(log[j]==end.last());
    assert forall|t:int| i<t<j implies (#[trigger] log[t] matches Observation::Wait(w)
        && w.owner==(a.handle,a.pid) && w.flags==wait::FLAGS) by { assert(log[t]==checked[t]); }
    assert(paired(a,log,i,j));
}

pub(super) open spec fn cleanup_send<E:WaitError>(a:Admission,log:Log,j:int,error:E) -> bool {
    &&& error!=E::os(10) && a.first<j<log.len()
    &&& reap::probe_result::<E>(a,log.take(j),Ok(None))
    &&& send::attempted(log.take(j+1),log.take(j),a.pid,9)
}

proof fn recovery<E:WaitError>(a:Admission,cut:Log,log:Log,j:int,e:E,cleanup:ChildCleanup<E>)
    requires a.first<=cut.len()<=j<log.len(), log[j] is Kill, reap::cleanup(a,cut,log,e,cleanup),
    ensures cleanup_send(a,log,j,e),
{
    let probe=cut.push(log[cut.len() as int]);
    let kill=probe.push(log[probe.len() as int]);
    if wait::reaping(kill,log,(a.handle,a.pid)) { wait::reap_events(kill,log,(a.handle,a.pid)); }
    assert(j==probe.len());
    assert(log.take(j) =~= probe);
    assert(log.take(j+1) =~= kill);
}

pub(super) proof fn sent<E:WaitError>(a:Admission,r:reap::Completed<E>,log:Log,end:wake::Schedule,
    stop:Option<UnrestoredStop<E>>,j:int)
    requires child_io::accounted(a,r,log,end,stop), a.first<=j<log.len(), log[j] is Kill,
    ensures a.first<j,
        (exists|i:int| #[trigger] paired(a,log,i,j)) || (r matches Err((error,_)) && cleanup_send(a,log,j,error)),
{
    if let Err((error,cleanup))=r {
        let cut=primary::before_cleanup(a,log,error,cleanup,stop);
        if j<cut.len() { forwarded(a,cut,log,j); }
        else { recovery(a,cut,log,j,error,cleanup); }
    } else { forwarded(a,log,log,j); }
}

// Setup and restoration add only signal mask and action calls. This
// includes musl's optional extra unmask before installing a handler.
spec fn guard(prior:Log,log:Log,j:int) -> bool {
    wake::prefix(prior,log) && (prior.len()<=j<log.len() ==> log[j] is Mask || log[j] is Action)
}

proof fn two<S:Linux>(a:Call,b:Call,prior:Log,log:Log,j:int)
    requires signals::pair::<LinuxSignalIo<S>>(a,b,prior,log),
    ensures guard(prior,log,j),
{
    let mid=choose|mid:Log| #[trigger] LinuxSignalIo::<S>::recorded(a,prior,mid)
        && LinuxSignalIo::<S>::recorded(b,mid,log);
    wake::prefix_transitive(prior,mid,log);
    if j<mid.len() && 0<=j { assert(log[j]==mid[j]); }
}

pub(super) proof fn supervised<S:Linux>(prior:&LinuxSignalIo<S>,after:&LinuxSignalIo<S>,
    stage:Stage<signals::Mask,wait::Error>,j:int)
    requires launch::signal_history(prior,after,stage),
    ensures
        stage matches Stage::Spawned(a,_,Some(done)) ==>
            prior.chronology().len()<=a.first<done.chronology.len() && wake::prefix(done.chronology,after.chronology()),
        prior.chronology().len()<=j<after.chronology().len()
            && !(after.chronology()[j] is Mask || after.chronology()[j] is Action) ==>
            (stage matches Stage::Spawned(a,_,Some(done)) && a.first<=j<done.chronology.len()),
{
    reveal(launch::signal_history);
    let calls=after.observations();
    let i=prior.observations().len() as int;
    let start=prior.chronology();
    let log=after.chronology();
    let inside=start.len()<=j<log.len() && !(log[j] is Mask || log[j] is Action);
    if stage is Initial {
        if calls.len()==i+2 { two::<S>(calls[i],calls[i+1],start,log,j); }
        if calls.len()==i+3 {
            let mid=choose|mid:Log| #[trigger] signals::pair::<LinuxSignalIo<S>>(calls[i],calls[i+1],start,mid)
                && LinuxSignalIo::<S>::recorded(calls[i+2],mid,log);
            two::<S>(calls[i],calls[i+1],start,mid,j);
            if inside { assert(j<mid.len() && log[j]==mid[j]); }
        }
    } else {
        let ready=choose|ready:Log| {
            let end=match stage {Stage::Spawned(_,_,Some(done))=>done.chronology,_=>ready};
            &&& #[trigger] signals::pair::<LinuxSignalIo<S>>(calls[i],calls[i+1],start,ready)
            &&& wake::prefix(ready,end)
            &&& stage matches Stage::Spawned(child,_,_) ==> child.first==ready.len() && ready.len()<end.len()
            &&& signals::pair::<LinuxSignalIo<S>>(calls[i+2],calls[i+3],end,log)
        };
        let end=match stage {Stage::Spawned(_,_,Some(done))=>done.chronology,_=>ready};
        two::<S>(calls[i],calls[i+1],start,ready,j);
        two::<S>(calls[i+2],calls[i+3],end,log,j);
        if inside {
            assert(log[j]==end[j]);
            if j<ready.len() { assert(end[j]==ready[j]); }
        }
    }
}

// Consume just the public session postcondition, including the actual
// report, caller signal history and original admission for this attempt.
#[cfg(pinned_response)]
pub(super) proof fn caller<S:Linux,K:crate::native_pipes::native_parent::ForkTimeline>(
    before:&K, command:&crate::native_pipes::Command, leased:bool, prior:&LinuxSignalIo<S>,
    release:&crate::native_pipes::native_parent::ParentRelease<LinuxSignalIo<S>,K>, report:Report<wait::Error>, j:int)
    requires release.session(before,command,leased,prior,report),
        prior.chronology().len()<=j<release.restored.chronology().len(), release.restored.chronology()[j] is Kill,
    ensures ({
        let log=release.restored.chronology();
        let kill=log[j]->Kill_0.signal==9;
        release.stage matches Stage::Spawned(a,_,Some(done))
            && prior.chronology().len()<=a.first<j<done.chronology.len()
            && (!kill == (exists|i:int| #[trigger] paired(a,log,i,j)))
            && (kill == (report.outcome matches CommandResult::SupervisionFailed {error,..}
                && cleanup_send(a,log,j,error)))
    }),
{
    supervised(prior,&release.restored,release.stage,j);
    let a=release.stage->Spawned_0;
    let done=release.stage->Spawned_2->Some_0;
    let log=release.restored.chronology();
    let cut=done.chronology;
    assert(log[j]==cut[j]);
    sent(a,done.completed,cut,done.schedule,done.stop,j);
    assert(!receive::watched().contains(9i32));
    assert forall|i:int| #[trigger] paired(a,log,i,j) implies log[j]->Kill_0.signal!=9 by {}
    if exists|i:int| #[trigger] paired(a,cut,i,j) {
        let i=choose|i:int| paired(a,cut,i,j);
        assert(log[i]==cut[i]);
        assert forall|t:int| i<t<j implies (#[trigger] log[t] matches Observation::Wait(w)
            && w.owner==(a.handle,a.pid) && w.flags==wait::FLAGS) by { assert(log[t]==cut[t]); }
        assert(paired(a,log,i,j));
    } else {
        assert(log.take(j) =~= cut.take(j));
        assert(log.take(j+1) =~= cut.take(j+1));
    }
}

}
