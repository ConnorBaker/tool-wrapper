//! A job-control request stays outstanding up to the first decision
//! with a known child stop, even when the signal and status arrive
//! in different iterations. A mismatch consumes the request too.
use crate::child::{self, Child, WaitError};
use crate::native_wait as wait;
use crate::routing;
use crate::supervision::{self, Admission, Delivery, JobControl, owned_poll};
use crate::wake::{self, Observation};
use vstd::prelude::*;

verus! {
type Log = Seq<Observation>;

// A receipt of CONT or a continued wait cancels the request. A live
// poll with a stop to compare also settles it, regardless of equality.
pub(super) open spec fn settles(a:Admission,p:Log,i:int)->bool {
    match p[i] {
        Observation::Receive(r) => matches!(r.raw,18|20|21|22),
        Observation::Wait(w) => owned_poll(p,i,a) &&
            ((w.raw>0 && child::decoded(w.status->Some_0)==Some(Child::Continued))
                || routing::resting(a,p.take(i+1))),
        _ => false,
    }
}

pub(super) open spec fn asks(e:Observation,s:i32)->bool {
    e matches Observation::Receive(r) && r.raw==s && matches!(s,20|21|22)
}

pub(super) open spec fn last(a:Admission,p:Log,i:int,s:i32)->bool {
    &&& a.first<=i<p.len() && asks(p[i],s)
    &&& forall|j:int| i<j<p.len() ==> !#[trigger] settles(a,p,j)
}

#[verifier::opaque]
pub(super) open spec fn outstanding(a:Admission,p:Log,s:i32)->bool {
    exists|i:int| #[trigger] last(a,p,i,s)
}

pub(super) open spec fn due(a:Admission,p:Log,s:i32)->bool {
    owned_poll(p,p.len()-1,a) && supervision::stopped(p,a,s) && outstanding(a,p.drop_last(),s)
}

pub(super) open spec fn reflects(a:Admission,p:Log,request:Option<i32>)->bool {
    forall|s:i32| #[trigger] outstanding(a,p,s) == (request==Some(s))
}

pub(super) proof fn initial(a:Admission,p:Log)
    requires a.first==p.len(),
    ensures reflects(a,p,None),
{ reveal(outstanding); }

// A prefix has one meaning. To extend it, supply just the last
// decisive observation in the suffix, or show there was none.
proof fn extend(a:Admission,p:Log,q:Log,old:Option<i32>,new:Option<i32>,cut:int)
    requires a.first<=p.len(), wake::prefix(p,q), p.len()<=cut<=q.len(),
        if cut==p.len() { reflects(a,p,old) && new==old }
        else { settles(a,q,cut-1) && forall|s:i32| #[trigger] asks(q[cut-1],s)==(new==Some(s)) },
        forall|j:int| cut<=j<q.len() ==> !#[trigger] settles(a,q,j)
            || (new is None && forall|s:i32| !#[trigger] asks(q[j],s)),
    ensures reflects(a,q,new),
{
    reveal(outstanding);
    assert forall|s:i32| #[trigger] outstanding(a,q,s) == (new==Some(s)) by {
        if outstanding(a,q,s) {
            let i=choose|i:int| #[trigger] last(a,q,i,s);
            assert(settles(a,q,i));
            assert(i<cut);
            if cut==p.len() {
                assert(p[i]==q[i]);
                assert forall|j:int| i<j<p.len() implies !#[trigger] settles(a,p,j) by {
                    assert(!settles(a,q,j));
                    assert(q[j]==p[j] && q.take(j+1) =~= p.take(j+1));
                }
                assert(last(a,p,i,s));
                assert(outstanding(a,p,s));
            } else { assert(i==cut-1); }
        } else if new==Some(s) {
            if cut==p.len() {
                assert(outstanding(a,p,s));
                let i=choose|i:int| #[trigger] last(a,p,i,s);
                assert(p[i]==q[i]);
                assert forall|j:int| i<j<q.len() implies !#[trigger] settles(a,q,j) by {
                    if j<cut { assert(!settles(a,p,j)); assert(q[j]==p[j] && q.take(j+1) =~= p.take(j+1)); }
                }
                assert(last(a,q,i,s));
            } else { assert(last(a,q,cut-1,s)); }
        }
    }
}

proof fn unique(a:Admission,p:Log,s:i32,t:i32)
    requires a.pid>0, supervision::stopped(p,a,s), supervision::stopped(p,a,t),
    ensures s==t,
{
    let i=choose|i:int| supervision::observed_stop(p,i,a,s);
    let j=choose|j:int| supervision::observed_stop(p,j,a,t);
    assert(supervision::replaces(p[i],supervision::Slot::Stop));
    assert(supervision::replaces(p[j],supervision::Slot::Stop));
    assert(i==j);
}

pub(super) proof fn decision<E:WaitError>(a:Admission,p:Log,q:Log,job:JobControl,c:Child)
    requires a.pid>0, a.first<=p.len(), reflects(a,p,job.requested),
        wait::complete(p,q,(a.handle,a.pid),wait::FLAGS),
        supervision::observed_wait::<E>(a,q,wait::FLAGS,Ok(c)), !(c is Exited),
        owned_poll(q,q.len()-1,a),
        job.observed(c).0.stopped_by matches Some(s) ==> supervision::stopped(q,a,s),
        job.observed(c).0.stopped_by is None ==> !routing::resting(a,q),
    ensures reflects(a,q,job.observed(c).0.matched().0.requested),
        forall|s:i32| #[trigger] due(a,q,s) == (job.observed(c).0.matched().1==Some(s)),
{
    wait::poll_events(p,q,(a.handle,a.pid));
    let prior=q.drop_last();
    assert(wake::prefix(p,prior));
    assert forall|i:int| p.len()<=i<prior.len() implies !#[trigger] settles(a,prior,i) by {
        assert(prior[i]==q[i]);
    }
    extend(a,p,prior,job.requested,job.requested,p.len() as int);
    let after=job.observed(c).0;
    let matched=after.matched();
    let i=q.len()-1;
    assert(q[i]==q.last() && q.take(i+1) =~= q);
    if let Some(t)=after.stopped_by { routing::stopped(a,q,t); }
    assert forall|s:i32| #[trigger] due(a,q,s) == (matched.1==Some(s)) by {
        if supervision::stopped(q,a,s) {
            routing::stopped(a,q,s);
            unique(a,q,s,after.stopped_by->Some_0);
        }
    }
    extend(a,prior,q,job.requested,matched.0.requested,
        if settles(a,q,i) { i+1 } else { i });
}

// A suspension and any CONT repoll or forward cannot introduce a new
// stop request. Of the raw receipts, only the delivered one can.
pub(super) proof fn notified(a:Admission,p:Log,from:Log,got:Log,q:Log,job:JobControl,d:Option<Delivery<i32>>)
    requires a.first<=p.len(), reflects(a,p,job.requested), wake::prefix(p,from),
        forall|i:int| p.len()<=i<from.len() ==> !(#[trigger] from[i] is Wait || from[i] is Receive),
        routing::arrival(from,got,a.target,d), if d is Some { routing::exchange(a,got,q) } else { got==q },
    ensures reflects(a,q,match d { None=>job.requested, Some(msg)=>job.requested_by(&msg.kind).requested }),
{
    let new=match d { None=>job.requested, Some(msg)=>job.requested_by(&msg.kind).requested };
    let checked=if d is Some { choose|k:Log| routing::interval(a,got,k,q) } else { got };
    if checked!=got { wait::poll_events(got,checked,(a.handle,a.pid)); }
    assert(wake::prefix(checked,q));
    wake::prefix_transitive(got,checked,q);
    wake::prefix_transitive(from,got,q);
    wake::prefix_transitive(p,from,q);
    let k=got.len()-1;
    assert(q[k]==got.last());
    let cut=if settles(a,q,k) { k+1 } else { p.len() as int };
    assert forall|j:int| cut<=j<q.len() implies !#[trigger] settles(a,q,j)
        || (new is None && forall|s:i32| !#[trigger] asks(q[j],s)) by {
        if j<from.len() { assert(from[j]==q[j]); }
        else if j<got.len() { assert(got[j]==q[j]); }
        else if j<checked.len() { assert(checked[j]==q[j]); }
        else { assert(q[j]==q.last()); }
    }
    extend(a,p,q,job.requested,new,cut);
}

// Every shared CONT repoll follows a receipt which already cancelled
// any outstanding request. It cannot be a suspension point.
pub(super) proof fn repoll(a:Admission,got:Log,p:Log)
    requires a.first<got.len(), got.last() matches Observation::Receive(r) && r.raw==18,
        wait::complete(got,p,(a.handle,a.pid),wait::FLAGS),
    ensures forall|s:i32| !#[trigger] due(a,p,s),
{
    wait::poll_events(got,p,(a.handle,a.pid));
    reveal(outstanding);
    let early=p.drop_last();
    let k=got.len()-1;
    assert(early[k]==got.last());
    assert forall|s:i32| !#[trigger] due(a,p,s) by {
        if outstanding(a,early,s) {
            let i=choose|i:int| #[trigger] last(a,early,i,s);
            assert(settles(a,early,k));
            if i>k { assert(early[i]==p[i]); }
        }
    }
}

}
