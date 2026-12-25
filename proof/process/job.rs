//! What is still outstanding in one child's observation prefix?
//! The last decisive wait supplies the current stop. The last request
//! survives until a continue or a live poll with a stop to compare.
use crate::child::{self, Child, WaitError};
use crate::native_wait as wait;
use crate::routing;
use crate::supervision::{self, Admission, Delivery, JobControl, owned_poll};
use crate::wake::{self, Observation};
use vstd::prelude::*;

verus! {
type Log = Seq<Observation>;

// Interpret the native records directly. An empty poll with a known
// stop settles a request too, even when the two signal numbers differ.
#[verifier::opaque]
pub(super) open spec fn facts(a:Admission,p:Log) -> JobControl
    decreases p.len(),
{
    if p.len()<=a.first { JobControl { stopped_by:None, requested:None } }
    else {
        let prev=facts(a,p.drop_last());
        let e=p.last();
        let live=owned_poll(p,p.len()-1,a);
        let stopped_by = if supervision::replaces_stop(e) {
            match child::decoded(e->Wait_0.status->Some_0) {
                Some(Child::Stopped(s)) if live && e->Wait_0.raw == a.pid => Some(s),
                _ => None,
            }
        } else { prev.stopped_by };
        let requested=match e {
            Observation::Receive(r) if matches!(r.raw,18|20|21|22) =>
                if r.raw!=18 && routing::delivered(e) { Some(r.raw as i32) } else { None },
            Observation::Wait(w) if live && (stopped_by is Some
                || (w.raw>0 && child::decoded(w.status->Some_0)==Some(Child::Continued))) => None,
            _ => prev.requested,
        };
        JobControl { stopped_by, requested }
    }
}

pub(super) open spec fn due(a:Admission,p:Log,s:i32)->bool {
    owned_poll(p,p.len()-1,a) && facts(a,p).stopped_by==Some(s) && facts(a,p.drop_last()).requested==Some(s)
}

pub(super) proof fn catchable(a:Admission,p:Log,signal:i32)
    requires facts(a,p).requested==Some(signal),
    ensures crate::native_stop::catchable_stop(signal),
    decreases p.len(),
{
    reveal(facts);
    if p.len()>a.first && facts(a,p.drop_last()).requested==Some(signal) {
        catchable(a,p.drop_last(),signal);
    }
}

// An interrupted poll, an internal libc retry, and all calls outside
// wait and synchronous signal receipt preserve both observations.
pub(super) open spec fn neutral(e:Observation)->bool {
    match e {
        Observation::Wait(w) => w.raw == -4,
        Observation::Receive(r) => !matches!(r.raw,18|20|21|22),
        _ => true,
    }
}

pub(super) proof fn unchanged(a:Admission,p:Log,q:Log)
    requires a.pid>0, a.first<=p.len(), wake::prefix(p,q),
        forall|i:int| p.len()<=i<q.len() ==> neutral(#[trigger] q[i]),
    ensures facts(a,p)==facts(a,q),
    decreases q.len()-p.len(),
{
    if p.len()==q.len() { assert(p =~= q); }
    else {
        let prev=q.drop_last();
        assert forall|i:int| p.len()<=i<prev.len() implies neutral(#[trigger] prev[i]) by { assert(prev[i]==q[i]); }
        unchanged(a,p,prev);
        assert(q.last()==q[q.len()-1]);
        reveal(facts);
    }
}

proof fn interrupted(a:Admission,p:Log,q:Log)
    requires a.pid>0, a.first<=p.len(), wait::complete(p,q,(a.handle,a.pid),wait::FLAGS),
    ensures facts(a,q.drop_last())==facts(a,p),
{
    wait::poll_events(p,q,(a.handle,a.pid));
    let prior=q.drop_last();
    assert forall|i:int| p.len()<=i<prior.len() implies neutral(#[trigger] prior[i]) by { assert(prior[i]==q[i]); }
    unchanged(a,p,prior);
}

pub(super) proof fn decision<E:WaitError>(a:Admission,p:Log,q:Log,job:JobControl,c:Child)
    requires a.pid>0, a.first<=p.len(), facts(a,p)==job,
        wait::complete(p,q,(a.handle,a.pid),wait::FLAGS),
        supervision::observed_wait::<E>(a,q,wait::FLAGS,Ok(c)), !(c is Exited),
        owned_poll(q,q.len()-1,a),
    ensures facts(a,q)==job.polled(c).0,
        forall|s:i32| #[trigger] due(a,q,s) == (job.polled(c).1 == core::ops::ControlFlow::Continue(Some(s))),
{
    interrupted(a,p,q);
    assert(q[q.len()-1]==q.last());
    reveal(facts);
}

pub(super) proof fn notified(a:Admission,p:Log,q:Log,d:Option<Delivery>)
    requires a.pid>0, a.first<=p.len(), routing::arrival(p,q,a.target,d),
    ensures facts(a,q)==match d { None=>facts(a,p), Some(msg)=>facts(a,p).requested_by(msg.signal) },
{
    assert(q.last()==q[q.len()-1]);
    let prior=q.drop_last();
    assert forall|i:int| p.len()<=i<prior.len() implies neutral(#[trigger] prior[i]) by { assert(prior[i]==q[i]); }
    unchanged(a,p,prior);
    reveal(facts);
}

pub(super) proof fn repoll(a:Admission,got:Log,p:Log)
    requires a.pid>0, a.first<got.len(), got.last() matches Observation::Receive(r) && r.raw==18,
        wait::complete(got,p,(a.handle,a.pid),wait::FLAGS),
    ensures forall|s:i32| !#[trigger] due(a,p,s),
{
    interrupted(a,got,p);
    reveal(facts);
}

}
