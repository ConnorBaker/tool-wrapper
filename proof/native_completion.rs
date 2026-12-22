//! The returning completion protocol on the parent actor after command retirement.

use crate::completion::CompletionState as State;
use crate::native_commit;
use crate::native_diagnostic;
use crate::native_fcntl::Target;
use crate::native_wait::Error;
use crate::scratch_lease::{
    ReleaseKernel,
    public::{ProducerScratch, ReleaseCut, drop_owner, release_ready, used_owner},
};
use crate::{completion::ExitDirective, launch, producer};
use vstd::prelude::*;

verus! {

pub(crate) trait CallbackEffects<C>: ReleaseKernel + native_diagnostic::Actor {
    spec fn discarded(&self,before:&Self,callback:C) -> bool;
    spec fn completed(&self,before:&Self,callback:C,result:Result<(),Error>) -> bool;

    fn observe_discard(&mut self,callback:Ghost<C>)
        ensures final(self).discarded(old(self),callback@), native_commit::retains(old(self),final(self));

    // Only sample the caller's effects. The observer never receives the
    // executable callback or chooses the result of its invocation.
    fn observe_return(&mut self,callback:Ghost<C>,reply:&Result<(),Error>)
        ensures final(self).completed(old(self),callback@,*reply), native_commit::retains(old(self),final(self));
}

pub(crate) trait Invoke: Sized {
    #[verifier::prophetic]
    spec fn callable(self) -> bool;
    #[verifier::prophetic]
    spec fn called(self,reply:Result<(),Error>) -> bool;
    fn invoke(self) -> (reply:Result<(),Error>)
        requires self.callable(),
        ensures self.called(reply);
}

impl<C:FnOnce()->Result<(),Error>> Invoke for C {
    #[verifier::prophetic]
    open spec fn callable(self) -> bool { self.requires(()) }
    #[verifier::prophetic]
    open spec fn called(self,reply:Result<(),Error>) -> bool { self.ensures((),reply) }
    fn invoke(self) -> Result<(),Error> { crate::producer::call_completion(self) }
}

pub(crate) struct EmptyCompletion;

impl Invoke for EmptyCompletion {
    #[verifier::prophetic]
    open spec fn callable(self) -> bool { true }
    #[verifier::prophetic]
    open spec fn called(self,reply:Result<(),Error>) -> bool { reply == Ok(()) }
    fn invoke(self) -> Result<(),Error> {
        crate::producer::no_completion()
    }
}

impl<K:ReleaseKernel+native_diagnostic::Actor> CallbackEffects<EmptyCompletion> for K {
    open spec fn discarded(&self,before:&Self,_:EmptyCompletion) -> bool { *self == *before }
    open spec fn completed(&self,before:&Self,_:EmptyCompletion,_:Result<(),Error>) -> bool {
        *self == *before
    }

    fn observe_discard(&mut self,_:Ghost<EmptyCompletion>) {}

    fn observe_return(&mut self,_:Ghost<EmptyCompletion>,_:&Result<(),Error>) {}
}

pub(crate) struct ResourceCut<K,C> {
    pub(crate) state:State<C,Error>,
    pub(crate) scratch:ReleaseCut<K>,
}

#[verifier::prophetic]
pub(crate) open spec fn ordered<K:CallbackEffects<C>,C:Invoke>(
    scratch:ProducerScratch, after:K, cut:ResourceCut<K,C>,
) -> bool {
    let ready = cut.scratch.after;
    &&& used_owner(scratch,cut.scratch)
    &&& native_commit::retains(&ready,&after)
    &&& match cut.state {
        State::Discarded(callback) => after.discarded(&ready,callback),
        State::Completed(callback,reply) => callback.called(reply) && after.completed(&ready,callback,reply),
    }
}

type Ready<K> = (K,Ghost<ReleaseCut<K>>);
type Done<K,C> = (K,Ghost<ResourceCut<K,C>>);

pub(crate) fn finish<K:CallbackEffects<C>, C:Invoke>(
    actor:K, target:Target, report:launch::Report<Error>, scratch:ProducerScratch, callback:C,
) -> (r:(Done<K,C>,Result<ExitDirective,Error>))
    requires release_ready(&actor,scratch), callback.callable(),
    ensures r.0.1@.scratch.before == actor, ordered(scratch,r.0.0,r.0.1@),
        producer::finished(report.result(),r.0.1@.state,callback,r.1), native_commit::retains(&actor,&r.0.0),
{
    let release = |s:ProducerScratch|
        -> (r:Ready<K>)
        requires s == scratch,
        ensures used_owner(s,r.1@), r.1@.before == actor, r.1@.after == r.0, native_commit::retains(&actor,&r.0),
    { drop_owner(s,actor,target) };
    let discard = |ready:Ready<K>, c:C|
        -> (r:Done<K,C>)
        ensures r.1@.state == State::Discarded(c), r.1@.scratch == ready.1@,
            r.0.discarded(&ready.0,c), native_commit::retains(&ready.0,&r.0),
    {
        let (mut actor,cut) = ready;
        let ghost key = c;
        drop(c);
        actor.observe_discard(Ghost(key));
        (actor,Ghost(ResourceCut {state:State::Discarded(key),scratch:cut@}))
    };
    let invoke = |ready:Ready<K>, c:C|
        -> (r:(Done<K,C>,Result<(),Error>))
        requires c.callable(),
        ensures c.called(r.1), r.0.1@.state == State::Completed(c,r.1), r.0.1@.scratch == ready.1@,
            r.0.0.completed(&ready.0,c,r.1), native_commit::retains(&ready.0,&r.0.0),
    {
        let (mut actor,cut) = ready;
        let ghost key = c;
        let reply = c.invoke();
        actor.observe_return(Ghost(key),&reply);
        ((actor,Ghost(ResourceCut {state:State::Completed(key,reply),scratch:cut@})),reply)
    };
    let r = producer::finish(report,scratch,callback,release,discard,invoke);
    proof { native_commit::retain(&actor,&r.0.1@.scratch.after,&r.0.0); }
    r
}

}
