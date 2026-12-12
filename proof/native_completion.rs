//! The returning completion protocol on the parent actor after command retirement.

use crate::completion::{Completion, CompletionState as State, Resources};
use crate::native_commit;
use crate::native_diagnostic;
use crate::native_fcntl::Target;
use crate::native_wait::Error;
use crate::scratch_diagnostic::Formatter;
use crate::scratch_lease::{
    ReleaseKernel,
    public::{ProducerScratch, ReleaseCut, drop_owner, holds_owner, release_ready, used_owner},
};
use vstd::prelude::*;

verus! {

pub(crate) trait CallbackEffects<C>: ReleaseKernel + native_diagnostic::Actor<Stderr=Self::Diagnostic> {
    type Diagnostic: Formatter;
    spec fn discarded(&self,before:&Self,callback:C) -> bool;
    spec fn completed(&self,before:&Self,callback:C,result:Result<(),Error>) -> bool;

    // The callback's destructor can change the namespace before release.
    // Only the still-borrowed descriptor must survive that opaque effect.
    fn observe_discard(&mut self,callback:Ghost<C>,protected:Ghost<ProducerScratch>)
        ensures final(self).discarded(old(self),callback@), native_commit::retains(old(self),final(self)),
            holds_owner(old(self),protected@) ==> holds_owner(final(self),protected@);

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
    fn invoke(self) -> Result<(),Error> { crate::public_producer::complete(self) }
}

pub(crate) struct EmptyCompletion;

impl Invoke for EmptyCompletion {
    #[verifier::prophetic]
    open spec fn callable(self) -> bool { true }
    #[verifier::prophetic]
    open spec fn called(self,reply:Result<(),Error>) -> bool { reply == Ok(()) }
    fn invoke(self) -> Result<(),Error> {
        let callback = include!(concat!(env!("PUBLIC_PRODUCER"),"/supervise-callback.rs"));
        crate::public_producer::complete(callback)
    }
}

impl<K:ReleaseKernel+native_diagnostic::Actor> CallbackEffects<EmptyCompletion> for K
    where K::Stderr:Formatter,
{
    type Diagnostic = K::Stderr;
    open spec fn discarded(&self,before:&Self,_:EmptyCompletion) -> bool { *self == *before }
    open spec fn completed(&self,before:&Self,_:EmptyCompletion,_:Result<(),Error>) -> bool {
        *self == *before
    }

    fn observe_discard(&mut self,_:Ghost<EmptyCompletion>,_protected:Ghost<ProducerScratch>) {}

    fn observe_return(&mut self,_:Ghost<EmptyCompletion>,_:&Result<(),Error>) {}
}

#[verifier::prophetic]
pub(crate) open spec fn ordered<K:CallbackEffects<C>,C:Invoke>(before:K,scratch:ProducerScratch,
    after:K,state:State<C,Error>,cut:Option<ReleaseCut<K>>) -> bool {
    match state {
        State::Unavailable => false,
        State::Pending => after == before && cut is None && release_ready(&after,scratch),
        State::CallbackDroppedOnError(callback) => cut is None && after.discarded(&before,callback)
            && native_commit::retains(&before,&after) && release_ready(&after,scratch),
        _ => cut matches Some(release) && used_owner(scratch,release) && match state {
            State::ScratchReleased => release.before == before && after == release.after,
            State::Discarded(callback) => release.before == before && after.discarded(&release.after,callback)
                && native_commit::retains(&release.after,&after),
            State::Completed(callback,reply) => release.before == before && callback.called(reply)
                && after.completed(&release.after,callback,reply)
                && native_commit::retains(&release.after,&after),
            State::ReleasedOnError(callback) => release.before.discarded(&before,callback) && after == release.after
                && native_commit::retains(&before,&release.before),
            _ => false,
        },
    }
}

#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(C)]
pub(crate) struct Native<K:CallbackEffects<C>,C:Invoke> {
    // The modeled native scratch owner moves with its actor into the
    // completion scope. The shared gate transfers that owner exactly once.
    current: Option<K>,
    scratch: ProducerScratch,
    entry: Ghost<(K,ProducerScratch)>,
    stage: Ghost<State<C,Error>>,
    cut: Ghost<Option<ReleaseCut<K>>>,
    target: Target,
}

impl<K:CallbackEffects<C>,C:Invoke> Native<K,C> {
    #[verifier::prophetic]
    #[verifier::type_invariant]
    spec fn consistent(self) -> bool {
        self.current matches Some(actor) ==> {
            &&& self.scratch == if self.stage@ is Pending || self.stage@ is CallbackDroppedOnError {
                self.entry@.1
            } else { None }
            &&& ordered(self.entry@.0,self.entry@.1,actor,self.stage@,self.cut@)
        }
    }
}

impl<K:CallbackEffects<C>,C:Invoke> Resources<C> for Native<K,C> {
    type Origin = (K,ProducerScratch);
    type Scratch = ();
    type Error = Error;
    type Discarded = ();

    closed spec fn origin(&self) -> Self::Origin { self.entry@ }
    closed spec fn state(&self) -> State<C,Error> {
        if self.current is None { State::Unavailable } else { self.stage@ }
    }
    closed spec fn discarded(callback:C,reply:()) -> bool { true }

    fn release_scratch(&mut self,_scratch:()) {
        proof { use_type_invariant(&*self); }
        let actor = self.current.take().unwrap();
        let scratch = self.scratch.take();
        let (actor,cut) = drop_owner(scratch,actor,self.target);
        self.cut = Ghost(Some(cut@));
        self.stage = Ghost(match self.stage@ {
            State::CallbackDroppedOnError(callback) => State::ReleasedOnError(callback),
            _ => State::ScratchReleased,
        });
        self.current = Some(actor);
    }

    fn discard(&mut self,callback:C) {
        proof { use_type_invariant(&*self); }
        let ghost key = callback;
        let protected = Ghost(self.scratch);
        let mut actor = self.current.take().unwrap();
        // The source pin fixes drop(callback) here. End its ownership
        // before the observer samples the returning destructor.
        { let _unused = callback; }
        actor.observe_discard(Ghost(key),protected);
        self.stage = Ghost(if self.stage@ is Pending {
            State::CallbackDroppedOnError(key)
        } else { State::Discarded(key) });
        self.current = Some(actor);
    }
}

impl<K:CallbackEffects<C>,C:Invoke> Completion<C> for Native<K,C> {
    #[verifier::prophetic]
    open spec fn callable(callback:C) -> bool { callback.callable() }

    fn complete(&mut self,callback:C) -> (reply:Result<(),Error>) {
        proof { use_type_invariant(&*self); }
        let ghost key = callback;
        let mut actor = self.current.take().unwrap();
        let reply = callback.invoke();
        actor.observe_return(Ghost(key),&reply);
        self.stage = Ghost(State::Completed(key,reply));
        self.current = Some(actor);
        reply
    }
}

pub(crate) struct ResourceCut<K,C> {
    pub(crate) command_retired:K,
    pub(crate) state:State<C,Error>,
    pub(crate) scratch:ReleaseCut<K>,
}

impl<K:CallbackEffects<C>,C:Invoke> Native<K,C> {
    pub(crate) fn from_retired(actor:K,target:Target,scratch:ProducerScratch) -> (r:Self)
        requires release_ready(&actor,scratch),
        ensures r.origin() == (actor,scratch), r.state() is Pending,
    {
        let entry = Ghost((actor,scratch));
        Native { current:Some(actor), scratch, entry, stage:Ghost(State::Pending),
            cut:Ghost(None), target }
    }

    pub(crate) fn finish(self) -> (r:(K,Ghost<ResourceCut<K,C>>))
        requires self.state() is Discarded || self.state() is Completed || self.state() is ReleasedOnError,
        ensures r.1@.command_retired == self.origin().0, r.1@.state == self.state(),
            ordered(self.origin().0,self.origin().1,r.0,r.1@.state,Some(r.1@.scratch)),
            native_commit::retains(&self.origin().0,&r.0),
    {
        proof { use_type_invariant(&self); }
        let Native {current,stage,cut,entry,..} = self;
        let actor = current.unwrap();
        let ghost release = cut@.unwrap();
        proof {
            assert(ordered(entry@.0,entry@.1,actor,stage@,cut@));
            crate::scratch_lease::public::owner_history(entry@.1,release);
            match stage@ {
                State::Discarded(_) | State::Completed(_,_) => {
                    assert(native_commit::retains(&release.after,&actor));
                    native_commit::retain(&entry@.0,&release.after,&actor);
                },
                State::ReleasedOnError(_) => native_commit::retain(&entry@.0,&release.before,&actor),
                _ => assert(false),
            }
        }
        (actor,Ghost(ResourceCut {command_retired:entry@.0,state:stage@,scratch:release}))
    }
}

}
