//! The returning completion protocol on the parent actor after command retirement.

use crate::completion::{self, Completion, CompletionState as State, Resources};
use crate::native_fcntl::Target;
use crate::native_wait::Error;
use crate::producer::{self, RunResult};
use crate::scratch_lease::{
    ReleaseKernel,
    public::{ProducerScratch, ReleaseCut, Sink, drop_owner, release_ready, used_owner},
};
use vstd::prelude::*;

verus! {

pub(crate) trait CallbackEffects<C>: ReleaseKernel {
    spec fn discarded(&self,before:&Self,callback:C) -> bool;
    spec fn completed(&self,before:&Self,callback:C,result:Result<(),Error>) -> bool;

    // The callback's destructor can change the namespace before release.
    // Rust ownership keeps the original live file and the caller provides
    // stable bindings during the cleanup that follows the returning cut.
    fn discard_callback(&mut self,callback:C,protected:Ghost<ProducerScratch>)
        ensures final(self).discarded(old(self),callback),
            release_ready(old(self),protected@) ==> release_ready(final(self),protected@);

    fn complete_callback(&mut self,callback:C) -> (reply:Result<(),Error>)
        ensures final(self).completed(old(self),callback,reply);
}

pub(crate) open spec fn ordered<K:CallbackEffects<C>,C>(before:K,scratch:ProducerScratch,
    after:K,state:State<C,Error>,cut:Option<ReleaseCut<K>>) -> bool {
    match state {
        State::Unavailable => false,
        State::Pending => after == before && cut is None && release_ready(&after,scratch),
        State::CallbackDroppedOnError(callback) => cut is None && after.discarded(&before,callback)
            && release_ready(&after,scratch),
        _ => cut matches Some(release) && used_owner(scratch,release) && match state {
            State::ScratchReleased => release.before == before && after == release.after,
            State::Discarded(callback) => release.before == before && after.discarded(&release.after,callback),
            State::Completed(callback,reply) => release.before == before && after.completed(&release.after,callback,reply),
            State::ReleasedOnError(callback) => release.before.discarded(&before,callback) && after == release.after,
            _ => false,
        },
    }
}

#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(W)]
struct Native<K:CallbackEffects<C>,C,W> {
    // The modeled native scratch owner moves with its actor into the
    // completion scope. The shared gate transfers that owner exactly once.
    current: Option<K>,
    scratch: ProducerScratch,
    entry: Ghost<(K,ProducerScratch)>,
    stage: Ghost<State<C,Error>>,
    cut: Ghost<Option<ReleaseCut<K>>>,
    sink: W,
    target: Target,
}

impl<K:CallbackEffects<C>,C,W> Native<K,C,W> {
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

impl<K:CallbackEffects<C>,C,W:Sink> Resources<C> for Native<K,C,W> {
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
        let (actor,cut) = drop_owner(scratch,actor,self.target,&mut self.sink);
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
        actor.discard_callback(callback,protected);
        self.stage = Ghost(if self.stage@ is Pending {
            State::CallbackDroppedOnError(key)
        } else { State::Discarded(key) });
        self.current = Some(actor);
    }
}

impl<K:CallbackEffects<C>,C,W:Sink> Completion<C> for Native<K,C,W> {
    fn complete(&mut self,callback:C) -> (reply:Result<(),Error>) {
        proof { use_type_invariant(&*self); }
        let ghost key = callback;
        let mut actor = self.current.take().unwrap();
        let reply = actor.complete_callback(callback);
        self.stage = Ghost(State::Completed(key,reply));
        self.current = Some(actor);
        reply
    }
}

pub(crate) fn finish<K:CallbackEffects<C>,W:Sink,X:completion::ExitIo,C>(actor:K,
    target:Target,scratch:ProducerScratch,sink:W,exit:&mut X,report:RunResult<Error>,callback:C,
) -> (r:(Result<i32,Error>,K,W,Ghost<(State<C,Error>,Option<ReleaseCut<K>>)>))
    requires release_ready(&actor,scratch), old(exit).phase() is Ready,
    ensures completion::completed(report.result(),r.3@.0,callback,final(exit).phase(),r.0),
        completion::completed_exit(report.result(),old(exit),final(exit)),
        ordered(actor,scratch,r.1,r.3@.0,r.3@.1),
        r.3@.1 is Some,
{
    let entry = Ghost((actor,scratch));
    let mut effects = Native { current:Some(actor), scratch, entry, stage:Ghost(State::Pending),
        cut:Ghost(None), sink, target };
    let result = producer::finish(&mut effects,exit,report,(),callback);
    proof { use_type_invariant(&effects); }
    let Native {current,stage,cut,sink,..} = effects;
    (result,current.unwrap(),sink,Ghost((stage@,cut@)))
}

}
