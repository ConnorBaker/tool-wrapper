//! Compose the shared response drivers with the Unix adapter contracts.

use crate::artifact_exact_write::pwrite::Scoped;
use crate::bounds;
use crate::bounds::IncludeField;
use crate::chronology as order;
use crate::command_drop::{self, ArcDrop, release_arcs};
use crate::file_identity::FileIdentity;
use crate::inheritance::{self, HookTarget, Table};
use crate::issue::{Contextual, GrammarError, contextual};
use crate::launch_channel::{self, ForkOrigin};
use crate::load::{self, FileError, Grammar, Loaded};
use crate::model::gnu_expansion::{
    ChildReads, Files, child_bytes, child_expands, comparable, installed_rewrite, native_rewrite,
    native_visits, rewritten_agrees, same_contents, staged_reopens, uses_original, visited,
    witness,
};
use crate::model::{self, Address, Registration, Words};
use crate::native_commit::{self, Call, Observations};
use crate::native_pipes::{
    Command, Lease,
    native_parent::{self, CallerHooks},
};
use crate::observations::{self, History, Reply};
use crate::option::{Group, Kind};
use crate::path_coordinates::{self, ResolveError, WorkingDirectory};
use crate::public_exec::Tool;
use crate::public_files::{Cwd, CwdKernel, stage};
use crate::public_producer::submitted;
use crate::quoting::{
    double_quoted_lines, encoded_lines, gnu_represents, split_gnu, tujob_gnu as lexer, word_bytes,
};
use crate::read_budget::{self, FileEvent, ReadState, RegularFiles};
use crate::replay::{self, Session, Traversal};
use crate::response_diagnostic::{Category, Diagnostic, IoDiagnostic, Literal, literal};
use crate::response_input::response_open::{Namespace, Os, RegularInput};
use crate::response_stage::{Kernel, LinuxDescriptors, descriptor_table};
use crate::staged::StageError;
use crate::staged::{self, Duplicate, OpenFile, Owners};
use crate::supervised_command::{self as child_exec, Child};
use crate::supervision::Admission;
use crate::trace::{event, start};
use core::ops::ControlFlow;
use std::sync::Arc;
use vstd::prelude::*;
use vstd::string::StringSliceAdditionalSpecFns;

verus! {

// The Unix path construction retains the bytes returned by the loader.
fn load<N:Namespace,G:Grammar<Error=Os<N>>>(
    files:&mut RegularInput<N>, grammar:&mut G, spelling:&[u8], relative:bool, remaining:&mut usize,
) -> (r:Loaded<Os<N>>)
    requires old(files).events().len() == 0, old(grammar).events().len() == 0, old(grammar).linked(),
    ensures final(files).origin()==old(files).origin(), final(grammar).origin()==old(grammar).origin(), final(grammar).linked(),
        if relative && final(files).events().len()==0 { *final(files)==*old(files) } else { final(files).recorded() },
        *final(remaining) <= *old(remaining),
        load::loaded::<RegularInput<N>>(relative,spelling@,final(files).events(),final(grammar).events(),
            *old(remaining),*final(remaining),load::projected(r)),
        r matches Ok((path,words)) ==> load::child_input(load::input(final(files).events(),final(grammar).events()),
            relative,spelling@,path@,word_bytes(words@),*old(remaining),*final(remaining)),
{
    load::run(files,grammar,spelling,relative,remaining)
}

// The grammar interval ends before either a refusal or the first storage
// operation. Only the latter uses the public stage operation.
fn stage_encoded<K:Environment+Kernel,D:Inputs<K>,S:Codec>(
    storage:&mut LinuxDescriptors<K>,files:&mut Owners<Arc<StageFile<K>>>,
    inputs:&mut D, syntax:&S, prior:Ghost<History>, ready:&mut Ghost<K>,
    name:&[u8], words:&[Vec<u8>], accepts:impl Fn(&Vec<u8>)->bool,
    encode:impl FnOnce(&[Vec<u8>])->Vec<u8>,
) -> (r:Result<Vec<u8>,StageError<Os<K>>>)
    requires staged::can_stage(words,accepts,encode),
    ensures {
        let reported = |n,image| image_returned(&old(storage).0,&final(ready)@,old(files).0@,prior@,S::gnu(),n,image);
        match r {
            Err(StageError::Word(i)) => final(files).0@ == old(files).0@ && final(storage).0 == final(ready)@ &&
                i < words.len() && staged::accepted_prefix(words,accepts,i as int)
                    && accepts.ensures((&words@[i as int],), false) && reported(i as nat+1,None),
            Err(StageError::Store(e)) => final(files).0@ == old(files).0@ && staged::accepted_prefix(words,accepts,words.len() as int)
                && exists|bytes:Vec<u8>| #[trigger] encode.ensures((words,),bytes) && reported(words@.len(),Some(bytes@))
                    && staged::store_error(&LinuxDescriptors(final(ready)@),final(storage),name,Some(bytes@),e),
            Ok(path) => staged::accepted_prefix(words,accepts,words.len() as int)
                && exists|bytes:Vec<u8>| #[trigger] encode.ensures((words,),bytes) && reported(words@.len(),Some(bytes@))
                    && staged::stored(old(files).0@,final(files).0@,bytes@,Result::<_,staged::StoreError<Os<K>>>::Ok(path))
                    && staged::store_success(&LinuxDescriptors(final(ready)@),final(storage),name,bytes@,*final(files).0@.last()),
        }
    },
{
    let mut calls = Ghost(Seq::empty());
    let image = staged::accepted_image(words,accepts,encode,&mut calls);
    inputs.after_image(storage,syntax,files,prior,Ghost(calls@.len()),&image);
    *ready = Ghost(storage.0);
    match image {
        Ok(bytes) => match stage(files,storage,name,&bytes) {
            Ok(path) => Ok(path),
            Err(error) => Err(StageError::Store(error)),
        },
        Err(i) => Err(StageError::Word(i)),
    }
}

// A decode or preparation failure can follow a successful, charged read.
spec fn parser_input<N:Namespace>(files:RegularInput<N>,log:Seq<load::Event<Os<N>>>,before:usize,after:usize) -> bool {
    let i:int=if log.len()>0 && log.first() is Absolute {1} else {0};
    &&& files.events().len()>0 && !files.events()[0]->Path_0.contains(0u8) ==>
        forall|image:Seq<u8>| #[trigger] files.available(image) ==> (i<log.len() <==> image.len()<=before)
    &&& i<log.len() ==> (log[i] matches load::Event::Decode(bytes,_) &&
        bytes==files.events()[3]->Closed_1->Observed_1 && before==after+bytes.len() &&
        forall|image:Seq<u8>| #[trigger] files.stable(image) ==> bytes==image)
}

// Only failed resolution can stop a load before it attempts a read.
// A later decode or preparation error still releases the opened file.
proof fn finish_read<N:Namespace>(files:RegularInput<N>,path:Seq<u8>,
    t:load::LoadTrace<Os<N>>,before:usize,after:usize,
)
    requires load::parsed::<RegularInput<N>>(path,files.events(),t,before,after),
        files.events().len()>0 ==> files.recorded(),
    ensures files.restored(), files.stream_bound(), files.events().len()>0,
        parser_input(files,t.events,before,after),
{
    if t.events.len()==0 {
        if let Err((_,load::LoadError::Read(e))) = t.result { files.finish(path,before,after,Err(e)); }
    } else {
        let bytes=event(t)->Decode_0;
        files.finish(path,before,after,Ok(bytes));
        assert forall|image:Seq<u8>| #[trigger] files.stable(image) implies bytes==image by {
            files.stable_result(path,before,after,Ok(bytes),image);
        }
    }
}

fn observe_load<N:Namespace,G:Grammar<Error=Os<N>>>(
    files:&mut RegularInput<N>, grammar:&mut G, spelling:&[u8], relative:bool, remaining:&mut usize,
    Ghost(at):Ghost<Address>, history:&mut Ghost<History>,
) -> (r:Loaded<Os<N>>)
    requires old(files).events().len() == 0, old(grammar).events().len() == 0, old(grammar).linked(),
    ensures final(files).origin()==old(files).origin(), final(grammar).origin()==old(grammar).origin(), final(grammar).linked(),
        if relative && final(files).events().len()==0 { *final(files)==*old(files) } else { final(files).recorded() },
        final(files).restored(),
        relative && final(files).events().len()==0 || final(files).stream_bound(),
        parser_input(*final(files),final(grammar).events(),*old(remaining),*final(remaining)),
        load::loaded::<RegularInput<N>>(relative,spelling@,final(files).events(),final(grammar).events(),
            *old(remaining),*final(remaining),load::projected(r)),
        *final(remaining) <= *old(remaining),
        final(history)@ == old(history)@.push(Reply::Read(at,spelling@, if r is Ok {
            Some(load::input(final(files).events(),final(grammar).events()))
        } else { None })),
        r matches Ok((path,words)) ==> load::child_input(load::input(final(files).events(),final(grammar).events()),
            relative,spelling@,path@,word_bytes(words@),*old(remaining),*final(remaining)),
{
    let r = load(files,grammar,spelling,relative,remaining);
    proof {
        let t = start(grammar.events(),load::projected(r));
        if relative && !load::absolute_path(spelling@) {
            if let load::Event::Absolute(_,Ok(path),_) = event(t) {
                finish_read(*files,path,crate::trace::tail(t),*old(remaining),*remaining);
            } else {
                assert(*files==*old(files));
                files.no_read();
            }
        } else {
            finish_read(*files,spelling@,t,*old(remaining),*remaining);
        }
    }
    let ghost reply = Reply::Read(at,spelling@,if r is Ok { Some(load::input(files.events(),grammar.events())) } else { None });
    *history = Ghost(history@.push(reply));
    r
}

spec fn spelling(source:Option<&[u8]>) -> Option<Seq<u8>> {
    match source { Some(path) => Some(path@), None => None }
}

spec fn location(source:Option<Vec<u8>>) -> Option<Seq<u8>> {
    match source { Some(path) => Some(path@), None => None }
}

type Answer<'a,W,E> = Result<Group<'a,W>,E>;
type Query<'a,W,E> = (&'a [Vec<u8>],Option<&'a [u8]>,Answer<'a,W,E>);
type Classified<'a,W,E> = Result<(usize,Group<'a,W>),Contextual<E>>;

spec fn admitted<'w,W,E>(index:int,len:nat,source:Option<Seq<u8>>,answer:Answer<'w,W,E>,r:Classified<'w,W,E>) -> bool {
    match answer {
        Err(e) => r matches Err((p,GrammarError::Group(cause))) && location(p) == source && cause == e,
        Ok(group) if 0 < group.words && index + group.words <= len =>
            r matches Ok((next,actual)) && actual == group && next == index + group.words,
        Ok(_) => r matches Err((p,GrammarError::InvalidGroup)) && location(p) == source,
    }
}

// One invocation of Syntax::next_in with this borrow of the grammar.
// Its result may itself borrow the frame, so keep the typed call here
// and project only the admitted group into the longer-lived history.
struct Classifier<'s,'a,S,W,E,C> {
    syntax:&'s S,
    next_in: Option<C>,
    call: Ghost<Option<Query<'a,W,E>>>,
}

impl<'s,'a,S,W,E,C:FnOnce(&'s S,&'a [Vec<u8>],Option<&'a [u8]>)->Answer<'a,W,E>> Classifier<'s,'a,S,W,E,C> {
    fn next(&mut self,words:&'a [Vec<u8>],source:Option<&'a [u8]>) -> (r:Answer<'a,W,E>)
        requires old(self).next_in is Some, words.len()>0, old(self).next_in->Some_0.requires((old(self).syntax,words,source)),
        ensures final(self).call@ == Some((words,source,r)), final(self).next_in is None,
            final(self).syntax == old(self).syntax, old(self).next_in->Some_0.ensures((old(self).syntax,words,source),r),
    {
        let next_in = self.next_in.take().unwrap();
        let r = next_in(self.syntax,words,source);
        self.call = Ghost(Some((words,source,r)));
        r
    }

    #[verifier::prophetic]
    spec fn ready(&self,words:Seq<Vec<u8>>,source:Option<Seq<u8>>,index:int) -> bool {
        &&& self.next_in is Some
        &&& 0 <= index < words.len()
        &&& forall|tail:&'a [Vec<u8>],path:Option<&'a [u8]>|
            tail@ == words.skip(index) && spelling(path)==source ==> #[trigger] self.next_in->Some_0.requires((self.syntax,tail,path))
    }

    #[verifier::prophetic]
    spec fn classified(&self,after:&Self,words:Seq<Vec<u8>>,source:Option<Seq<u8>>,index:int,r:Classified<'a,W,E>) -> bool {
        let (tail,path,answer) = after.call@->Some_0;
        &&& after.call@ is Some && after.next_in is None
        &&& tail@ == words.skip(index) && spelling(path)==source && self.next_in->Some_0.ensures((self.syntax,tail,path),answer)
        &&& admitted(index,words.len(),source,answer,r)
    }
}

fn group<'s,'a,S,W,E,C:FnOnce(&'s S,&'a [Vec<u8>],Option<&'a [u8]>)->Answer<'a,W,E>>(scanner:&mut Classifier<'s,'a,S,W,E,C>,
    words:&'a[Vec<u8>],source:Option<&'a[u8]>,index:usize) -> (r:Classified<'a,W,E>)
    requires old(scanner).ready(words@,spelling(source),index as int),
    ensures old(scanner).classified(final(scanner),words@,spelling(source),index as int,r),
{
    let with_context = |e:E| -> (r:Contextual<E>) ensures location(r.0) == spelling(source), r.1 == GrammarError::Group(e),
    { contextual(source,GrammarError::Group(e)) };
    let invalid_group = || -> (r:Contextual<E>) ensures location(r.0)==spelling(source), r.1==GrammarError::InvalidGroup, {
        contextual(source,GrammarError::InvalidGroup)
    };
    let tail = &words[index..];
    proof { assert(tail@ =~= words@.skip(index as int)); }
    let group = scanner.next(tail,source).map_err(with_context)?;
    replay::group_step(index,words.len(),group).ok_or_else(invalid_group)
}

fn observe_group<'s,'a,S,W,E,C:FnOnce(&'s S,&'a [Vec<u8>],Option<&'a [u8]>)->Answer<'a,W,E>>(scanner:&mut Classifier<'s,'a,S,W,E,C>,
    frame:&'a Frame<'_>,index:usize,Ghost(root):Ghost<Words>,history:&mut Ghost<History>) -> (r:Classified<'a,W,E>)
    requires old(scanner).ready(frame.args.words(),spelling_vec(frame.source),index as int),
        replay::group_input(old(history)@,root,frame.at@,index as int,
            word_bytes(frame.args.words()).skip(index as int),spelling_vec(frame.source)),
    ensures final(history)@ == old(history)@.push(replay::group_reply(frame.at@,index as int,r)),
        old(scanner).classified(final(scanner),frame.args.words(),spelling_vec(frame.source),index as int,r),
        final(scanner).call@ matches Some((tail,path,_)) &&
            replay::group_input(old(history)@,root,frame.at@,index as int,word_bytes(tail@),spelling(path)),
{
    let r = group(scanner,frame.args.as_slice(),source_bytes(&frame.source),index);
    assert(word_bytes(scanner.call@->Some_0.0@) =~= word_bytes(frame.args.words()).skip(index as int));
    *history = Ghost(history@.push(replay::group_reply(frame.at@,index as int,r)));
    r
}

}

verus! {
// A syntax chooses the value borrowed by a callback. Its projection
// into a trace is separate from the actual value passed to the editor.
pub(super) trait Vocabulary {
    type Word<'a>;
    type Issue;
    spec fn relative() -> bool;
    fn file_relative() -> (r:bool)
        ensures r==Self::relative(), Self::gnu() ==> !r;
    spec fn gnu() -> bool;
    spec fn observed(word:&Self::Word<'_>) -> Words;
}

enum Rejection { Quoting, Replacement }
spec fn invalid<E:IoDiagnostic>(e:E,reason:Rejection) -> bool {
    literal(e,Category::InvalidData,true,match reason {
        Rejection::Quoting => bounds::GNU_QUOTING_ERROR.spec_bytes(),
        Rejection::Replacement => bounds::GNU_REPLACEMENT_ERROR.spec_bytes(),
    })
}

struct Gnu<P:Environment>(core::marker::PhantomData<P>);
impl<P:Environment> Vocabulary for Gnu<P> {
    type Word<'a> = &'a [u8];
    type Issue = Os<P>;
    open spec fn relative() -> bool { false }
    fn file_relative() -> bool { bounds::gnu_file_relative() }
    open spec fn gnu() -> bool { true }
    open spec fn observed(word:&&[u8]) -> Words { seq![(*word)@] }
}
}

// The editor and the existing occurrence history stay together. The
// source-bound word call is the only way to borrow the callback or add
// a Word. Discarding a returned decision cannot erase the invocation.
mod callback {
    use super::*;
    verus! {
    pub(super) enum Route { Visit, VisitUntil, Rewrite, RewriteUntil }

    impl Route {
        pub(super) open spec fn rewrites(self) -> bool { self is Rewrite || self is RewriteUntil }
        pub(super) open spec fn stops(self) -> bool { self is VisitUntil || self is RewriteUntil }
    }

    // Each public callback owns its captured state. Only the method of
    // calling it differs between the public routes.
    pub(super) trait Editor<T,E,S:Vocabulary>: Sized {
        spec fn route() -> Route;
        #[verifier::prophetic]
        spec fn ready(&self,word:S::Word<'_>) -> bool;
        #[verifier::prophetic]
        spec fn called(&self,next:&Self,word:S::Word<'_>,offered:Seq<T>,r:EditResult<E>) -> bool;
        fn invoke(&mut self,word:S::Word<'_>,files:&mut Owners<T>) -> (r:EditResult<E>)
            requires old(self).ready(word), old(files).0@.len()==0,
            ensures old(self).called(final(self),word,final(files).0@,r),
                !Self::route().rewrites() ==> final(files).0@.len()==0 && (r == Ok(ControlFlow::Continue(None)) || r == Ok(ControlFlow::Break(()))),
                !Self::route().stops() ==> !(r matches Ok(ControlFlow::Break(_)));
    }

    pub(super) struct Until<F>(pub(super) F);

    impl<T,E,S:Vocabulary,F:FnMut(S::Word<'_>,&mut Owners<T>)->EditResult<E>> Editor<T,E,S> for Until<F> {
        open spec fn route() -> Route { Route::RewriteUntil }
        #[verifier::prophetic]
        open spec fn ready(&self,word:S::Word<'_>) -> bool {
            forall|call:&mut F,scope:&mut Owners<T>|
                *call == self.0 && scope.0@.len()==0 ==> #[trigger] call.requires((word,scope))
        }

        #[verifier::prophetic]
        open spec fn called(&self,next:&Self,word:S::Word<'_>,offered:Seq<T>,r:EditResult<E>) -> bool {
            exists|call:&mut F, scope:&mut Owners<T>|
                *call == self.0 && *final(call) == next.0 && scope.0@.len()==0 && final(scope).0@ == offered &&
                #[trigger] call.ensures((word,scope),r)
        }

        fn invoke(&mut self,word:S::Word<'_>,files:&mut Owners<T>) -> EditResult<E> {
            crate::invoke::two(&mut self.0,word,files)
        }
    }

    pub(super) struct Rewrite<F>(pub(super) F);
    pub(super) struct Visit<V>(pub(super) V);
    pub(super) struct VisitUntil<V>(pub(super) V);

    impl<T,E,S:Vocabulary,F:FnMut(S::Word<'_>,&mut Owners<T>)->Result<Option<Vec<u8>>,E>> Editor<T,E,S> for Rewrite<F> {
        open spec fn route() -> Route { Route::Rewrite }

        #[verifier::prophetic]
        open spec fn ready(&self,word:S::Word<'_>) -> bool {
            forall|call:&mut F,scope:&mut Owners<T>|
                *call == self.0 && scope.0@.len()==0 ==> #[trigger] call.requires((word,scope))
        }

        #[verifier::prophetic]
        open spec fn called(&self,next:&Self,word:S::Word<'_>,offered:Seq<T>,r:EditResult<E>) -> bool {
            exists|call:&mut F, scope:&mut Owners<T>, d:Result<Option<Vec<u8>>,E>|
                *call == self.0 && *final(call) == next.0 && scope.0@.len()==0 && final(scope).0@ == offered &&
                #[trigger] call.ensures((word,scope),d) &&
                r == match d { Ok(replacement) => Ok(ControlFlow::Continue(replacement)), Err(e) => Err(e) }
        }

        fn invoke(&mut self,word:S::Word<'_>,files:&mut Owners<T>) -> EditResult<E> {
            replay::proposed(crate::invoke::two(&mut self.0,word,files))
        }
    }

    impl<T,E,S:Vocabulary,V:FnMut(S::Word<'_>)->ControlFlow<()>> Editor<T,E,S> for VisitUntil<V> {
        open spec fn route() -> Route { Route::VisitUntil }
        #[verifier::prophetic]
        open spec fn ready(&self,word:S::Word<'_>) -> bool {
            forall|call:&mut V| *call == self.0 ==> #[trigger] call.requires((word,))
        }
        #[verifier::prophetic]
        open spec fn called(&self,next:&Self,word:S::Word<'_>,offered:Seq<T>,r:EditResult<E>) -> bool {
            offered.len()==0 && exists|call:&mut V, d:ControlFlow<()>|
                *call == self.0 && *final(call) == next.0 && #[trigger] call.ensures((word,),d) &&
                r == match d {
                    ControlFlow::Break(()) => Ok(ControlFlow::Break(())),
                    ControlFlow::Continue(()) => Ok(ControlFlow::Continue(None)),
                }
        }
        fn invoke(&mut self,word:S::Word<'_>,files:&mut Owners<T>) -> EditResult<E> {
            replay::observe_word(crate::invoke::one(&mut self.0,word))
        }
    }

    impl<T,E,S:Vocabulary,V:FnMut(S::Word<'_>)> Editor<T,E,S> for Visit<V> {
        open spec fn route() -> Route { Route::Visit }
        #[verifier::prophetic]
        open spec fn ready(&self,word:S::Word<'_>) -> bool {
            forall|call:&mut V| *call == self.0 ==> #[trigger] call.requires((word,))
        }
        #[verifier::prophetic]
        open spec fn called(&self,next:&Self,word:S::Word<'_>,offered:Seq<T>,r:EditResult<E>) -> bool {
            offered.len()==0 && r == Ok(ControlFlow::Continue(None)) &&
                exists|call:&mut V| *call==self.0 && *final(call)==next.0 && #[trigger] call.ensures((word,),())
        }
        fn invoke(&mut self,word:S::Word<'_>,files:&mut Owners<T>) -> EditResult<E> {
            crate::invoke::one(&mut self.0,word);
            replay::observe_word(ControlFlow::Continue(()))
        }
    }

    #[verifier::prophetic]
    pub(super) open spec fn committed<T,E,O,I,S:Vocabulary,F:Editor<T,E,S>>(
        before:F,after:F,word:S::Word<'_>,prior:Seq<T>,kept:Seq<T>,unused:Seq<T>,
        r:Result<Option<Vec<u8>>,replay::Failure<Cause<E,O,I>>>,
    ) -> bool {
        &&& !F::route().rewrites() ==> kept==prior && unused.len()==0 && (r==Ok(None) || r==Err(replay::Failure::Stopped))
        &&& !F::route().stops() ==> r!=Err(replay::Failure::Stopped)
        &&& exists|offered:Seq<T>,decision:EditResult<E>|
            #[trigger] before.called(&after,word,offered,decision) &&
            replay::commit(prior,offered,kept,unused,decision,r)
    }

    // The actual editor stays callable on ordinary typed inputs. Only a
    // Continue requires another callable state. Error and break end the walk.
    pub(super) open spec fn ordinary<S:Vocabulary>(word:S::Word<'_>) -> bool {
        let shown = S::observed(&word);
        S::gnu() ==> shown.len()==1 && !observations::gnu_include(shown[0])
    }

    #[verifier::prophetic]
    pub(super) open spec fn stable<T,E,S:Vocabulary,F:Editor<T,E,S>>(p:spec_fn(F)->bool) -> bool {
        &&& forall|state:F,word:S::Word<'_>| p(state) && ordinary::<S>(word) ==> #[trigger] state.ready(word)
        &&& forall|state:F,next:F,word:S::Word<'_>,offered:Seq<T>,r:EditResult<E>|
            p(state) && ordinary::<S>(word) && #[trigger] state.called(&next,word,offered,r)
                && (r matches Ok(ControlFlow::Continue(_))) ==> p(next)
    }

    #[verifier::prophetic]
    pub(super) open spec fn admitted<T,E,S:Vocabulary,F:Editor<T,E,S>>(edit:F) -> bool {
        exists|p:spec_fn(F)->bool| #[trigger] stable::<T,E,S,F>(p) && p(edit)
    }

    #[verifier::reject_recursive_types(E)]
    pub(super) struct Calls<T,E,F:Editor<T,E,S>,S:Vocabulary> {
        edit:F, log:Ghost<History>, root:Ghost<Words>, types:core::marker::PhantomData<(T,E,S)>,
    }

    impl<T,E,F:Editor<T,E,S>,S:Vocabulary> View for Calls<T,E,F,S> {
        type V = History;
        closed spec fn view(&self) -> History { self.log@ }
    }
    impl<T,E,F:Editor<T,E,S>,S:Vocabulary> Calls<T,E,F,S> {
        pub(super) closed spec fn editor(&self) -> F { self.edit }
        pub(super) closed spec fn root(&self) -> Words { self.root@ }
        #[verifier::type_invariant]
        #[verifier::prophetic]
        spec fn valid(&self) -> bool {
            S::gnu() ==> observations::gnu_profile(self.log@,self.root@)
        }
        pub(super) fn certify(&self)
            ensures S::gnu() ==> observations::gnu_profile(self@,self.root()),
        { proof { use_type_invariant(self); } }

        pub(super) fn new(edit:F,root:Ghost<Words>) -> (r:Self)
            ensures r.editor() == edit, r@ == History::empty(), r.root() == root@,
        { Self { edit, log:Ghost(Seq::empty()), root, types:core::marker::PhantomData } }

        pub(super) fn record(&mut self,Ghost(reply):Ghost<Reply>)
            requires !(reply is Word), S::gnu() ==> observations::gnu_reply(old(self)@.push(reply),old(self).root(),reply),
            ensures final(self)@ == old(self)@.push(reply), final(self).root() == old(self).root(),
                final(self).editor() == old(self).editor(),
        {
            proof { use_type_invariant(&*self); if S::gnu() { observations::checked_append(self.log@,self.root(),reply); } }
            self.log = Ghost(self.log@.push(reply));
        }
    }

    pub(super) fn apply<T,E,O,I,S:Vocabulary,F:Editor<T,E,S>>(
        files:&mut Owners<T>, word:S::Word<'_>, calls:&mut Calls<T,E,F,S>, Ghost(at):Ghost<Address>, index:usize,
    ) -> (r:(Result<Option<Vec<u8>>,replay::Failure<Cause<E,O,I>>>,Owners<T>))
        requires admitted::<T,E,S,F>(old(calls).editor()),
            S::gnu() ==> (observations::original(old(calls)@,old(calls).root(),at,index as int)
            matches Some(raw) && !observations::gnu_include(raw) && S::observed(&word) == seq![raw]),
        ensures r.0 is Ok ==> admitted::<T,E,S,F>(final(calls).editor()),
            final(calls)@ == old(calls)@.push(replay::word_reply(at,index as int,S::observed(&word),r.0)),
            final(calls).root() == old(calls).root(),
            callback::committed(old(calls).editor(),final(calls).editor(),word,old(files).0@,final(files).0@,r.1.0@,r.0),
    {
        proof {
            use_type_invariant(&*calls);
            assert(ordinary::<S>(word));
            assert(calls.edit.ready(word));
        }
        let r = {
            let mut staged = Owners(Vec::new());
            let decision = calls.edit.invoke(word,&mut staged);
            (replay::apply(files,&mut staged,decision),staged)
        };
        proof {
            assert(!F::route().rewrites() ==> r.1.0@.len()==0 && files.0@ == old(files).0@);
            assert(!F::route().rewrites() ==> (r.0==Ok(None) || r.0==Err(replay::Failure::Stopped)));
            assert(!F::route().stops() ==> r.0!=Err(replay::Failure::Stopped));
            assert(callback::committed(old(calls).editor(),calls.editor(),word,old(files).0@,files.0@,r.1.0@,r.0));
        }
        let ghost reply = replay::word_reply(at,index as int,S::observed(&word),r.0);
        proof {
            use_type_invariant(&*calls);
            if S::gnu() {
                let root = calls.root();
                observations::preserve_source(calls.log@,calls.log@.push(reply),root,at);
                observations::checked_append(calls.log@,root,reply);
            }
        }
        calls.log = Ghost(calls.log@.push(reply));
        r
    }
    }
}
verus! {

// These calls take the grammar by reference. Their typed receipts are
// needed only until the caller has formed the corresponding observation.
enum FieldCall<E> {
    Check(Seq<u8>,Result<(),E>),
    Scan(Seq<u8>,Option<u8>,usize,Result<Option<IncludeField>,E>),
    Spell(Seq<u8>,Option<u8>,Option<Seq<u8>>),
}

trait Fields: Vocabulary {
    spec fn permits(&self,call:FieldCall<Self::Issue>) -> bool;
    spec fn ordinary(word:Seq<u8>) -> bool;
    fn validate_replacement(&self,word:&[u8]) -> (r:Result<(),Self::Issue>)
        ensures self.permits(FieldCall::Check(word@,r)), r is Ok ==> Self::ordinary(word@),
            Self::gnu() ==> (r is Ok) == !observations::gnu_include(word@);
    fn next_file(&self,input:&[u8],separator:Option<u8>,cursor:usize) -> (r:Result<Option<IncludeField>,Self::Issue>)
        ensures self.permits(FieldCall::Scan(input@,separator,cursor,r)),
            Self::gnu() ==> plain_field(input@,separator,cursor,r);
    fn encode_file(&self,path:Vec<u8>,separator:Option<u8>) -> (r:Option<Vec<u8>>)
        ensures self.permits(FieldCall::Spell(path@,separator,spelling_vec(r))),
            Self::gnu() && separator is None && path.len()>0 ==> r == Some(path);
}

spec fn plain_field<E>(input:Seq<u8>,sep:Option<u8>,cursor:usize,r:Result<Option<IncludeField>,E>) -> bool {
    &&& r is Ok
    &&& r matches Ok(Some(f)) ==> f.valid(cursor as int,input.len()) && f.decoded is None
        && f.next == f.span.end && bounds::field_range(input,sep,cursor as int,f.span.start as int,f.span.end as int)
    &&& r == Ok(None) ==> forall|i:int| cursor <= i < input.len() ==> Some(#[trigger] input[i]) == sep
    &&& sep is None && cursor < input.len() ==> (r matches Ok(Some(f)) && f.span.start == cursor && f.next == input.len())
}

impl<P:Environment> Fields for Gnu<P> {
    closed spec fn ordinary(word:Seq<u8>) -> bool { !observations::gnu_include(word) }
    closed spec fn permits(&self,call:FieldCall<Self::Issue>) -> bool {
        match call {
            FieldCall::Check(word,r) => match r {
                Ok(()) => Self::ordinary(word),
                Err(e) => !Self::ordinary(word) && invalid(e,Rejection::Replacement),
            },
            FieldCall::Scan(input,sep,cursor,r) => plain_field(input,sep,cursor,r),
            FieldCall::Spell(path,sep,r) => r == if path.len()==0 || (sep matches Some(b) && path.contains(b)) { None } else { Some(path) },
        }
    }
    fn validate_replacement(&self,word:&[u8]) -> Result<(),Self::Issue> {
        match bounds::gnu_include(word) {
            Some(_) => Err(Os::<P>::from_static(Category::InvalidData,bounds::GNU_REPLACEMENT_ERROR.as_bytes())),
            None => Ok(()),
        }
    }
    fn next_file(&self,input:&[u8],separator:Option<u8>,cursor:usize) -> Result<Option<IncludeField>,Self::Issue> {
        Ok(IncludeField::plain(input,separator,cursor))
    }
    fn encode_file(&self,path:Vec<u8>,separator:Option<u8>) -> Option<Vec<u8>> {
        bounds::encode_plain(path,separator)
    }
}

struct Request<'s,S:Fields> { syntax:&'s S, call:Ghost<Option<FieldCall<S::Issue>>> }

impl<'s,S:Fields> Request<'s,S> {
    fn new(syntax:&'s S) -> (r:Self)
        ensures r.syntax == syntax, r.call@ is None,
    { Self {syntax,call:Ghost(None)} }

    spec fn took(&self,after:&Self,call:FieldCall<S::Issue>) -> bool {
        self.syntax == after.syntax && after.call@ == Some(call) && self.syntax.permits(call)
    }

    fn check(&mut self,word:&[u8]) -> (r:Result<(),S::Issue>)
        requires old(self).call@ is None,
        ensures old(self).took(final(self),FieldCall::Check(word@,r)),
            r is Ok ==> S::ordinary(word@), S::gnu() ==> (r is Ok) == !observations::gnu_include(word@),
    {
        let r = self.syntax.validate_replacement(word);
        self.call = Ghost(Some(FieldCall::Check(word@,r)));
        r
    }

    fn next(&mut self,input:&[u8],separator:Option<u8>,cursor:usize) -> (r:Result<Option<IncludeField>,S::Issue>)
        requires old(self).call@ is None,
        ensures old(self).took(final(self),FieldCall::Scan(input@,separator,cursor,r)),
            S::gnu() ==> plain_field(input@,separator,cursor,r),
    {
        let r = self.syntax.next_file(input,separator,cursor);
        self.call = Ghost(Some(FieldCall::Scan(input@,separator,cursor,r)));
        r
    }

    fn encode(&mut self,path:Vec<u8>,separator:Option<u8>) -> (r:Option<Vec<u8>>)
        requires old(self).call@ is None,
        ensures old(self).took(final(self),FieldCall::Spell(path@,separator,spelling_vec(r))),
            S::gnu() && separator is None && path.len()>0 ==> r == Some(path),
    {
        let ghost raw = path@;
        let r = self.syntax.encode_file(path,separator);
        self.call = Ghost(Some(FieldCall::Spell(raw,separator,spelling_vec(r))));
        r
    }
}

// An unsuccessful check cannot be explained by a deferred path error.
spec fn verdict<S:Fields>(syntax:&S,origin:Option<Seq<u8>>,word:Seq<u8>,checked:Result<(),Contextual<S::Issue>>) -> bool {
    if word.contains(0) {
        checked matches Err((path,GrammarError::Nul)) && location(path)==origin
    } else {
        match checked {
            Ok(()) => S::ordinary(word) && syntax.permits(FieldCall::Check(word,Ok(()))),
            Err((path,GrammarError::Replacement(e))) => location(path)==origin && syntax.permits(FieldCall::Check(word,Err(e))),
            _ => false,
        }
    }
}

fn validate<S:Fields>(validator:&mut Request<S>,source:Option<&[u8]>,word:&[u8]) -> (r:Result<(),Contextual<S::Issue>>)
    requires old(validator).call@ is None,
    ensures verdict(old(validator).syntax,spelling(source),word@,r),
        if word@.contains(0) {
            *final(validator)==*old(validator) && (r matches Err((p,GrammarError::Nul)) && location(p)==spelling(source))
        } else {
            let answer = final(validator).call@->Some_0->Check_1;
            &&& old(validator).took(final(validator),FieldCall::Check(word@,answer))
            &&& S::gnu() ==> (answer is Ok) == !observations::gnu_include(word@)
            &&& match answer {
                Ok(()) => r == Ok(()),
                Err(e) => r matches Err((p,GrammarError::Replacement(error))) && error == e && location(p) == spelling(source),
            }
        },
{
    let with_context = |e:S::Issue| -> (r:Contextual<S::Issue>) ensures location(r.0)==spelling(source), r.1==GrammarError::Replacement(e),
    { contextual(source,GrammarError::Replacement(e)) };
    if !bounds::nul_free(word) {
        return Err(contextual(source,GrammarError::Nul));
    }
    let result = validator.check(word).map_err(with_context);
    proof { if let Some(FieldCall::Check(_,Ok(unit))) = validator.call@ { assert(unit == ()); } }
    result
}

fn next_file<S:Fields>(scanner:&mut Request<S>,source:Option<&[u8]>,input:&[u8],separator:Option<u8>,cursor:usize,
    Ghost(at):Ghost<Address>,group:usize,history:&mut Ghost<History>) -> (r:Result<Option<IncludeField>,Contextual<S::Issue>>)
    requires old(scanner).call@ is None,
    ensures {
        let answer = final(scanner).call@->Some_0->Scan_3;
        &&& old(scanner).took(final(scanner),FieldCall::Scan(input@,separator,cursor,answer))
        &&& S::gnu() ==> plain_field(input@,separator,cursor,answer)
        &&& final(history)@ == old(history)@.push(Reply::Field(at,group as int,cursor as int,
            match answer { Ok(f) => Ok(f), Err(_) => Err(()) }))
        &&& match answer {
            Ok(field) => r == Ok(field),
            Err(e) => r matches Err((path,GrammarError::Field(cause))) && location(path)==spelling(source) && cause==e,
        }
    },
{
    let with_context = |e:S::Issue| -> (r:Contextual<S::Issue>) ensures location(r.0)==spelling(source), r.1==GrammarError::Field(e),
    { contextual(source,GrammarError::Field(e)) };
    let r = scanner.next(input,separator,cursor).map_err(with_context);
    let ghost returned = r;
    let ghost answer = match returned { Ok(field) => Ok(field), Err(_) => Err(()) };
    *history = Ghost(history@.push(Reply::Field(at,group as int,cursor as int,answer)));
    r
}

spec fn spelling_vec(value:Option<Vec<u8>>) -> Option<Seq<u8>> {
    match value { Some(path) => Some(path@), None => None }
}

fn encode_file<S:Fields>(encoder:&mut Request<S>,path:Vec<u8>,separator:Option<u8>,Ghost(at):Ghost<Address>,
    group:usize,start:usize,history:&mut Ghost<History>) -> (r:Option<Vec<u8>>)
    requires old(encoder).call@ is None,
    ensures old(encoder).took(final(encoder),FieldCall::Spell(path@,separator,spelling_vec(r))),
        S::gnu() && separator is None && path.len()>0 ==> r == Some(path),
        final(history)@ == old(history)@.push(Reply::Encode(at,group as int,start as int,path@,spelling_vec(r))),
{
    let ghost operand = path@;
    let r = encoder.encode(path,separator);
    *history = Ghost(history@.push(Reply::Encode(at,group as int,start as int,operand,spelling_vec(r))));
    r
}

fn base<'a>(source:Option<&'a [u8]>,relative:bool) -> (r:Option<&'a [u8]>)
    requires relative ==> (source matches Some(path) ==> load::absolute_path(path@)),
    ensures spelling(r) == match source {
        Some(path) if relative => crate::path_coordinates::parent_bytes(path@),
        _ => None,
    }, r matches Some(base) ==> load::absolute_path(base@),
{
    let parent = crate::path_coordinates::parent;
    if relative { source.and_then(parent) } else { None }
}

fn reject<E>(reason: replay::Rejection<'_, Option<&[u8]>>) -> (r:Contextual<E>)
    ensures match reason {
        replay::Rejection::Depth(path) => location(r.0) == Some(path@) && r.1 == GrammarError::Depth,
        replay::Rejection::InvalidPath => r == (None,GrammarError::InvalidPath),
        replay::Rejection::InvalidSpan(source) => location(r.0) == spelling(*source) && r.1 == GrammarError::InvalidSpan,
        replay::Rejection::InvalidFrame(source) => location(r.0) == spelling(*source) && r.1 == GrammarError::InvalidRebase,
    },
{
    let frame = match reason {
        replay::Rejection::InvalidSpan(source) | replay::Rejection::InvalidFrame(source) => *source,
        _ => None,
    };
    replay::rejection(reason,frame)
}

type Prepared<F> = (Vec<Vec<u8>>,Owners<Arc<F>>);
type Outcome<F,E> = Result<ControlFlow<(),Option<Prepared<F>>>,E>;
type Receipt<I,End> = (I,End,order::Frame);

#[verifier::prophetic]
spec fn root<I:Session<F,E>,F,E>(args:Seq<Vec<u8>>, walker:I, frame:&F, bytes:usize, mode:bool) -> bool {
    let progress = walker.progress();
    &&& I::source_path(frame) is None
    &&& I::address(frame) == Seq::empty() && I::input(frame) is None && I::base_path(frame) is None
    &&& I::argv(frame) == word_bytes(args)
    &&& I::replay_mode(frame) == mode
    &&& progress.bytes_left == bytes && progress.ready() && progress.input_origin is Some
    &&& progress.history == Seq::empty() && progress.owners.len() == 0
    &&& progress.root_words == I::argv(frame)
}

fn walk<I:Session<F,E>,F,E>(args:&[Vec<u8>], walker:I, frame:F, depth:u8, bytes:usize, mode:bool, actual:&mut Ghost<Receipt<I,I::End>>)
    -> (r:Outcome<I::File,E>)
    requires root(args@,walker,&frame,bytes,mode),
    ensures replay::concluded(&frame,depth as nat,walker,final(actual)@,r),
{
    replay::session(walker,frame,depth,actual)
}

fn visit_until<I:Session<F,E>,F,E>(args:&[Vec<u8>], walker:I, frame:F, depth:u8, bytes:usize,actual:&mut Ghost<Receipt<I,I::End>>)
    -> (r:Result<ControlFlow<()>,E>)
    requires root(args@,walker,&frame,bytes,false),
    ensures exists|output:Outcome<I::File,E>|
        #[trigger] replay::concluded(&frame,depth as nat,walker,final(actual)@,output) && r == match output {
            Ok(ControlFlow::Break(())) => Ok(ControlFlow::Break(())),
            Ok(ControlFlow::Continue(_)) => Ok(ControlFlow::Continue(())),
            Err(error) => Err(error),
        },
{
    replay::visited(walk(args,walker,frame,depth,bytes,false,actual))
}

fn rewrite_until<I:Session<F,E>,F,E>(args:&[Vec<u8>], walker:I, frame:F, depth:u8, bytes:usize,actual:&mut Ghost<Receipt<I,I::End>>)
    -> (r:Result<Option<Prepared<I::File>>,E>)
    requires root(args@,walker,&frame,bytes,true),
    ensures exists|output:Outcome<I::File,E>|
        #[trigger] replay::concluded(&frame,depth as nat,walker,final(actual)@,output) && replay::rewrite_report(output,r),
{
    replay::rewritten(walk(args,walker,frame,depth,bytes,true,actual))
}

fn visit_all<I:Session<F,E>,F,E>(args:&[Vec<u8>],walker:I,frame:F,depth:u8,bytes:usize,actual:&mut Ghost<Receipt<I,I::End>>)
    -> (r:Result<(),E>)
    requires root(args@,walker,&frame,bytes,false),
    ensures exists|output:Outcome<I::File,E>|
        #[trigger] replay::concluded(&frame,depth as nat,walker,final(actual)@,output) && r == match output {
            Ok(_) => Ok(()), Err(error) => Err(error),
        },
{
    visit_until(args,walker,frame,depth,bytes,actual).map(|_| ())
}

fn rewrite_all<I:Session<F,E>,F,E>(args:&[Vec<u8>],walker:I,frame:F,depth:u8,bytes:usize,actual:&mut Ghost<Receipt<I,I::End>>)
    -> (r:Result<Option<Prepared<I::File>>,E>)
    requires root(args@,walker,&frame,bytes,true),
    ensures exists|output:Outcome<I::File,E>|
        #[trigger] replay::concluded(&frame,depth as nat,walker,final(actual)@,output) && replay::rewrite_report(output,r),
{
    rewrite_until(args,walker,frame,depth,bytes,actual)
}

trait Environment: Namespace + Sized {
    type Directory: CwdKernel;
}

// Bind the native directory adapter to the live slots at this load. A
// fallback directory walk must not borrow an already occupied descriptor.
spec fn directory_frame<N:Environment>(cwd:&Cwd<N::Directory>,io:&N) -> bool {
    &&& N::Directory::libc().abi()==crate::native_task::HOST
    &&& cwd.covers(io)
}

// The pinned Unix Path::absolute rejects an empty spelling before reading cwd.
// Its error kind, message and absence of a custom payload are public observations.
const EMPTY_PATH_MESSAGE: &str = "cannot make an empty path absolute";

spec fn empty_source<N:Environment>(e:Os<N>) -> bool {
    literal(e,Category::InvalidInput,false,EMPTY_PATH_MESSAGE.spec_bytes())
}

spec fn resolved<N:Environment>(path:Seq<u8>,r:Result<Seq<u8>,Os<N>>,samples:load::DirectorySamples) -> bool {
    let result = path_coordinates::resolved_bytes(path,samples);
    let success = r matches Ok(p) && result==Some(Ok(p));
    if path.len()==0 {
        samples.len()==0 && result==Some(Err(ResolveError::EmptyPath))
            && (r matches Err(e) && empty_source::<N>(e))
    } else if load::absolute_path(path) {
        samples.len()==0 && success
    } else {
        samples.len()==1 && match samples[0] {
            Ok(_) => success,
            Err(n) => result==Some(Err(ResolveError::CurrentDirectory(n))) && r==Err(N::os_error(n))
                && N::os_error(n).raw_errno()==Some(n),
        }
    }
}

spec fn gnu_event<P:Environment>(event:load::Event<Os<P>>) -> bool {
    match event {
        load::Event::Absolute(_,_,_) => true,
        load::Event::Decode(bytes,Ok(words)) => lexer::decoded(bytes,words),
        load::Event::Decode(bytes,Err(e)) => crate::quoting::gnu_decode(bytes) is None
            && invalid(e,Rejection::Quoting),
        load::Event::Prepare(_,before,after,result) => before == after && result == Ok(()),
    }
}

// The syntax supplies both operations. Record each actual argument
// and reply, including the preparation prefix on failure.
trait DecodeLaw<P:Environment>: Vocabulary {
    spec fn valid(&self,event:load::Event<Os<P>>) -> bool;
}

spec fn permitted<P:Environment,S:DecodeLaw<P>>(syntax:&S,e:load::Event<Os<P>>) -> bool {
    match e {
        load::Event::Absolute(spelling,r,delta) => resolved::<P>(spelling,r,delta),
        _ => syntax.valid(e) && (S::gnu() ==> gnu_event::<P>(e)),
    }
}

trait Decoder<P:Environment>: DecodeLaw<P> + Sized {

    fn decode(&self, contents:&[u8]) -> (r:Result<load::Words,Os<P>>)
        ensures permitted::<P,Self>(self,load::Event::Decode(contents@,match r { Ok(words) => Ok(word_bytes(words@)), Err(e)=>Err(e) }));

    fn prepare(&self,path:&[u8],words:&mut [Vec<u8>]) -> (r:Result<(),Os<P>>)
        ensures permitted::<P,Self>(self,load::Event::Prepare(path@,word_bytes(old(words)@),word_bytes(final(words)@),r)),
            final(words).len()==old(words).len();
}

impl<P:Environment> DecodeLaw<P> for Gnu<P> {
    closed spec fn valid(&self,event:load::Event<Os<P>>) -> bool { gnu_event::<P>(event) }
}

impl<P:Environment> Decoder<P> for Gnu<P> {
    fn decode(&self, contents:&[u8]) -> (r:Result<load::Words,Os<P>>) {
        let invalid_input = || -> (e:Os<P>) ensures invalid(e,Rejection::Quoting),
        { Os::<P>::from_static(Category::InvalidData,bounds::GNU_QUOTING_ERROR.as_bytes()) };
        let r = split_gnu(contents).ok_or_else(invalid_input);
        proof { let out = r; if let Ok(words) = out { lexer::accepted(contents,words); } }
        r
    }

    fn prepare(&self,path:&[u8],words:&mut [Vec<u8>]) -> Result<(),Os<P>> {
        Ok(())
    }
}

struct ReadLog<P:Environment> {
    events:Seq<load::Event<Os<P>>>,
    before:Cwd<P::Directory>,
    after:Cwd<P::Directory>,
}
impl<P:Environment> ReadLog<P> {
    // A decode or prepare reply ends the custom grammar interval. A
    // directory failure or a failed read reaches neither operation.
    spec fn decoded(&self) -> bool {
        self.events.len()>0 && (self.events.last() is Decode || self.events.last() is Prepare)
    }

    spec fn captured(&self) -> bool {
        if self.events.len()>0 && self.events.first() is Absolute {
            &&& path_coordinates::cwd_effect(self.before,self.after)
            &&& self.before.live()==self.after.live()
            &&& self.events.first()->Absolute_0.len()==0 ==> self.before==self.after
            &&& self.after.observations().skip(self.before.observations().len() as int)
                == self.events.first()->Absolute_2
        } else { self.before==self.after }
    }
}

struct Decoding<'a,P:Environment,S:Decoder<P>> {
    syntax:&'a S, os:Cwd<P::Directory>, start:Ghost<Cwd<P::Directory>>, log:Ghost<Seq<load::Event<Os<P>>>>,
}
impl<'a,P:Environment,S:Decoder<P>> Decoding<'a,P,S> {
    spec fn receipt(&self) -> ReadLog<P> {
        ReadLog { events:self.log@,before:self.start@,after:self.os }
    }
}

impl<'a,P:Environment,S:Decoder<P>> Grammar for Decoding<'a,P,S> {
    type Error = Os<P>;
    type Origin = (S,Cwd<P::Directory>);
    closed spec fn origin(&self) -> Self::Origin { (*self.syntax,self.start@) }
    closed spec fn linked(&self) -> bool {
        &&& self.receipt().captured()
        &&& forall|i:int| 0 <= i < self.log@.len() ==> permitted::<P,S>(self.syntax,#[trigger] self.log@[i])
    }
    closed spec fn events(&self) -> Seq<load::Event<Os<P>>> { self.log@ }

    fn absolute(&mut self, spelling:&[u8]) -> (r:Result<Vec<u8>,Os<P>>) {
        let ghost start = self.os.observations().len();
        let r = match path_coordinates::absolute_response(&mut self.os,spelling) {
            Ok(path) => Ok(path),
            Err(ResolveError::EmptyPath) => {
                Err(Os::<P>::constant(Ghost((Category::InvalidInput,EMPTY_PATH_MESSAGE.spec_bytes()))))
            },
            Err(ResolveError::CurrentDirectory(errno)) => Err(P::from_raw_os_error(errno)),
        };
        proof { Cwd::<P::Directory>::preserved(old(self).os,self.os); }
        let ghost delta = self.os.observations().skip(start as int);
        let ghost returned = r;
        self.log = Ghost(self.log@.push(load::Event::Absolute(spelling@,
            match returned { Ok(path) => Ok(path@), Err(e) => Err(e) },delta)));
        assert(self.log@.first()==self.log@.last());
        r
    }

    fn decode(&mut self, contents:&[u8]) -> (r:Result<load::Words,Os<P>>) {
        let r = self.syntax.decode(contents);
        let ghost returned = r;
        self.log = Ghost(self.log@.push(load::Event::Decode(contents@,
            match returned { Ok(words) => Ok(word_bytes(words@)), Err(e) => Err(e) })));
        r
    }

    fn prepare(&mut self,path:&[u8],words:&mut [Vec<u8>]) -> (r:Result<(),Os<P>>) {
        let ghost before = word_bytes(words@);
        let r = self.syntax.prepare(path,words);
        self.log = Ghost(self.log@.push(load::Event::Prepare(path@,before,word_bytes(words@),r)));
        r
    }
}

spec fn gnu_group<S:Vocabulary + ?Sized>(word:Seq<u8>,group:Group<'_,S::Word<'_>>) -> bool {
    &&& group.words == 1
    &&& if observations::gnu_include(word) {
        group.prefix@ == seq![b'@'] && (group.kind matches crate::option::Kind::Files { paths,separator }
            && paths@ == word.skip(1) && separator is None)
    } else {
        group.prefix@.len() == 0 && (group.kind matches crate::option::Kind::Word(value)
            && S::observed(&value) == seq![word])
    }
}

// A custom grammar may answer arbitrarily. Only GNU must implement
// the built-in grouping profile, and its implementation is checked below.
trait Classify: Vocabulary {
    spec fn grouping(&self,tail:Words,source:Option<Seq<u8>>,answer:Answer<'_,Self::Word<'_>,Self::Issue>) -> bool;
    fn next_in<'w>(&self,words:&'w [Vec<u8>],source:Option<&[u8]>) -> (r:Answer<'w,Self::Word<'w>,Self::Issue>)
        requires words.len()>0,
        ensures self.grouping(word_bytes(words@),spelling(source),r),
            Self::gnu() ==> (r matches Ok(group) && gnu_group::<Self>(words@[0]@,group));
}

impl<P:Environment> Classify for Gnu<P> {
    closed spec fn grouping(&self,tail:Words,source:Option<Seq<u8>>,answer:Answer<'_,&[u8],Self::Issue>) -> bool {
        tail.len()>0 && (answer matches Ok(group) && gnu_group::<Self>(tail[0],group))
    }
    fn next_in<'w>(&self,words:&'w [Vec<u8>],_source:Option<&[u8]>) -> Answer<'w,&'w[u8],Self::Issue> {
        Ok(bounds::gnu_group(words))
    }
}

fn classify<'w,S:Classify>(syntax:&S,frame:&'w Frame<'_>,index:usize,
    Ghost(root):Ghost<Words>,history:&mut Ghost<History>,receipt:&mut Ghost<Option<Query<'w,S::Word<'w>,S::Issue>>>,
) -> (r:Classified<'w,S::Word<'w>,S::Issue>)
    requires index < frame.args.words().len(),
        replay::group_input(old(history)@,root,frame.at@,index as int,
            word_bytes(frame.args.words()).skip(index as int),spelling_vec(frame.source)),
    ensures final(history)@ == old(history)@.push(replay::group_reply(frame.at@,index as int,r)),
        final(receipt)@ matches Some((tail,path,answer)) && {
            &&& tail@ == frame.args.words().skip(index as int) && spelling(path) == spelling_vec(frame.source)
            &&& replay::group_input(old(history)@,root,frame.at@,index as int,word_bytes(tail@),spelling(path))
            &&& S::next_in.ensures((syntax,tail,path),answer)
            &&& syntax.grouping(word_bytes(tail@),spelling(path),answer)
            &&& admitted(index as int,frame.args.words().len(),spelling(path),answer,r)
        },
        r matches Ok((next,group)) ==> index < next <= frame.args.words().len() && next == index + group.words,
        S::gnu() ==> (r matches Ok((next,group)) && next == index + 1 &&
            gnu_group::<S>(frame.args.words()[index as int]@,group) &&
            observations::gnu_reply(final(history)@,root,final(history)@.last())),
{
    let mut scanner = Classifier { syntax, next_in:Some(S::next_in), call:Ghost(None) };
    let r = observe_group(&mut scanner,frame,index,Ghost(root),history);
    *receipt = scanner.call;
    proof {
        if S::gnu() {
            let input = observations::source(old(history)@,root,frame.at@)->Some_0;
            let i = index as int;
            assert(input.skip(i)[0] == word_bytes(frame.args.words()).skip(i)[0]);
            assert(scanner.call@->Some_0.0@[0] == frame.args.words()[i]);
            observations::preserve_source(old(history)@,history@,root,frame.at@);
        }
    }
    r
}

spec fn received<N:Environment,S:Decoder<N>>(
    syntax:&S,files:RegularInput<N>,path:Seq<u8>,before:usize,after:usize,
    receipt:ReadLog<N>,result:load::Report<Os<N>>,data:Option<load::Input>,
) -> bool {
    let log = receipt.events;
    &&& receipt.captured()
    &&& parser_input(files,log,before,after)
    &&& directory_frame::<N>(&receipt.before,&files.origin().1)
    &&& directory_frame::<N>(&receipt.after,&files.origin().1)
    &&& if S::relative() && files.events().len()==0 { files.origin().1==files.actor() } else { files.recorded() }
    &&& load::loaded::<RegularInput<N>>(S::relative(),path,files.events(),log,before,after,result)
    &&& forall|i:int| 0 <= i < log.len() ==> permitted::<N,S>(syntax,#[trigger] log[i])
    &&& data == if result is Ok { Some(load::input(files.events(),log)) } else { None }
}

fn read<N:Environment,S:Decoder<N>>(
    files:&mut RegularInput<N>,os:Cwd<N::Directory>,syntax:&S,spelling:&[u8],remaining:&mut usize,
    Ghost(at):Ghost<Address>,history:&mut Ghost<History>,observed:&mut Ghost<Seq<load::Event<Os<N>>>>,
) -> (reply:(Loaded<Os<N>>,Cwd<N::Directory>))
    requires old(files).events().len() == 0, old(files).stream_bound(),
        directory_frame::<N>(&os,&old(files).origin().1),
    ensures final(files).origin() == old(files).origin(), final(files).restored(), final(files).stream_bound(), {
        let (r,after) = reply;
        let data = final(history)@.last()->Read_2;
        &&& *final(remaining)<=*old(remaining)
        &&& final(history)@ == old(history)@.push(Reply::Read(at,spelling@,data))
        &&& received::<N,S>(syntax,*final(files),spelling@,*old(remaining),*final(remaining),
            ReadLog { events:final(observed)@,before:os,after },load::projected(r),data)
        &&& match r {
            Ok((path,words)) => data matches Some(input) &&
                load::child_input(input,S::relative(),spelling@,path@,word_bytes(words@),*old(remaining),*final(remaining))
                && (S::gnu() ==> lexer::decoded(input.contents,input.decoded) && input.prepared == input.decoded
                && word_bytes(words@) == lexer::tokens(input.contents)),
            Err(e) => ((!S::relative() || load::absolute_path(spelling@)) ==> e.path@ == spelling@) && data is None,
        }
    },
{
    let relative = S::file_relative();
    let mut grammar = Decoding::<N,S> { syntax, os, start:Ghost(os), log:Ghost(Seq::empty()) };
    let r = observe_load(files,&mut grammar,spelling,relative,remaining,Ghost(at),history);
    let ghost returned = r;
    proof {
        let reads = files.events();
        let log = grammar.events();
        *observed = Ghost(log);
        assert(forall|i:int| 0 <= i < log.len() ==> permitted::<N,S>(syntax,#[trigger] log[i]));
        if files.events().len()==0 {
            files.no_read();
        }
        if !relative || load::absolute_path(spelling@) {
            assert(load::parsed::<RegularInput<N>>(spelling@,reads,start(log,load::projected(r)),*old(remaining),*remaining));
        }
        if S::gnu() {
            assert(forall|i:int| 0 <= i < log.len() ==> gnu_event::<N>(#[trigger] log[i]));
            let t = start(log,load::projected(r));
            if let Ok((path,words)) = returned {
                let data = load::input(reads,log);
                assert(event(t) == log[0]);
                let bytes = log[0]->Decode_0;
                assert(read_budget::read_result::<RegularInput<N>>(reads,spelling@,*old(remaining),*remaining,Ok(bytes)));
                assert(reads[3] matches FileEvent::Closed(_,ReadState::Observed(_,observed)) && observed == bytes);
                assert(log[1] matches load::Event::Prepare(source,original,prepared,Ok(())) &&
                    source == path@ && original == data.decoded && prepared == data.prepared);
                assert(gnu_event::<N>(log[0]) && gnu_event::<N>(log[1]));
                assert(lexer::decoded(data.contents,data.decoded));
                lexer::decoded_tokens(data.contents,data.decoded);
                assert(load::child_input(data,false,spelling@,path@,word_bytes(words@),*old(remaining),*remaining));
            }
        }
    }
    (r,grammar.os)
}

trait Codec: Vocabulary {
    spec fn label() -> Seq<u8>;
    spec fn accepts(&self,word:Seq<u8>,answer:bool) -> bool;
    // A particular encoder chooses a spelling. The traversal needs its meaning.
    spec fn produces(&self,words:Words,bytes:Seq<u8>) -> bool;
    spec fn encoding() -> spec_fn(Words,Seq<u8>)->bool;

    fn staged_name() -> (name:&'static [u8]) ensures name@ == Self::label();
    fn can_encode(&self,word:&Vec<u8>) -> (r:bool) ensures self.accepts(word@,r);
    fn encode(&self,words:&[Vec<u8>]) -> (bytes:Vec<u8>)
        requires forall|i:int| 0 <= i < words.len() ==> self.accepts(#[trigger] words@[i]@,true),
        ensures self.produces(word_bytes(words@),bytes@), (Self::encoding())(word_bytes(words@),bytes@);
}

impl<P:Environment> Codec for Gnu<P> {
    closed spec fn label() -> Seq<u8> { bounds::GNU_STAGED_NAME@.drop_last() }
    closed spec fn accepts(&self,word:Seq<u8>,answer:bool) -> bool { answer == !word.contains(0) }
    closed spec fn produces(&self,words:Words,bytes:Seq<u8>) -> bool { bytes == encoded_lines(words) }
    closed spec fn encoding() -> spec_fn(Words,Seq<u8>)->bool { |argv:Words,bytes:Seq<u8>| gnu_represents(bytes,argv) }

    fn staged_name() -> &'static [u8] { &bounds::GNU_STAGED_NAME[..12] }
    fn can_encode(&self,word:&Vec<u8>) -> bool { bounds::nul_free(word.as_slice()) }
    fn encode(&self,words:&[Vec<u8>]) -> Vec<u8> { double_quoted_lines(words) }
}

// Every successful GNU read can be rendered. Decoding this spelling
// preserves the words and rendering them again gives the identical bytes.
proof fn gnu_normal_form<P:Environment>(
    gnu:&Gnu<P>,input:&[u8], first:load::Words, words:&[Vec<u8>],
    bytes:Vec<u8>, text:&[u8], reply:Result<load::Words,Os<P>>,
)
    requires <Gnu<P> as Decoder<P>>::decode.ensures((gnu,input),Ok(first)), first@ == words@,
    ensures
        <Gnu<P> as Codec>::encode.requires((gnu,words)),
        <Gnu<P> as Codec>::encode.ensures((gnu,words),bytes) && text@ == bytes@ &&
            <Gnu<P> as Decoder<P>>::decode.ensures((gnu,text),reply) ==>
            (reply matches Ok(again) && word_bytes(again@) == word_bytes(words@)
                && encoded_lines(word_bytes(again@)) == bytes@ && lexer::tokens(bytes@) == lexer::tokens(input@)),
{
    let argv = word_bytes(words@);
    lexer::decoded_tokens(input@,argv);
    assert forall|i:int| 0 <= i < words.len() implies gnu.accepts(#[trigger] words@[i]@,true) by {
        assert(argv[i] == words@[i]@);
    }
    if <Gnu<P> as Codec>::encode.ensures((gnu,words),bytes) {
        lexer::encoded_tokens(bytes@,argv);
    }
}

spec fn accepted_words<S:Codec>(syntax:&S,words:Seq<Vec<u8>>,end:int) -> bool {
    forall|i:int| 0 <= i < end ==> syntax.accepts(#[trigger] words[i]@,true)
}

// A storage attempt uses one permitted encoding of all the accepted words.
spec fn stored_file<K:Environment+Kernel,S:Codec>(
    syntax:&S,start:&K,log:History,before:&LinuxDescriptors<K>,after:&LinuxDescriptors<K>,
    prior:Seq<Arc<StageFile<K>>>, retained:Seq<Arc<StageFile<K>>>,
    path:Seq<u8>, words:Seq<Vec<u8>>, r:Result<Vec<u8>,FileError<StageError<Os<K>>>>,
) -> bool {
    let argv = word_bytes(words);
    let reported = |n,image| image_returned(start,&before.0,prior,log,S::gnu(),n,image);
    let encoded = |bytes:Seq<u8>| reported(words.len(),Some(bytes)) && syntax.produces(argv,bytes) && (S::encoding())(argv,bytes);
    match r {
        Ok(name) => {
            let bytes = retained.last().bytes();
            &&& accepted_words(syntax,words,words.len() as int) && encoded(bytes)
            &&& staged::stored(prior,retained,bytes,Ok::<_,staged::StoreError<Os<K>>>(name))
            &&& exists|label:&[u8]| staged::store_success(before,after,label,bytes,*retained.last()) && label@ == S::label()
        },
        Err(error) => error.path@ == path && retained == prior && match error.source {
            StageError::Word(i) => *after == *before && i < words.len() && accepted_words(syntax,words,i as int)
                && syntax.accepts(words[i as int]@,false) && reported(i as nat+1,None),
            StageError::Store(e) => accepted_words(syntax,words,words.len() as int) && exists|label:&[u8],bytes:Seq<u8>|
                #[trigger] staged::store_error(before,after,label,Some(bytes),e) && label@ == S::label() && encoded(bytes),
        },
    }
}

fn stage_file<K:Environment+Kernel,D:Inputs<K>,S:Codec>(
    syntax:&S,storage:&mut LinuxDescriptors<K>,files:&mut Owners<Arc<StageFile<K>>>,child:Option<Vec<u8>>,words:&[Vec<u8>],
    inputs:&mut D,prior:Ghost<History>,ready:&mut Ghost<K>,
) -> (r:Result<Vec<u8>,FileError<StageError<Os<K>>>>)
    requires child is Some,
    ensures stored_file(syntax,&old(storage).0,prior@,&LinuxDescriptors(final(ready)@),final(storage),old(files).0@,final(files).0@,child->Some_0@,words@,r),
{
    let name = S::staged_name();
    let accepts = |word:&Vec<u8>| -> (r:bool) ensures syntax.accepts(word@,r),
        { syntax.can_encode(word) };
    let encode = |words:&[Vec<u8>]| -> (bytes:Vec<u8>)
        requires accepted_words(syntax,words@,words.len() as int),
        ensures syntax.produces(word_bytes(words@),bytes@), (S::encoding())(word_bytes(words@),bytes@),
        { syntax.encode(words) };
    let path = child.unwrap();
    stage_encoded(storage,files,inputs,syntax,prior,ready,name,words,accepts,encode)
        .map_err(|source:StageError<Os<K>>| -> (r:FileError<StageError<Os<K>>>)
            ensures r.path==path, r.source==source,
            { load::at(path,source) })
}

// The executable traversal is the production shared kernel. These are its
// argument, diagnostic and returning OS projections.
type Cause<E,O,I> = crate::issue::Cause<E,O,I,O>;

// Capture the cause at the operation that can fail. Only an editor can
// stop the walk. Other failures reach the caller with their original cause.
spec fn observed_failure<T,C,E>(reply:Result<T,C>,tag:spec_fn(C)->E) -> Option<replay::Failure<E>> {
    match reply { Ok(_) => None, Err(e) => Some(replay::Failure::Error(tag(e))) }
}

fn source_bytes(source:&Option<Vec<u8>>) -> (r:Option<&[u8]>)
    ensures spelling(r) == spelling_vec(*source),
{
    match source { Some(path) => Some(path.as_slice()), None => None }
}

// Value contract for Cow<[Vec<u8>]>. Borrowing does not copy
// the root, and its first replacement is the only copy-on-write transition.
enum Args<'a> { Borrowed(&'a [Vec<u8>]), Owned(Vec<Vec<u8>>) }

// Returning from the standard slice-to-Vec clone preserves every argument
// and its position. Allocation, spare capacity and addresses are immaterial.
#[verus::trusted]
#[verifier::external_body]
fn owned_args(args:&[Vec<u8>]) -> (r:Vec<Vec<u8>>)
    ensures
        r@.map_values(|word:Vec<u8>| word@) == args@.map_values(|word:Vec<u8>| word@),
        r.len() == args.len(),
{
    args.to_vec()
}

impl<'a> Args<'a> {
    spec fn words(&self) -> Seq<Vec<u8>> {
        match self { Self::Borrowed(words) => words@, Self::Owned(words) => words@ }
    }

    fn as_slice(&self) -> (r:&[Vec<u8>])
        ensures r@ == self.words(),
    {
        match self { Self::Borrowed(words) => words, Self::Owned(words) => words.as_slice() }
    }

    fn into_owned(self) -> (r:Vec<Vec<u8>>)
        ensures word_bytes(r@) == word_bytes(self.words()),
    {
        match self { Self::Borrowed(words) => owned_args(words), Self::Owned(words) => words }
    }

    fn replace(&mut self,index:usize,word:Vec<u8>)
        requires index < old(self).words().len(),
        ensures word_bytes(final(self).words()) == word_bytes(old(self).words()).update(index as int,word@),
    {
        if let Self::Borrowed(words) = self { *self = Self::Owned(owned_args(words)); }
        match self {
            Self::Owned(words) => replay::replace_word(words.as_mut_slice(),index,word),
            Self::Borrowed(_) => { proof { assert(false); } verus_exec_expr! { unreachable!() } }
        }
        proof { assert(word_bytes(self.words()) =~= word_bytes(old(self).words()).update(index as int,word@)); }
    }
}

struct Frame<'a> {
    args: Args<'a>,
    source: Option<Vec<u8>>,
    at: Ghost<Address>,
    input: Ghost<Option<load::Input>>,
    replay: bool,
}

// The physical checkpoint uses the completed word's position in this walk.
spec fn editor_returned<K:Kernel>(prior:&LinuxDescriptors<K>,after:&LinuxDescriptors<K>,at:nat) -> bool {
    &&& native_commit::retains(&prior.0,&after.0)
    &&& after.0.history() == prior.0.history().push((Call::EditorReturned(at),native_commit::Reply::Done))
}

spec fn released<K:Kernel,F:OpenFile>(files:Seq<Arc<F>>,end:WalkEnd<K>) -> bool {
    &&& command_drop::retired(files,end.2,descriptor_table(&end.0),descriptor_table(&end.1))
    &&& command_drop::decrements(&end.0,&end.1,files,end.2)
    &&& command_drop::includes_pending(files,end.2)
}

// At the last local decrement of a registered slot the raw count
// distinguishes a private file from a surviving external sibling.
proof fn registration_lifetime<K:Kernel,F:OpenFile>(
    files:Seq<Arc<F>>,end:WalkEnd<K>,reg:Registration,
) -> (last:int)
    requires released(files,end), model::has_owner(files,reg), descriptor_table(&end.0).contains_key(reg.image.slot),
    ensures 0<=last<files.len(), files[last].slot()==reg.image.slot,
        forall|j:int| last<j<files.len() ==> (#[trigger] files[j]).slot()!=reg.image.slot,
        command_drop::sampled(&end.1,end.0.history().len()+command_drop::extent(end.2.take(last)),files[last],end.2[last]),
        descriptor_table(&end.1).contains_key(reg.image.slot) <==> end.2[last]>1,
        end.2[last]>1 ==> descriptor_table(&end.1)[reg.image.slot]==descriptor_table(&end.0)[reg.image.slot],
{
    let slot=reg.image.slot;
    let from=choose|i:int| 0<=i<files.len() && #[trigger] model::backs(files[i],reg.image);
    let last=crate::native_arc::last_owner(files,from);
    let shared=end.2[last]>1;
    assert forall|j:int| 0<=j<files.len() && (#[trigger] files[j]).slot()==slot implies
        command_drop::observed_count(crate::native_arc::strong(files.skip(j),slot),end.2[j],shared)
        by { assert(end.2[j]>0); }
    command_drop::batch_lifetime(files,end.2,descriptor_table(&end.0),descriptor_table(&end.1),slot,shared);
    last
}

proof fn keep_registered<F:OpenFile>(regs:model::Registrations,live:Seq<Arc<F>>,
    before:inheritance::DescriptorTable,after:inheritance::DescriptorTable)
    requires model::backed(regs,live), replay::registered(regs,before),
        command_drop::kept(live,before,after),
    ensures replay::registered(regs,after),
{
    assert forall|reg:Registration| #[trigger] regs.contains(reg) implies {
        let fd = reg.image.slot;
        &&& after.contains_key(fd)
        &&& after[fd]==before[fd]
    } by {
        let i = choose|i:int| 0 <= i < live.len() && #[trigger] model::backs(live[i],reg.image);
        assert(live[i].slot()==reg.image.slot);
    }
}

// A returning extension may change unrelated slots and the flags of
// caller-owned files. Ownership protects occupancy. Private registrations
// additionally preserve the actual binding and close-on-exec flag.
spec fn checkpoint<K:Kernel>(before:&K,after:&K,log:History,live:Seq<Arc<StageFile<K>>>,call:Call) -> bool {
    &&& native_commit::retains(before,after)
    &&& after.history() == before.history().push((call,native_commit::Reply::Done))
    &&& held(log,before) ==> held(log,after)
    &&& occupied(live,before) ==> occupied(live,after)
}

// Partial move of Walker.files leaves syntax and edit to drop in field
// order. Each returning destructor sees the private bindings intact.
spec fn scope_end<K:Kernel>(before:&K,after:&K,log:History,live:Seq<Arc<StageFile<K>>>) -> bool {
    let mid = after.slots_at(before.history().len() as int + 1);
    &&& native_commit::retains(before,after)
    &&& after.history() == before.history()
        .push((Call::GrammarDropped(log.len()),native_commit::Reply::Done))
        .push((Call::EditorDropped(log.len()),native_commit::Reply::Done))
    &&& occupied(live,before) ==> {
        &&& occupied(live,after)
        &&& forall|j:int| 0<=j<live.len() ==> mid.contains_key((#[trigger] live[j]).slot())
    }
    &&& held(log,before) ==> {
        &&& replay::registered(observations::registrations(log),crate::native_directory::descriptors(mid))
        &&& held(log,after)
    }
}

trait Syntax<K:Environment>: Classify + Decoder<K> + Fields + Codec {}
impl<K:Environment,S:Classify+Decoder<K>+Fields+Codec> Syntax<K> for S {}

// A user classifier can run a tool. Observe the table again on return.
// The grammar's own effects are opaque, and Rust ownership still protects
// the retained vector. The built-in grammar needs no such observation.
spec fn grammar_returned<K:Kernel>(before:&K,after:&K,live:Seq<Arc<StageFile<K>>>,log:History,reply:Reply,pure:bool) -> bool {
    if pure { *before==*after }
    else { checkpoint(before,after,log,live,Call::GrammarReturned(log.len()+1,reply)) }
}

spec fn image_returned<K:Kernel>(before:&K,ready:&K,live:Seq<Arc<StageFile<K>>>,log:History,
    gnu:bool,n:nat,image:Option<Seq<u8>>) -> bool {
    if gnu { *before==*ready }
    else { checkpoint(before,ready,log,live,Call::ImageReturned(log.len()+1,n,image)) }
}

// The callback has transferred the proposal before validation. A NUL
// short-circuits the grammar and so cannot consume an external reply.
spec fn validation<K:Kernel>(before:&K,after:&K,live:Seq<Arc<StageFile<K>>>,log:History,
    gnu:bool,word:Seq<u8>,accepted:bool) -> bool {
    if gnu || word.contains(0) { *before==*after }
    else { checkpoint(before,after,log,live,Call::ValidationReturned(log.len(),word,accepted)) }
}

trait Inputs<K:Environment+Kernel> {
    // The directory adapter sees this process's occupied descriptors.
    // Its prior samples and the input scratch table are unrestricted.
    fn observe(&mut self,actor:Ghost<K>) -> (r:(&mut RegularInput<K>,Cwd<K::Directory>))
        ensures directory_frame::<K>(&r.1,&actor@);

    fn after_syntax<S:Vocabulary>(&mut self,storage:&mut LinuxDescriptors<K>,syntax:S,
        live:&Owners<Arc<StageFile<K>>>,log:Ghost<History>)
        ensures checkpoint(&old(storage).0,&final(storage).0,log@,live.0@,Call::GrammarDropped(log@.len())),
            S::gnu() ==> final(storage).table()==old(storage).table();

    fn after_editor_drop<T,E,S:Vocabulary,F:callback::Editor<T,E,S>>(
        &mut self,storage:&mut LinuxDescriptors<K>,live:&Owners<Arc<StageFile<K>>>,editor:callback::Calls<T,E,F,S>)
        ensures checkpoint(&old(storage).0,&final(storage).0,editor@,live.0@,Call::EditorDropped(editor@.len()));

    fn after_grammar<S:Vocabulary>(&mut self,storage:&mut LinuxDescriptors<K>,syntax:&S,
        live:&Owners<Arc<StageFile<K>>>,log:Ghost<History>,called:Ghost<bool>)
        requires log@.len()>0, log@.last() is Read ||
            (called@ && (log@.last() is Group || log@.last() is Field || log@.last() is Encode)),
        ensures grammar_returned(&old(storage).0,&final(storage).0,live.0@,log@.drop_last(),log@.last(),S::gnu() || !called@);

    fn after_image<S:Codec>(&mut self,storage:&mut LinuxDescriptors<K>,syntax:&S,
        live:&Owners<Arc<StageFile<K>>>,prior:Ghost<History>,n:Ghost<nat>,image:&Result<Vec<u8>,usize>)
        ensures image_returned(&old(storage).0,&final(storage).0,live.0@,prior@,S::gnu(),n@,match *image { Ok(b) => Some(b@), Err(_) => None });

    fn after_validation<S:Fields>(&mut self,storage:&mut LinuxDescriptors<K>,syntax:&S,
        live:&Owners<Arc<StageFile<K>>>,log:Ghost<History>,word:&[u8],result:&Result<(),Contextual<S::Issue>>)
        ensures validation(&old(storage).0,&final(storage).0,live.0@,log@,S::gnu(),word@,*result is Ok);

    // The editor may open or release unrelated files. Keep each earlier
    // response slot and its flags, and sample the rest of the table anew.
    fn after_editor(&mut self,storage:&mut LinuxDescriptors<K>,log:Ghost<History>)
        requires log@.len() > 0, log@.last() is Word,
        ensures editor_returned(old(storage),final(storage),log@.len()),
            forall|reg:Registration| #[trigger] observations::registrations(log@).contains(reg)
                && old(storage).table().contains_key(reg.image.slot) ==>
                final(storage).table().contains_key(reg.image.slot)
                && final(storage).table()[reg.image.slot] == old(storage).table()[reg.image.slot];
}

type StageFile<K> = Scoped<<K as Kernel>::File>;
type EditResult<E> = Result<ControlFlow<(),Option<Vec<u8>>>,E>;

#[verifier::reject_recursive_types(E)]
struct Walker<D:Inputs<K>,K:Environment+Kernel,
    F:callback::Editor<Arc<StageFile<K>>,E,S>,E,S:Syntax<K>> {
    syntax:S,
    inputs: D,
    storage: LinuxDescriptors<K>,
    start: Ghost<(K,usize,F)>,
    steps: Ghost<Steps<K,F,E,S>>,
    files: Owners<Arc<StageFile<K>>>,
    history: callback::Calls<Arc<StageFile<K>>,E,F,S>,
    remaining: usize,
    rejection: Ghost<Option<Contextual<S::Issue>>>,
}

// The native step for each reply starts where its predecessor ended.
// Returning user grammar calls can change unrelated slots. The other cases
// retain only the observations needed to explain their own transition.
struct Start<K,F,S> { io:K,left:usize,editor:F,syntax:S,root:Words }

struct Point<K:Kernel,F> {
    editor: F,
    io: K,
    owners: Seq<Arc<StageFile<K>>>,
    left: usize,
}

enum Action<K:Environment+Kernel,E,S:Vocabulary> {
    // A logical snapshot. The executable word still borrows its frame.
    Group(Classified<'static,S::Word<'static>,S::Issue>),
    Grammar(Result<(),Contextual<S::Issue>>),
    Read(RegularInput<K>,ReadLog<K>,Loaded<Os<K>>),
    Edit(Seq<Arc<StageFile<K>>>,K,Seq<usize>,Result<Option<Vec<u8>>,replay::Failure<Cause<E,Os<K>,S::Issue>>>,Option<(K,Result<(),Contextual<S::Issue>>)>),
    Stage(K,(int,order::Frame,u8,bool),Seq<Vec<u8>>,Result<Vec<u8>,FileError<StageError<Os<K>>>>),
}

type Steps<K,F,E,S> = Seq<(Action<K,E,S>,Point<K,F>)>;

spec fn pending<K:Environment+Kernel,E,S:Vocabulary>(action:Action<K,E,S>) -> bool {
    action matches Action::Edit(_,_,_,Ok(Some(_)),None)
}

spec fn reviewed<K:Environment+Kernel,E,S:Vocabulary>(action:Action<K,E,S>,io:K,result:Result<(),Contextual<S::Issue>>) -> Action<K,E,S> {
    Action::Edit(action->Edit_0,action->Edit_1,action->Edit_2,action->Edit_3,Some((io,result)))
}

spec fn status<T,I>(r:Result<T,I>) -> Result<(),I> {
    match r { Ok(_) => Ok(()), Err(e) => Err(e) }
}

// Only a callback can request a stop. A primitive error retains that
// occurrence's own diagnostic. An unrepresentable rebase can be deferred.
spec fn halt<K:Environment+Kernel,E,S:Vocabulary>(action:Action<K,E,S>) -> Option<replay::Failure<Cause<E,Os<K>,S::Issue>>> {
    match action {
        Action::Group(r) => observed_failure(status(r),|e| Cause::Grammar(e)),
        Action::Grammar(r) => observed_failure(r,|e| Cause::Grammar(e)),
        Action::Read(_,_,r) => observed_failure(r,|e| Cause::Load(e)),
        Action::Stage(_,_,_,r) => observed_failure(r,|e| Cause::Stage(e)),
        Action::Edit(_,_,_,r,review) => match r {
            Err(stop) => Some(stop),
            Ok(_) => match review {
                Some((_,checked)) => observed_failure(checked,|e| Cause::Grammar(e)),
                None => None,
            },
        },
    }
}

spec fn advances<K:Environment+Kernel,E,S:Vocabulary>(action:Action<K,E,S>) -> bool {
    !pending(action) && halt(action) is None
}

spec fn at<K:Environment+Kernel,F,E,S:Vocabulary>(steps:Steps<K,F,E,S>,start:Start<K,F,S>,i:int) -> Point<K,F> {
    if i == 0 { Point { editor:start.editor, io:start.io, owners:Seq::empty(), left:start.left } }
    else { steps[i-1].1 }
}

spec fn classified_word<K:Environment+Kernel,F,E,S:Vocabulary>(steps:Steps<K,F,E,S>,i:int) -> Option<S::Word<'static>> {
    if 0<i<=steps.len() {
        match steps[i-1].0 {
            Action::Group(Ok((_,Group {kind:Kind::Word(word),..}))) => Some(word),
            _ => None,
        }
    } else {
        None
    }
}

spec fn held<K:native_commit::Observations>(log:History,io:&K) -> bool {
    replay::registered(observations::registrations(log),crate::response_stage::descriptor_table(io))
}

// Interpret a grammar reply against its original request. No later
// lookup or edited word participates in classification or scanning.
spec fn grouped<S:Classify>(syntax:&S,root:Words,log:History,at:Address,i:int,
    r:Classified<'_,S::Word<'_>,S::Issue>) -> bool {
    observations::source(log,root,at) matches Some(args) && 0<=i<args.len() && {
        let source = observations::origin(log,at);
        exists|answer:Answer<'_,S::Word<'_>,S::Issue>| #[trigger] syntax.grouping(args.skip(i),source,answer)
            && admitted(i,args.len(),source,answer,r)
    }
}

spec fn scanned<S:Fields>(syntax:&S,log:History,at:Address,i:int,cursor:int,answer:Result<Option<IncludeField>,S::Issue>) -> bool {
    crate::paths::operand(log,at,i) matches Some((input,sep)) && 0<=cursor<=input.len()
        && syntax.permits(FieldCall::Scan(input,sep,cursor as usize,answer))
}

spec fn grammar_reply<S:Fields>(syntax:&S,log:History,reply:Reply,out:Result<(),Contextual<S::Issue>>) -> bool {
    match reply {
        Reply::Field(at,i,cursor,Ok(r)) => out is Ok && scanned(syntax,log,at,i,cursor,Ok(r)),
        Reply::Field(at,i,cursor,Err(_)) => out matches Err((p,GrammarError::Field(e))) &&
            location(p)==observations::origin(log,at) && scanned(syntax,log,at,i,cursor,Err(e)),
        Reply::Encode(at,i,_,path,value) => crate::paths::operand(log,at,i) matches Some((_,sep)) && out is Ok
            && syntax.permits(FieldCall::Spell(path,sep,value)),
        _ => false,
    }
}

spec fn word_group(log:History,at:Address,i:int) -> bool {
    &&& log.len()>0
    &&& log.last() matches Reply::Group(address,key,Some((_,_,observations::Shape::Word))) && address==at && key==i
}

#[verifier::opaque]
spec fn completed_stage(
    log:History, occurrence:(int,order::Frame,u8,bool), at:Address, cwd:bool, words:Words,
) -> bool {
    let (entered,child,depth,replaying) = occurrence;
    let read = log[entered-1];
    let input = read->Read_2->Some_0;
    let width = input.prepared.len();
    &&& 0 < entered <= log.len()
    &&& order::frame_trace(child) == log.skip(entered)
    &&& order::frame_valid(child,at,width,depth as nat,cwd,replaying,0,order::ArgEnd::At(width as int))
    &&& replay::changed_child(read,child,at,input.source,words)
}

#[verifier::prophetic]
spec fn transition<K:Environment+Kernel,
    F:callback::Editor<Arc<StageFile<K>>,E,S>,E,S:Syntax<K>>(
    syntax:&S,root:Words,log:History,reply:Reply,before:Point<K,F>,action:Action<K,E,S>,after:Point<K,F>,
    selected:Option<S::Word<'static>>,
) -> bool {
    &&& native_commit::retains(&before.io,&after.io)
    &&& held(log,&before.io)
    &&& !(reply is Read) ==> before.left == after.left
    &&& !(reply is Word) ==> before.editor == after.editor
    &&& match action {
        Action::Group(r) => {
            &&& before.owners == after.owners
            &&& reply matches Reply::Group(addr,i,_) && grouped(syntax,root,log,addr,i,r) && reply==replay::group_reply(addr,i,r)
            &&& grammar_returned(&before.io,&after.io,before.owners,log,reply,S::gnu())
        },
        Action::Grammar(out) => before.owners == after.owners && grammar_reply(syntax,log,reply,out)
            && grammar_returned(&before.io,&after.io,before.owners,log,reply,S::gnu()),
        Action::Read(files,receipt,result) => reply matches Reply::Read(_,path,data) && {
            &&& crate::paths::follows(log,reply,S::relative())
            &&& files.origin() == (crate::native_task::HOST,before.io)
            &&& grammar_returned(&files.actor(),&after.io,before.owners,log,reply,S::gnu() || !receipt.decoded())
            &&& files.restored() && files.stream_bound() && before.owners == after.owners
            &&& received::<K,S>(syntax,files,path,before.left,after.left,receipt,load::projected(result),data)
            &&& match load::projected(result) {
                Ok(pair) => data matches Some(input) && pair == (input.source,input.prepared),
                Err(e) => data is None && ((!S::relative() || load::absolute_path(path)) ==> e.0 == path),
            }
        },
        Action::Edit(unused,mid,counts,r,review) => reply matches Reply::Word(addr,i,word) && {
            let released_at = match review { Some((io,_)) => io, None => after.io };
            &&& reply == replay::word_reply(addr,i,word.word,r)
            &&& word_group(log,addr,i)
            &&& selected matches Some(raw) && word.word==S::observed(&raw) &&
                callback::committed(before.editor,after.editor,raw,before.owners,after.owners,unused,r)
            &&& editor_returned(&LinuxDescriptors(before.io),&LinuxDescriptors(mid),log.len()+1)
            &&& held(log,&mid) && held(log,&after.io)
            &&& released(unused,(mid,released_at,counts))
            &&& command_drop::kept(after.owners,descriptor_table(&mid),descriptor_table(&released_at))
            &&& review matches Some((io,checked)) ==> {
                let full = log.push(reply);
                &&& replay::replacement(full) matches Some((origin,raw)) && verdict(syntax,origin,raw,checked) &&
                    validation(&io,&after.io,after.owners,full,S::gnu(),raw,checked is Ok)
                &&& native_commit::retains(&before.io,&io)
            }
            &&& if word.replacement is Some { unused.len()==0 && replay::prefix(before.owners,after.owners) }
                else { before.owners==after.owners }
        },
        Action::Stage(ready,occurrence,words,result) => {
            let path = log[occurrence.0-1]->Read_2->Some_0.source;
            &&& completed_stage(log,occurrence,reply.key().0,!S::relative(),word_bytes(words))
            &&& stored_file(syntax,&before.io,log,&LinuxDescriptors(ready),&LinuxDescriptors(after.io),before.owners,after.owners,path,words,result)
            &&& match result {
                Ok(name) => reply matches Reply::Stage(reg) &&
                    reg == observations::owned_stage(reg.address,occurrence.2 as nat,name@,word_bytes(words),after.owners.last()),
                Err(_) => reply is FailedStage,
            }
        },
    }
}

#[verifier::prophetic]
spec fn trace<K:Environment+Kernel,
    F:callback::Editor<Arc<StageFile<K>>,E,S>,E,S:Syntax<K>>(
    steps:Steps<K,F,E,S>, log:History, start:Start<K,F,S>, end:Point<K,F>,
) -> bool {
    &&& steps.len()==log.len() && at(steps,start,log.len() as int)==end
    &&& native_commit::retains(&start.io,&end.io)
    &&& forall|i:int| 0<=i<log.len() ==> {
        &&& transition::<K,F,E,S>(&start.syntax,start.root,log.take(i),#[trigger] log[i],at(steps,start,i),steps[i].0,steps[i].1,classified_word(steps,i))
        &&& native_commit::retains(&steps[i].1.io,&end.io)
        &&& i+1<log.len() ==> advances(steps[i].0)
    }
}

proof fn encoded_stages<K:Environment+Kernel,
    F:callback::Editor<Arc<StageFile<K>>,E,S>,E,S:Syntax<K>>(
    steps:Steps<K,F,E,S>, log:History, start:Start<K,F,S>, end:Point<K,F>,
)
    requires trace::<K,F,E,S>(steps,log,start,end),
    ensures observations::encoded_stages(log,S::encoding()),
{
    assert forall|i:int| 0 <= i < log.len() implies ((#[trigger] log[i]) matches Reply::Stage(reg) ==> {
        let image = reg.image;
        &&& image.slot >= 3
        &&& crate::staged::names_slot(image.path,image.slot)
        &&& (S::encoding())(image.words,image.bytes)
    }) by {
        if log[i] is Stage {
            let before = at(steps,start,i);
            let (action,after) = steps[i];
            let prefix = log.take(i);
            assert(transition::<K,F,E,S>(&start.syntax,start.root,prefix,log[i],before,action,after,classified_word(steps,i)));
            assert(action matches Action::Stage(_,_,_,Ok(_)));
        }
    }
}

// Rust I/O safety at a returning editor cut. A callback can retain
// siblings or propose the same file twice. It cannot reach a private
// registration through the word and its fresh proposal vector.
spec fn occupied<K:Kernel>(files:Seq<Arc<StageFile<K>>>,io:&K) -> bool {
    forall|i:int| 0<=i<files.len() ==> descriptor_table(io).contains_key((#[trigger] files[i]).slot())
}

spec fn isolated<K:Environment+Kernel,F,E,S:Vocabulary>(
    log:History,before:Point<K,F>,action:Action<K,E,S>,after:Point<K,F>,
) -> bool {
    action matches Action::Edit(_,mid,_,_,_) ==> {
        let appended=after.owners.skip(before.owners.len() as int);
        &&& occupied(after.owners,&mid)
        &&& forall|reg:Registration| #[trigger] observations::registrations(log).contains(reg) ==>
            !inheritance::captured(appended,reg.image.slot)
    }
}

// Every successful private stage contributes its fresh Arc exactly once.
// Later callback proposals and later stages leave that multiplicity alone.
proof fn private_prefix<K:Environment+Kernel,
    F:callback::Editor<Arc<StageFile<K>>,E,S>,E,S:Syntax<K>>(
    steps:Steps<K,F,E,S>,log:History,start:Start<K,F,S>,end:Point<K,F>,n:int,
)
    requires trace::<K,F,E,S>(steps,log,start,end), 0<=n<=log.len(),
        forall|i:int| 0<=i<n ==> isolated(log.take(i),at(steps,start,i),(#[trigger] steps[i]).0,steps[i].1),
    ensures occupied(at(steps,start,n).owners,&at(steps,start,n).io),
        forall|reg:Registration| #[trigger] observations::registrations(log.take(n)).contains(reg) ==>
            crate::native_arc::strong(at(steps,start,n).owners,reg.image.slot)==crate::native_arc::FIRST,
    decreases n,
{
    hide(grouped);
    hide(classified_word);
    hide(word_group);
    if n==0 {
        assert(log.take(0) =~= Seq::<Reply>::empty());
        return;
    }
    let i=n-1;
    private_prefix::<K,F,E,S>(steps,log,start,end,i);
    let prior=log.take(i);
    let before=at(steps,start,i);
    let after=steps[i].1;
    let action=steps[i].0;
    let reply=log[i];
    assert(transition::<K,F,E,S>(&start.syntax,start.root,prior,reply,before,action,after,classified_word(steps,i)));
    assert(isolated(prior,before,action,after));
    observations::append(prior,reply);
    assert(log.take(n) =~= prior.push(reply));
    if let Action::Read(files,_,_) = action {
        assert(descriptor_table(&before.io)==descriptor_table(&files.actor()));
        assert(occupied(before.owners,&files.actor()));
    }
    if let Action::Stage(ready,_,_,_) = action {
        assert(occupied(before.owners,&ready));
        assert(held(prior,&ready));
    }
    assert forall|j:int| 0<=j<after.owners.len() implies
        descriptor_table(&after.io).contains_key((#[trigger] after.owners[j]).slot()) by {
        if let Action::Stage(_,_,_,Ok(_)) = action {
            if j<before.owners.len() { assert(after.owners[j]==before.owners[j]); }
            else { assert(after.owners[j]==after.owners.last()); }
        } else if j<before.owners.len() { assert(descriptor_table(&before.io).contains_key(before.owners[j].slot())); }
    }
    assert forall|reg:Registration| #[trigger] observations::registrations(log.take(n)).contains(reg) implies
        crate::native_arc::strong(after.owners,reg.image.slot)==crate::native_arc::FIRST by {
        let slot=reg.image.slot;
        if let Reply::Stage(new)=reply {
            let owner=after.owners.last();
            let ready = action->Stage_0;
            if new==reg {
                assert(!descriptor_table(&ready).contains_key(slot));
                assert(!inheritance::captured(before.owners,slot));
                crate::native_arc::absent(before.owners,slot);
            } else {
                assert(observations::registrations(prior).contains(reg));
                assert(descriptor_table(&ready).contains_key(slot));
                assert(owner.slot()!=slot);
            }
            before.owners.lemma_filter_push(owner,crate::native_arc::at(slot));
        } else if action is Edit {
            let suffix=after.owners.skip(before.owners.len() as int);
            assert(observations::registrations(prior).contains(reg));
            crate::native_arc::absent(suffix,slot);
            crate::native_arc::occurrences(before.owners,suffix,slot);
            assert(after.owners =~= before.owners + suffix);
        }
    }
}

// An internal rejection can follow a successful primitive. Otherwise
// the result is fixed by the last action, even for nondeterministic syntax.
spec fn failure<K:Environment+Kernel,F,E,S:Vocabulary>(steps:Steps<K,F,E,S>,fault:replay::Failure<Cause<E,Os<K>,S::Issue>>) -> bool {
    match if steps.len()>0 { halt(steps.last().0) } else { None } {
        Some(observed) => fault == observed,
        None => fault matches replay::Failure::Error(Cause::Grammar((_,reason))) &&
            (reason is Depth || reason is InvalidPath || reason is InvalidRebase || reason is InvalidSpan),
    }
}

// On a failed walk the final observation identifies which file or word
// failed. No later callback, file lookup or stage can appear in this log.
spec fn stopped_at<E,O,S:Classify+Fields>(log:History,root:Words,fault:replay::Failure<Cause<E,O,S::Issue>>,syntax:&S) -> bool {
    let gnu = S::gnu();
    let relative = S::relative();
    match fault {
        replay::Failure::Stopped | replay::Failure::Error(Cause::Callback(_)) =>
            log.len() > 0 && (log.last() matches Reply::Word(_,_,word) && word.replacement is None),
        replay::Failure::Error(Cause::Load(e)) =>
            log.len() > 0 && (log.last() matches Reply::Read(_,path,None) && ((!relative || load::absolute_path(path)) ==> e.path@ == path)),
        replay::Failure::Error(Cause::Stage(e)) =>
            log.len() > 0 && (log.last() matches Reply::FailedStage(at) &&
                (observations::child_input(log,at) matches Some(input) && input.source == e.path@)),
        replay::Failure::Error(Cause::Grammar((path,GrammarError::Depth))) =>
            path matches Some(p) && (gnu ==> observations::pending_include(log,root,p@)) &&
                (crate::paths::request(log,relative) matches Some((_,target)) && target==p@),
        replay::Failure::Error(Cause::Grammar((path,reason))) if !gnu => match reason {
            GrammarError::InvalidGroup => log.len()>0 && (log.last() matches Reply::Group(at,i,None)
                && location(path)==observations::origin(log,at)
                && grouped(syntax,root,log.drop_last(),at,i,Err((path,reason)))),
            GrammarError::Group(_) => log.len()>0 && (log.last() matches Reply::Group(at,i,None) &&
                location(path)==observations::origin(log,at) && grouped(syntax,root,log.drop_last(),at,i,Err((path,reason)))),
            GrammarError::Field(e) => log.len()>0 && (log.last() matches Reply::Field(at,i,cursor,Err(_)) &&
                location(path)==observations::origin(log,at) && scanned(syntax,log.drop_last(),at,i,cursor,Err(e))),
            GrammarError::Replacement(e) => replay::replacement(log) matches Some((at,word)) && location(path)==at &&
                !word.contains(0) && syntax.permits(FieldCall::Check(word,Err(e))),
            GrammarError::Nul => replay::replacement(log) matches Some((at,word)) && location(path)==at && word.contains(0),
            GrammarError::InvalidSpan => replay::invalid_span(log,location(path)),
            GrammarError::InvalidPath => path is None && replay::invalid_stage_path(log),
            GrammarError::InvalidRebase => exists|at:Address| #[trigger] replay::invalid_frame(log,root,at) && observations::origin(log,at)==location(path),
            GrammarError::Depth => false,
        },
        replay::Failure::Error(Cause::Grammar((path,reason))) =>
            replay::replacement(log) matches Some((at,raw)) && location(path)==at &&
                if raw.contains(0) { reason is Nul } else {
                    observations::gnu_include(raw) && (reason matches GrammarError::Replacement(e) && syntax.permits(FieldCall::Check(raw,Err(e))))
                },
    }
}

impl<D:Inputs<K>,K:Environment+Kernel+ArcDrop,
     F:callback::Editor<Arc<StageFile<K>>,E,S>,E,S:Syntax<K>> Walker<D,K,F,E,S> {
    fn finish_scope(mut self) -> (r:(K,Owners<Arc<StageFile<K>>>))
        ensures S::gnu() ==> observations::gnu_profile(self.history@,self.history.root()),
            scope_end(&self.storage.0,&r.0,self.history@,self.files.0@), r.1==self.files,
    {
        self.history.certify();
        let ghost before=self.storage.0;
        self.inputs.after_syntax(&mut self.storage,self.syntax,&self.files,Ghost(self.history@));
        let ghost mid=self.storage.0;
        self.inputs.after_editor_drop(&mut self.storage,&self.files,self.history);
        proof {
            native_commit::retain(&before,&mid,&self.storage.0);
            assert(self.storage.0.slots_at(before.history().len() as int + 1)==native_commit::current_slots(&mid));
        }
        (self.storage.0,self.files)
    }

    spec fn origin(&self) -> Start<K,F,S> {
        Start { io:self.start@.0,left:self.start@.1,editor:self.start@.2,syntax:self.syntax,root:self.history.root() }
    }

    spec fn point(&self) -> Point<K,F> {
        Point { editor:self.history.editor(), io:self.storage.0, owners:self.files.0@, left:self.remaining }
    }

    // Only a structural rejection has no operation of its own in the log.
    spec fn fault(&self) -> Option<replay::Failure<Cause<E,Os<K>,S::Issue>>> {
        if let Some(reason) = self.rejection@ {
            Some(replay::Failure::Error(Cause::Grammar(reason)))
        } else if self.steps@.len()>0 { halt(self.steps@.last().0) } else { None }
    }

    spec fn settled(&self) -> bool {
        let log = self.history@;
        forall|i:int| 0<=i<log.len() ==> {
            let action = (#[trigger] self.steps@[i]).0;
            &&& !pending(action)
            &&& i+1<log.len() || self.fault() is None ==> advances(action)
        }
    }

    proof fn settlement(&self)
        requires self.progress().input_origin is Some, !self.progress().pending,
        ensures self.settled(),
    {
        hide(transition);
        let log = self.history@;
        assert forall|i:int| 0<=i<log.len() implies {
            let action = (#[trigger] self.steps@[i]).0;
            &&& !pending(action)
            &&& i+1<log.len() || self.fault() is None ==> advances(action)
        } by {
            if i+1<log.len() {
                assert(transition::<K,F,E,S>(&self.syntax,self.history.root(),log.take(i),log[i],
                    at(self.steps@,self.origin(),i),self.steps@[i].0,self.steps@[i].1,classified_word(self.steps@,i)));
            } else { assert(self.steps@[i]==self.steps@.last()); }
        }
    }

    proof fn complete_word(&self,before:&Self,word:Seq<u8>,checked:Result<(),Contextual<S::Issue>>)
        requires before.progress().input_origin is Some, before.progress().pending,
            self.origin()==before.origin(), self.history==before.history, self.remaining==before.remaining,
            self.files==before.files, replay::replacement(self.history@) matches Some((origin,raw)) && raw==word &&
                verdict(&self.syntax,origin,word,checked),
            validation(&before.storage.0,&self.storage.0,self.files.0@,self.history@,S::gnu(),word,checked is Ok),
            self.steps@==before.steps@.update(before.steps@.len()-1,
                (reviewed(before.steps@.last().0,before.storage.0,checked),self.point())),
        ensures trace::<K,F,E,S>(self.steps@,self.history@,self.origin(),self.point()), !self.progress().pending,
            checked is Ok ==> advances(self.steps@.last().0),
            held(self.history@,&self.storage.0),
    {
        let log = self.history@;
        let start = self.origin();
        let previous = before.steps@;
        let last = previous.len()-1;
        let entry = at(previous,start,last);
        assert(previous[last].1==before.point());
        assert(transition::<K,F,E,S>(&start.syntax,start.root,log.take(last),log[last],entry,previous[last].0,previous[last].1,classified_word(previous,last)));
        assert(log.take(last).push(log[last]) =~= log);
        observations::append(log.take(last),log[last]);
        assert(self.steps@.take(last) =~= previous.take(last));
        assert(held(log.take(last),&self.storage.0));
        native_commit::retain(&entry.io,&before.storage.0,&self.storage.0);
        self.last_step(before,log);
    }

    // An append and the completion of a pending word have the same
    // prefix law. Only the final transition needs fresh evidence.
    proof fn last_step(&self,before:&Self,log:History)
        requires before.progress().input_origin is Some, self.origin()==before.origin(),
            native_commit::retains(&before.storage.0,&self.storage.0),
            log.len()>0, self.steps@.len()==log.len(), self.steps@.last().1==self.point(),
            log.len()==before.history@.len() || (log.len()==before.history@.len()+1 && before.progress().ready()),
            before.history@.take(log.len()-1)==log.take(log.len()-1),
            before.steps@.take(log.len()-1)==self.steps@.take(log.len()-1),
            transition::<K,F,E,S>(&self.syntax,self.history.root(),log.take(log.len()-1),log.last(),
                at(before.steps@,before.origin(),log.len()-1),self.steps@.last().0,self.point(),classified_word(self.steps@,log.len()-1)),
        ensures trace::<K,F,E,S>(self.steps@,log,self.origin(),self.point()),
    {
        hide(transition);
        let old = before.history@;
        let steps = self.steps@;
        let start = self.origin();
        let last = log.len()-1;
        native_commit::retain(&start.io,&before.storage.0,&self.storage.0);
        assert forall|i:int| 0<=i<log.len() implies {
            &&& transition::<K,F,E,S>(&start.syntax,start.root,log.take(i),#[trigger] log[i],at(steps,start,i),steps[i].0,steps[i].1,classified_word(steps,i))
            &&& native_commit::retains(&steps[i].1.io,&self.storage.0)
            &&& i+1<log.len() ==> advances(steps[i].0)
        } by {
            if i>0 { assert(steps.take(last)[i-1]==before.steps@.take(last)[i-1]); }
            if i<last {
                assert(log.take(last)[i]==old.take(last)[i]);
                assert(steps.take(last)[i]==before.steps@.take(last)[i]);
                assert(log.take(i) =~= old.take(i)) by {
                    assert(log.take(i)=~=log.take(last).take(i));
                    assert(old.take(i)=~=old.take(last).take(i));
                }
                native_commit::retain(&steps[i].1.io,&before.storage.0,&self.storage.0);
            }
        }
    }

    proof fn align(&self,before:&Self,reply:Reply)
        requires self.origin()==before.origin(), before.progress().ready(),
            self.steps@ == before.steps@.push((self.steps@.last().0,self.point())),
            before.progress().input_origin is Some ==>
                transition::<K,F,E,S>(&self.syntax,self.history.root(),before.history@,reply,before.point(),self.steps@.last().0,self.point(),classified_word(self.steps@,before.steps@.len() as int)),
        ensures before.progress().input_origin is Some ==>
            trace::<K,F,E,S>(self.steps@,before.history@.push(reply),self.origin(),self.point()),
    {
        if before.progress().input_origin is Some {
            let n = before.history@.len() as int;
            let log = before.history@.push(reply);
            assert(self.steps@.take(n) =~= before.steps@);
            assert(log.take(n) =~= before.history@);
            assert(before.history@.take(n) =~= before.history@);
            assert(before.steps@.take(n) =~= before.steps@);
            self.last_step(before,log);
        }
    }
}

impl<'a,D:Inputs<K>,K:Environment+Kernel+ArcDrop,
     F:callback::Editor<Arc<StageFile<K>>,E,S>,E,S:Syntax<K>> replay::Traversal<Frame<'a>> for Walker<D,K,F,E,S> {
    type Error = replay::Failure<Cause<E,Os<K>,S::Issue>>;
    type File = StageFile<K>;
    type Native = K;
    type Origin = Start<K,F,S>;
    type Word<'w> = S::Word<'w>;

    closed spec fn history(&self) -> History { self.history@ }

    closed spec fn chosen(&self,frame:&Frame<'a>,index:usize,word:S::Word<'_>) -> bool {
        word_group(self.history@,frame.at@,index as int) &&
            classified_word(self.steps@,self.steps@.len() as int) == Some(word)
    }

    #[verifier::prophetic]
    closed spec fn delivered(&self,word:S::Word<'_>,after:&Self,r:Result<Option<Vec<u8>>,Self::Error>) -> bool {
        &&& after.steps@ == self.steps@.push((after.steps@.last().0,after.point()))
        &&& after.steps@.last().0 matches Action::Edit(unused,mid,counts,_,None) && {
            &&& callback::committed(self.history.editor(),after.history.editor(),word,self.files.0@,after.files.0@,unused,r)
            &&& editor_returned(&self.storage,&LinuxDescriptors(mid),after.history@.len())
            &&& released(unused,(mid,after.storage.0,counts))
        }
    }
    closed spec fn staged(&self,child:&Frame<'a>,after:&Self,r:Result<Vec<u8>,Self::Error>) -> bool {
        let ready = after.steps@.last().0->Stage_0;
        let stored = |reply| stored_file(&self.syntax,&self.storage.0,self.history@,&LinuxDescriptors(ready),&after.storage,self.files.0@,after.files.0@,
                spelling_vec(child.source)->Some_0,child.args.words(),reply);
        match r {
            Ok(path) => stored(Ok(path)),
            Err(replay::Failure::Error(Cause::Stage(e))) => stored(Err(e)),
            _ => false,
        }
    }
    #[verifier::prophetic]
    closed spec fn progress(&self) -> replay::Progress<Self::Error,Self::File,Self::Native,Self::Origin> {
        replay::Progress { history: self.history@, root_words: self.history.root(), bytes_left: self.remaining, owners: self.files.0@,
            pending:self.steps@.len()>0 && pending(self.steps@.last().0),
            storage: self.storage.0, input_origin: if held(self.history@,&self.storage.0)
                && (self.fault() is None ==> callback::admitted::<Arc<StageFile<K>>,E,S,F>(self.history.editor()))
                && model::backed(observations::registrations(self.history@),self.files.0@)
                && trace::<K,F,E,S>(self.steps@,self.history@,self.origin(),self.point()) { Some(self.origin()) } else { None },
            fault: self.fault(), fault_at: |log,root,fault| stopped_at(log,root,fault,&self.syntax) && failure(self.steps@,fault) }
    }
    closed spec fn file_relative() -> bool { S::relative() }
    closed spec fn gnu() -> bool { S::gnu() }
    closed spec fn source_path(frame:&Frame<'a>) -> Option<Seq<u8>> { spelling_vec(frame.source) }
    closed spec fn observe(word:&S::Word<'_>) -> Words { S::observed(word) }
    closed spec fn argv(frame:&Frame<'a>) -> Words { word_bytes(frame.args.words()) }
    closed spec fn address(frame:&Frame<'a>) -> Address { frame.at@ }
    closed spec fn input(frame:&Frame<'a>) -> Option<load::Input> { frame.input@ }
    closed spec fn base_path(frame:&Frame<'a>) -> Option<Seq<u8>> {
        crate::paths::directory(S::relative(),spelling_vec(frame.source))
    }
    closed spec fn replay_mode(frame:&Frame<'a>) -> bool { frame.replay }
    closed spec fn encoding() -> spec_fn(Words,Seq<u8>)->bool { S::encoding() }
    closed spec fn ordinary(word:Seq<u8>) -> bool { S::ordinary(word) }

    fn len(&self,frame:&Frame<'a>) -> usize { frame.args.as_slice().len() }

    fn group<'w>(&mut self,frame:&'w Frame<'a>,index:usize) -> (r:Result<(usize,Group<'w,S::Word<'w>>),Self::Error>) {
        let mut history = Ghost(self.history@);
        let mut receipt = Ghost(None);
        let classified = classify(&self.syntax,frame,index,Ghost(self.history.root()),&mut history,&mut receipt);
        proof {
            let args = observations::source(self.history@,self.history.root(),frame.at@)->Some_0;
            assert(args.skip(index as int).len()==frame.args.words().len()-index);
            assert(grouped(&self.syntax,self.history.root(),self.history@,frame.at@,index as int,classified));
            assert(history@.drop_last() =~= self.history@);
        }
        let r = match classified {
            Ok(value) => Ok(value),
            Err(e) => Err(e.into()),
        };
        let ghost reply = history@.last();
        self.inputs.after_grammar(&mut self.storage,&self.syntax,&self.files,history,Ghost(true));
        self.steps = Ghost(self.steps@.push((Action::Group(classified),self.point())));
        proof {
            observations::preserve_source(self.history@,self.history@.push(reply),self.history.root(),frame.at@);
            observations::append(self.history@,reply);
            self.align(old(self),reply);
        }
        self.history.record(Ghost(reply));
        r
    }

    fn apply(&mut self,frame:&Frame<'a>,index:usize,word:S::Word<'_>) -> (r:Result<Option<Vec<u8>>,Self::Error>) {
        let (r,unused) = callback::apply(&mut self.files,word,&mut self.history,frame.at,index);
        self.inputs.after_editor(&mut self.storage,Ghost(self.history@));
        let ghost mid = self.storage;
        let ghost rest = unused.0@;
        let priors = drop_inputs(&mut self.storage.0,unused,&mut self.files.0);
        self.steps = Ghost(self.steps@.push((Action::Edit(rest,mid.0,priors@,r,None),self.point())));
        let ghost history = self.history@;
        let ghost reply: Reply = replay::word_reply(frame.at@,index as int,S::observed(&word),r);
        proof {
            native_commit::retain(&old(self).storage.0,&mid.0,&self.storage.0);
            assert(history == old(self).history@.push(reply));
            observations::append(old(self).history@,reply);
            assert(observations::effects(history) == observations::effects(old(self).history@)+seq![reply.effect()->Some_0]);
            assert(replay::prefix(old(self).files.0@,self.files.0@)) by {
                if r matches Ok(Some(_)) {
                    assert forall|i:int| 0 <= i < old(self).files.0@.len() implies old(self).files.0@[i] == #[trigger] self.files.0@[i] by {};
                }
            }
            let regs = old(self).progress().registrations();
            if model::backed(regs,old(self).files.0@) {
                model::keep_owners(regs,old(self).files.0@,self.files.0@);
                if old(self).progress().holds_stages() {
                    keep_registered(regs,self.files.0@,mid.table(),self.storage.table());
                }
            }
            assert(callback::committed(old(self).history.editor(),self.history.editor(),word,
                old(self).files.0@,self.files.0@,rest,r));
            self.align(old(self),reply);
        }
        r
    }

    fn validate(&mut self, frame:&Frame<'a>,word:&[u8]) -> (r:Result<(),Self::Error>) {
        hide(transition); hide(advances);
        let source = source_bytes(&frame.source);
        let checked = validate(&mut Request::new(&self.syntax),source,word);
        self.inputs.after_validation(&mut self.storage,&self.syntax,&self.files,Ghost(self.history@),word,&checked);
        proof {
            let i = self.steps@.len()-1;
            let action = reviewed(self.steps@[i].0,old(self).storage.0,checked);
            self.steps = Ghost(self.steps@.update(i,(action,self.point())));
            self.complete_word(old(self),word@,checked);
        }
        match checked { Ok(()) => Ok(()), Err(e) => Err(e.into()) }
    }

    fn replace(&self,frame:&mut Frame<'a>,index:usize,word:Vec<u8>) {
        frame.args.replace(index,word);
    }

    fn base<'w>(frame:&'w Frame<'a>) -> Option<&'w [u8]> {
        let relative = S::file_relative();
        base(source_bytes(&frame.source),relative)
    }

    fn replaying(&self,frame:&Frame<'a>) -> bool { frame.replay }

    fn load(&mut self,parent:&Frame<'a>,group:usize,start:usize,path:&[u8]) -> (r:Result<Frame<'a>,Self::Error>) {
        let (files,os) = self.inputs.observe(Ghost(self.storage.0));
        files.swap_actor(&mut self.storage.0);
        let at = Ghost(parent.at@.push((group as int,start as int)));
        let mut history = Ghost(self.history@);
        let mut observed = Ghost(Seq::empty());
        let (loaded,after) = read(files,os,&self.syntax,path,&mut self.remaining,at,&mut history,&mut observed);
        let ghost log = ReadLog { events:observed@,before:os,after };
        let ghost end = *files;
        files.swap_actor(&mut self.storage.0);
        assert(history@.drop_last() =~= self.history@);
        self.inputs.after_grammar(&mut self.storage,&self.syntax,&self.files,history,Ghost(log.decoded()));
        proof { native_commit::retain(&old(self).storage.0,&end.actor(),&self.storage.0); }
        self.steps = Ghost(self.steps@.push((Action::Read(end,log,loaded),self.point())));
        let ghost reply = history@.last();
        proof {
            reveal(crate::paths::follows);
            assert(history@ == old(self).history@.push(reply));
            assert(reply.effect() == Some(crate::model::Event::Read(at@,path@)));
            observations::append(old(self).history@,reply);
            assert(observations::effects(history@) == observations::effects(old(self).history@)+seq![reply.effect()->Some_0]);
            self.align(old(self),reply);
        }
        self.history.record(Ghost(reply));
        match loaded {
            Ok((source,args)) => {
                let ghost input = reply->Read_2;
                Ok(Frame { args:Args::Owned(args), source:Some(source), at, input:Ghost(input), replay:parent.replay })
            },
            Err(e) => Err(e.into()),
        }
    }

    #[verifier::spinoff_prover]
    fn stage(&mut self,child:Frame<'a>,depth:u8,Ghost(entered):Ghost<(int,order::Frame)>) -> (r:Result<Vec<u8>,Self::Error>) {
        let mut ready = Ghost(self.storage.0);
        let staged = stage_file(&self.syntax,&mut self.storage,&mut self.files,child.source,child.args.as_slice(),
            &mut self.inputs,Ghost(self.history@),&mut ready);
        proof { native_commit::retain(&old(self).storage.0,&ready@,&self.storage.0); }
        let ghost raw = staged;
        let ghost action = Action::Stage(ready@,(entered.0,entered.1,depth,child.replay),child.args.words(),raw);
        self.steps = Ghost(self.steps@.push((action,self.point())));
        let ghost reply = match raw {
            Ok(path) => Reply::Stage(observations::owned_stage(child.at@,depth as nat,path@,word_bytes(child.args.words()),self.files.0@.last())),
            Err(_) => Reply::FailedStage(child.at@),
        };
        proof {
            observations::append(self.history@,reply);
            let regs = old(self).progress().registrations();
            if let Reply::Stage(reg) = reply {
                if model::backed(regs,old(self).files.0@) {
                    model::register_owner(regs,old(self).files.0@,reg,self.files.0@.last());
                }
            }
            reveal(completed_stage);
            reveal(replay::changed_child);
            self.align(old(self),reply);
            observations::lookup_observed(self.history@,entered.0-1);
            observations::lookup_prefix(self.history@,self.history@.push(reply),(child.at@,observations::Site::Read));
        }
        self.history.record(Ghost(reply));
        match staged { Ok(path) => Ok(path), Err(e) => Err(e.into()) }
    }

    fn next_file(&mut self,frame:&Frame<'a>,group:usize,input:&[u8],separator:Option<u8>,cursor:usize) -> (r:Result<Option<IncludeField>,Self::Error>) {
        let mut history = Ghost(self.history@);
        let mut query = Request::new(&self.syntax);
        let field = next_file(&mut query,source_bytes(&frame.source),input,separator,cursor,frame.at,group,&mut history);
        proof {
            let answer = query.call@->Some_0->Scan_3;
            assert(scanned(&self.syntax,self.history@,frame.at@,group as int,cursor as int,answer));
            assert(history@.drop_last() =~= self.history@);
        }
        let ghost reply = history@.last();
        self.inputs.after_grammar(&mut self.storage,&self.syntax,&self.files,history,Ghost(true));
        self.steps = Ghost(self.steps@.push((Action::Grammar(status(field)),self.point())));
        proof {
            observations::preserve_source(self.history@,self.history@.push(reply),self.history.root(),frame.at@);
            observations::append(self.history@,reply);
            self.align(old(self),reply);
        }
        self.history.record(Ghost(reply));
        proof {
            assert(reply.effect() == Some(crate::model::Event::NextField(frame.at@,group as int,cursor as int)));
            assert(observations::effects(self.history@) == observations::effects(old(self).history@) + seq![reply.effect()->Some_0]);
        }
        match field { Ok(f) => Ok(f), Err(e) => Err(e.into()) }
    }

    fn encode_file(&mut self,frame:&Frame<'a>,group:usize,start:usize,path:Vec<u8>,separator:Option<u8>) -> (r:Option<Vec<u8>>) {
        let mut history = Ghost(self.history@);
        let r = encode_file(&mut Request::new(&self.syntax),path,separator,frame.at,group,start,&mut history);
        assert(history@.drop_last() =~= self.history@);
        let ghost reply = history@.last();
        self.inputs.after_grammar(&mut self.storage,&self.syntax,&self.files,history,Ghost(true));
        self.steps = Ghost(self.steps@.push((Action::Grammar(Ok(())),self.point())));
        proof {
            observations::append(self.history@,reply);
            self.align(old(self),reply);
        }
        self.history.record(Ghost(reply));
        r
    }

    fn reject(&mut self,reason:replay::Rejection<'_,Frame<'a>>) -> (r:Self::Error) {
        use replay::Rejection::*;
        let source = match reason {
            Depth(path) => reject(Depth(path)),
            InvalidPath => reject(InvalidPath),
            InvalidFrame(frame) => reject(InvalidFrame(&source_bytes(&frame.source))),
            InvalidSpan(frame) => reject(InvalidSpan(&source_bytes(&frame.source))),
        };
        proof {
            if let InvalidFrame(frame) = reason {
                assert(replay::invalid_frame(self.history@,self.history.root(),frame.at@));
            }
        }
        self.rejection = Ghost(Some(source));
        source.into()
    }
}

// The terminal receipt starts after destruction of the caller's editor.
fn drop_inputs<K:ArcDrop,F:OpenFile>(io:&mut K,files:Owners<Arc<F>>,live:&mut Vec<Arc<F>>) -> (counts:Ghost<Seq<usize>>)
    ensures *final(live)==*old(live), command_drop::kept(old(live)@,descriptor_table(old(io)),descriptor_table(final(io))),
        command_drop::retired(files.0@,counts@,descriptor_table(old(io)),descriptor_table(final(io))),
        command_drop::decrements(old(io),final(io),files.0@,counts@), command_drop::includes_pending(files.0@,counts@),
    no_unwind
{
    proof { io.descriptor_cut(); }
    let counts = release_arcs(io, files.0.as_slice(), live);
    proof { io.descriptor_cut(); }
    counts
}

type WalkEnd<K> = (K,K,Seq<usize>);

impl<'a,D:Inputs<K>,K:Environment+Kernel+ArcDrop,
     F:callback::Editor<Arc<StageFile<K>>,E,S>,E,S:Syntax<K>> replay::Session<Frame<'a>,Cause<E,Os<K>,S::Issue>> for Walker<D,K,F,E,S> {
    fn into_argv(frame:Frame<'a>) -> Vec<Vec<u8>> { frame.args.into_owned() }
    closed spec fn certified(&self) -> bool { S::gnu() ==> observations::gnu_profile(self.history@,self.history.root()) }
    type End = WalkEnd<K>;

    closed spec fn finished(&self,keep:bool,end:Self::End) -> bool {
        let owners = self.files.0@;
        &&& scope_end(&self.storage.0,&end.0,self.history@,owners)
        &&& if keep { end.0 == end.1 && end.2.len() == 0 } else { released(owners,end) }
    }

    fn discard(self,end:&mut Ghost<Self::End>) {
        let (mut io,files) = self.finish_scope();
        let ghost start = io;
        let priors = drop_inputs(&mut io,files,&mut Vec::new());
        *end = Ghost((start,io,priors@));
    }

    fn into_files(self,end:&mut Ghost<Self::End>) -> Owners<Arc<Self::File>> {
        let (io,files) = self.finish_scope();
        *end = Ghost((io,io,Seq::empty()));
        files
    }
}
// A visit reports only whether traversal stopped. A rewrite projects a
// stop and a completed unchanged walk to the same public None.
enum Report<F,E> {
    Visit(Result<(),E>),
    Until(Result<ControlFlow<()>,E>),
    Edit(Result<Option<Prepared<F>>,E>),
}

spec fn reported<F,E>(route:callback::Route,output:Outcome<F,E>,r:Report<F,E>) -> bool {
    match route {
        callback::Route::Visit => r == Report::Visit(match output { Ok(_) => Ok(()), Err(e) => Err(e) }),
        callback::Route::VisitUntil => r == Report::Until(match output {
            Ok(ControlFlow::Break(())) => Ok(ControlFlow::Break(())),
            Ok(ControlFlow::Continue(_)) => Ok(ControlFlow::Continue(())),
            Err(e) => Err(e),
        }),
        _ => r matches Report::Edit(result) && replay::rewrite_report(output,result),
    }
}

// A valid raw span is nonempty. A custom field may decode it to zero
// bytes. A nonempty parent directory still supplies a nonempty request.
#[verifier::opaque]
spec fn field_path(log:History,path:Seq<u8>) -> bool {
    log.len()>0 && (log.last() matches Reply::Field(parent,_,_,Ok(Some(field))) && {
        let base=crate::paths::directory(true,observations::origin(log,parent));
        &&& (path.len()==0)==((field.decoded matches Some(name) && name.len()==0)
            && !(base matches Some(dir) && dir.len()>0))
        &&& base matches Some(dir) ==> (load::absolute_path(dir) ==> load::absolute_path(path))
    })
}

proof fn from_field(log:History,r:Reply)
    requires crate::paths::follows(log,r,true), r is Read,
    ensures field_path(log,r->Read_1),
{
    reveal(crate::paths::follows);
    reveal(field_path);
}

#[verifier::spinoff_prover]
proof fn resolution<'a,D:Inputs<K>,K:Environment+Kernel+ArcDrop,
    S:Syntax<K>+Vocabulary<Issue=Os<K>>,F:callback::Editor<Arc<StageFile<K>>,Os<K>,S>>(
    frame:&Frame<'a>,depth:nat,before:Walker<D,K,F,Os<K>,S>,after:Walker<D,K,F,Os<K>,S>,
    tree:order::Frame,
    output:Outcome<StageFile<K>,Diagnostic<Os<K>>>,route:callback::Route,
    report:Report<StageFile<K>,Diagnostic<Os<K>>>,i:int,
)
    requires replay::returned(frame,depth,before,after,tree,output), reported(route,output,report),
    ensures ({
        let steps=after.steps@;
        let log=after.history@;
        let failure=match report {
            Report::Visit(Err(e)) | Report::Until(Err(e)) | Report::Edit(Err(e)) => Some(e),
            _ => None,
        };
        &&& S::relative() && 0<=i<log.len() && log[i] is Read ==> {
            let path=log[i]->Read_1;
            &&& field_path(log.take(i),path)
            &&& path.len()==0 ==> i+1==log.len() && (failure matches Some(Diagnostic::Load(f))
                && f.path@==path && f.source is Resolve)
        }
        &&& failure matches Some(cause) ==> (cause matches
            Diagnostic::Load(FileError {path,source:load::LoadError::Resolve(e)}) ==> {
            let prior=at(steps,after.origin(),steps.len()-1);
            &&& S::relative() && !load::absolute_path(path@)
            &&& log.len()>0 && (log.last() matches Reply::Read(_,name,None) && name==path@)
            &&& cause.original()==Some(&e) && cause.filename()==Some(path@) && cause.classification()==e.category()
            &&& after.point()==prior
            &&& steps.last().0 matches Action::Read(files,receipt,Err(failed)) && cause==Diagnostic::Load(failed) &&
                files.events().len()==0 && files.actor()==prior.io && receipt.captured() && receipt.events.len()==1 &&
                (receipt.events[0] matches load::Event::Absolute(name,Err(issue),samples) && name==path@ && issue==e &&
                    if path.len()==0 {
                        receipt.before==receipt.after && samples.len()==0 && empty_source::<K>(e)
                    } else {
                        samples.len()==1 && (samples[0] matches Err(n) && e==K::os_error(n)
                            && e.raw_errno()==Some(n))
                    })
        })
    }),
{
    // A resolution failure precedes file reads and GNU decoding.
    hide(read_budget::read_result);
    hide(gnu_event);
    hide(literal);
    hide(crate::paths::request);
    let steps=after.steps@;
    let log=after.history@;
    if S::relative() && 0<=i<log.len() && log[i] is Read {
        from_field(log.take(i),log[i]);
        if log[i]->Read_1.len()==0 {
            assert(!advances(steps[i].0));
            assert(steps.last()==steps[i]);
        }
    }
    if let Err(Diagnostic::Load(FileError {source:load::LoadError::Resolve(_),..}))=output {
        let j=steps.len()-1;
        assert(transition::<K,F,Os<K>,S>(&after.syntax,after.history.root(),log.take(j),log[j],
            at(steps,after.origin(),j),steps[j].0,steps[j].1,classified_word(steps,j)));
    }
}

// A returned file error identifies the last attempt. Earlier includes
// can spend bytes and the encoder can change the descriptor table.
proof fn file_refusal<'a,D:Inputs<K>,K:Environment+Kernel+ArcDrop,
    F:callback::Editor<Arc<StageFile<K>>,E,S>,E,S:Syntax<K>>(
    frame:&Frame<'a>,depth:nat,before:Walker<D,K,F,E,S>,after:Walker<D,K,F,E,S>,
    tree:order::Frame,
    output:Outcome<StageFile<K>,Cause<E,Os<K>,S::Issue>>,route:callback::Route,
    report:Report<StageFile<K>,Cause<E,Os<K>,S::Issue>>,cause:Cause<E,Os<K>,S::Issue>,
)
    requires replay::returned(frame,depth,before,after,tree,output), reported(route,output,report),
        report==Report::Visit(Err(cause)) || report==Report::Until(Err(cause)) || report==Report::Edit(Err(cause)),
    ensures ({
        let steps=after.steps@;
        let prior=at(steps,after.origin(),steps.len()-1);
        let unspent=steps.len()>0 && after.remaining==prior.left
            && after.point().owners==prior.owners && after.point().editor==prior.editor;
        match cause {
            Cause::Load(FileError {path,source:load::LoadError::Read(e)}) => steps.last().0 matches Action::Read(files,receipt,Err(failed))
                && unspent && !receipt.decoded() && failed.path==path && failed.source==load::LoadError::Read(e)
                && files.origin()==(crate::native_task::HOST,prior.io)
                && files.restored() && files.stream_bound() && files.failure(path@,e),
            Cause::Stage(issue) => steps.last().0 matches Action::Stage(ready,(entered,_,_,_),words,Err(failed))
                && unspent && failed==issue && after.history@.drop_last()[entered-1]->Read_2->Some_0.source==issue.path@
                && descriptor_table(&ready)==descriptor_table(&after.point().io)
                && match issue.source {
                    StageError::Word(i) => ready==after.point().io && i<words.len()
                        && accepted_words(&after.syntax,words,i as int) && after.syntax.accepts(words[i as int]@,false),
                    StageError::Store(e) => exists|name:&[u8],bytes:Seq<u8>|
                        #[trigger] staged::store_error(&LinuxDescriptors(ready),&LinuxDescriptors(after.point().io),name,Some(bytes),e)
                        && name@==S::label() && (S::encoding())(word_bytes(words),bytes)
                        && image_returned(&prior.io,&ready,prior.owners,after.history@.drop_last(),S::gnu(),words.len(),Some(bytes)),
                },
            _ => true,
        }
    }),
{
    if cause is Stage || (cause matches Cause::Load(FileError {source:load::LoadError::Read(_),..})) {
        let steps=after.steps@;
        let log=after.history@;
        let i=steps.len()-1;
        let prior=at(steps,after.origin(),i);
        assert(log.take(i) =~= log.drop_last());
        assert(transition::<K,F,E,S>(&after.syntax,after.history.root(),log.take(i),log[i],
            prior,steps[i].0,steps[i].1,classified_word(steps,i)));
        if let Cause::Load(FileError {path,source:load::LoadError::Read(e)})=cause {
            let files=steps[i].0->Read_0;
            assert(read_budget::read_result::<RegularInput<K>>(files.events(),path@,prior.left,after.remaining,Err(e)));
            files.finish(path@,prior.left,after.remaining,Err(e));
        }
    }
}

// Public callback and syntax failures already carry io::Error. Exercise
// all five public observations on the actual cause returned by the session.
fn diagnose<'a,D:Inputs<K>,K:Environment+Kernel+ArcDrop,
    S:Syntax<K>+Vocabulary<Issue=Os<K>>,F:callback::Editor<Arc<StageFile<K>>,Os<K>,S>>(
    Ghost(frame):Ghost<&Frame<'a>>,Ghost(depth):Ghost<nat>,
    Ghost(before):Ghost<Walker<D,K,F,Os<K>,S>>,Ghost(after):Ghost<Walker<D,K,F,Os<K>,S>>,
    Ghost(tree):Ghost<order::Frame>,
    Ghost(output):Ghost<Outcome<StageFile<K>,Diagnostic<Os<K>>>>,Ghost(route):Ghost<callback::Route>,
    report:Report<StageFile<K>,Diagnostic<Os<K>>>,
) -> (r:Option<Os<K>>)
    requires replay::returned(frame,depth,before,after,tree,output), reported(route,output,report),
    ensures match output {
        Err(cause) => {
            let fault=replay::Failure::Error(cause);
            &&& after.fault()==Some(fault) && failure(after.steps@,fault)
            &&& stopped_at(after.history@,after.history.root(),fault,&after.syntax)
            &&& r matches Some(io) && io.payload()==Some(cause) && io.read_payload() is None
                && io.category()==cause.classification() && io.raw_errno() is None
        },
        Ok(_) => r is None,
    },
{
    let cause=match report {
        Report::Visit(Err(e)) | Report::Until(Err(e)) | Report::Edit(Err(e)) => e,
        _ => return None,
    };
    let original=cause.io_error();
    let source=cause.source();
    let path=cause.path();
    let kind=cause.kind();
    assert(output==Err(cause) && source==original && source==cause.original());
    assert(spelling(path)==cause.filename());
    let io=cause.into_io_error();
    assert(io.category()==kind && io.payload()==Some(cause));
    Some(io)
}

// All four entry routes expose the original reason. A NUL fails before
// calling the validator and therefore cannot acquire its message.
proof fn gnu_rejection<'a,D:Inputs<K>,K:Environment+Kernel+ArcDrop,
    F:callback::Editor<Arc<StageFile<K>>,E,Gnu<K>>,E>(
    frame:&Frame<'a>,depth:nat,before:Walker<D,K,F,E,Gnu<K>>,after:Walker<D,K,F,E,Gnu<K>>,
    tree:order::Frame,
    output:Outcome<StageFile<K>,Cause<E,Os<K>,Os<K>>>,route:callback::Route,
    report:Report<StageFile<K>,Cause<E,Os<K>,Os<K>>>,cause:Cause<E,Os<K>,Os<K>>,
)
    requires replay::returned(frame,depth,before,after,tree,output), reported(route,output,report),
        report==Report::Visit(Err(cause)) || report==Report::Until(Err(cause)) || report==Report::Edit(Err(cause)),
    ensures match cause {
        Cause::Load(FileError { source:load::LoadError::Decode(e),.. }) => invalid(e,Rejection::Quoting),
        Cause::Grammar((_,GrammarError::Replacement(e))) => invalid(e,Rejection::Replacement),
        _ => true,
    },
{
    if let Cause::Load(FileError { source:load::LoadError::Decode(e),.. }) = cause {
        let steps=after.steps@;
        let log=after.history@;
        let i=steps.len()-1;
        assert(transition::<K,F,E,Gnu<K>>(&after.syntax,after.history.root(),log.take(i),log[i],
            at(steps,after.origin(),i),steps[i].0,steps[i].1,classified_word(steps,i)));
        if let Action::Read(_,receipt,_) = steps[i].0 {
            assert(gnu_event::<K>(receipt.events[0]));
        }
    }
}

proof fn no_owners<K:Environment+Kernel,
    F:callback::Editor<Arc<StageFile<K>>,E,S>,E,S:Syntax<K>>(
    steps:Steps<K,F,E,S>,log:History,start:Start<K,F,S>,end:Point<K,F>,i:int,
)
    requires trace::<K,F,E,S>(steps,log,start,end), !F::route().rewrites(),
        forall|j:int| 0<=j<log.len() ==> !(#[trigger] log[j] is Stage) && !(log[j] is FailedStage),
        0<=i<=log.len(),
    ensures at(steps,start,i).owners.len()==0,
    decreases i,
{
    if i>0 {
        no_owners::<K,F,E,S>(steps,log,start,end,i-1);
        assert(transition::<K,F,E,S>(&start.syntax,start.root,log.take(i-1),log[i-1],at(steps,start,i-1),steps[i-1].0,steps[i-1].1,classified_word(steps,i-1)));
    }
}

// Instantiate on the receipt returned by entry. The editor can keep
// siblings of its own proposals. Only successful internal stages qualify.
// A raw count above local multiplicity needs another strong reference
// (including a leak). No upper bound is assumed for any allocation.
proof fn registered_delivery<D:Inputs<K>,K:Environment+Kernel+ArcDrop,
    F:callback::Editor<Arc<StageFile<K>>,E,S>,E,S:Syntax<K>>(
    walk:Walker<D,K,F,E,S>,end:WalkEnd<K>,keep:bool,start:Start<K,F,S>,reg:Registration,
) -> (j:int)
    requires trace::<K,F,E,S>(walk.steps@,walk.history@,start,walk.point()),
        walk.progress().holds_stages(), walk.finished(keep,end),
        observations::registrations(walk.history@).contains(reg),
        forall|i:int| 0<=i<walk.history@.len() ==> isolated(
            walk.history@.take(i),at(walk.steps@,start,i),(#[trigger] walk.steps@[i]).0,walk.steps@[i].1),
    ensures {
        let files=walk.files.0@;
        let slot=reg.image.slot;
        let local=crate::native_arc::strong(files,slot);
        &&& local==1 && 0<=j<files.len() && model::backs(files[j],reg.image)
        &&& if keep { end.2.len()==0 && held(walk.history@,&end.1) }
            else {
                let index=end.0.history().len()+command_drop::extent(end.2.take(j));
                &&& command_drop::sampled(&end.1,index,files[j],end.2[j])
                &&& if end.2[j]>local {
                    descriptor_table(&end.1).contains_key(slot)
                        && descriptor_table(&end.1)[slot]==descriptor_table(&end.0)[slot]
                } else {
                    end.2[j]==crate::native_arc::FIRST && !descriptor_table(&end.1).contains_key(slot)
                        && command_drop::attempted(&end.1,(index+1) as nat,(end.1.history().len()-index-2) as nat,slot)
                }
            }
    },
{
    let log=walk.history@;
    private_prefix::<K,F,E,S>(walk.steps@,log,start,walk.point(),log.len() as int);
    assert(log.take(log.len() as int) =~= log);
    let files=walk.files.0@;
    assert(held(log,&end.0));
    assert(model::has_owner(files,reg));
    let i=choose|i:int| 0<=i<files.len() && #[trigger] model::backs(files[i],reg.image);
    if keep { return i; }
    let j=registration_lifetime(files,end,reg);
    let by_slot=crate::native_arc::at::<StageFile<K>>(reg.image.slot);
    files.lemma_filter_contains(by_slot,i);
    files.lemma_filter_contains(by_slot,j);
    assert(files.filter(by_slot).len()==1);
    assert(files[i]==files[j]);
    j
}

// Lifting a visitor cannot create a replacement. Any staging attempt
// would need an earlier replacement, including attempts that fail.
proof fn visit_effects<K:Environment+Kernel,
    F:callback::Editor<Arc<StageFile<K>>,E,S>,E,S:Syntax<K>>(
    steps:Steps<K,F,E,S>,log:History,start:Start<K,F,S>,end:Point<K,F>,
)
    requires trace::<K,F,E,S>(steps,log,start,end), !F::route().rewrites(),
    ensures !observations::edited(log),
        forall|i:int| 0<=i<log.len() ==> !(#[trigger] log[i] is Stage) && !(log[i] is FailedStage),
        end.owners.len()==0,
{
    if observations::edited(log) {
        let i = choose|i:int| 0<=i<log.len() && observations::replacement(#[trigger] log[i]);
        assert(steps[i].0 is Edit);
    }
    assert forall|i:int| 0<=i<log.len() implies !(#[trigger] log[i] is Stage) && !(log[i] is FailedStage) by {
        if log[i] is Stage || log[i] is FailedStage {
            let before = log.take(i);
            let action = steps[i].0;
            assert(transition::<K,F,E,S>(&start.syntax,start.root,before,log[i],
                at(steps,start,i),action,steps[i].1,classified_word(steps,i)));
            assert(action is Stage);
            reveal(completed_stage);
            reveal(replay::changed_child);
            observations::edited_suffix(before,action->Stage_1.0);
            observations::edited_join(before,log.skip(i));
            assert(before+log.skip(i) =~= log);
        }
    }
    no_owners::<K,F,E,S>(steps,log,start,end,log.len() as int);
}

spec fn built_in<S:Fields+Codec>() -> bool {
    &&& S::gnu() && !S::relative()
    &&& forall|word:Seq<u8>| #[trigger] S::ordinary(word) ==> !observations::gnu_include(word)
    &&& S::encoding() == |argv:Words,bytes:Seq<u8>| gnu_represents(bytes,argv)
}

proof fn gnu_profile<P:Environment>()
    ensures built_in::<Gnu<P>>(),
{}

// Fix the actual history before quantifying over later reads. A callback
// break shares the public None report with an unchanged traversal but
// supplies only the prefix law in replay::returned.
fn entry<'a,D:Inputs<K>,K:Environment+Kernel+ArcDrop,
    F:callback::Editor<Arc<StageFile<K>>,E,S>,E,S:Syntax<K>>(
    args:&'a [Vec<u8>], input:D, storage:K, syntax:S, edit:F, route:callback::Route, depth:u8, bytes:usize,
    actual:&mut Ghost<Receipt<Walker<D,K,F,E,S>,WalkEnd<K>>>,
) -> (r:Report<StageFile<K>,Cause<E,Os<K>,S::Issue>>)
    requires callback::admitted::<Arc<StageFile<K>>,E,S,F>(edit), route==F::route(),
    ensures exists|initial:Walker<D,K,F,E,S>,frame:Frame<'a>,after:Walker<D,K,F,E,S>,
        output:Outcome<StageFile<K>,Cause<E,Os<K>,S::Issue>>| {
        &&& root(args@,initial,&frame,bytes,route.rewrites())
        &&& initial.syntax==syntax && after.syntax==syntax && initial.history.editor() == edit && initial.inputs == input && initial.storage.0 == storage
        &&& final(actual)@.0 == after && after.finished(r matches Report::Edit(Ok(Some(_))),final(actual)@.1)
        &&& #[trigger] replay::returned(&frame,depth as nat,initial,after,final(actual)@.2,output)
        &&& reported(route,output,r)
        &&& after.progress().holds_stages()
        &&& native_commit::retains(&storage,&after.storage.0)
        &&& trace::<K,F,E,S>(after.steps@,after.history@,Start {io:storage,left:bytes,editor:edit,syntax,root:word_bytes(args@)},after.point())
        &&& after.settled()
        &&& after.fault() matches Some(fault) ==> stopped_at(after.history@,after.history.root(),fault,&syntax) && failure(after.steps@,fault)
        &&& !route.rewrites() ==> !observations::edited(after.history@) && after.files.0@.len()==0 &&
            !(output matches Ok(ControlFlow::Continue(Some(_)))) &&
            forall|i:int| 0<=i<after.history@.len() ==> !(#[trigger] after.history@[i] is Stage) && !(after.history@[i] is FailedStage)
        &&& !route.stops() ==> !(output matches Ok(ControlFlow::Break(_)))
        &&& built_in::<S>() ==> comparable(after.history@,word_bytes(args@))
        &&& built_in::<S>() ==> forall|files:Files| #[trigger] same_contents(after.history@,files,false) ==>
            visited(after.history@,word_bytes(args@),output matches Ok(ControlFlow::Continue(_)),files)
        &&& built_in::<S>() && route.rewrites() ==> (output matches Ok(ControlFlow::Continue(value)) ==> forall|files:Files|
            #[trigger] same_contents(after.history@,files,true) ==>
                rewritten_agrees(after.history@,depth as nat,
                    match value { Some((words,_)) => word_bytes(words@), None => word_bytes(args@) },files))
    },
{
    let root_words = Ghost(word_bytes(args@));
    let walker = Walker {
        syntax, inputs: input, start:Ghost((storage,bytes,edit)), storage:LinuxDescriptors(storage), steps:Ghost(Seq::empty()),
        files:Owners(Vec::new()), remaining:bytes,
        history:callback::Calls::new(edit,root_words), rejection:Ghost(None),
    };
    let replay = matches!(route,callback::Route::Rewrite | callback::Route::RewriteUntil);
    let frame = Frame { args:Args::Borrowed(args),source:None,at:Ghost(Seq::empty()),input:Ghost(None),replay };
    let ghost initial = walker;
    let ghost original = frame;
    let r = match route {
        callback::Route::Visit => Report::Visit(visit_all(args,walker,frame,depth,bytes,actual)),
        callback::Route::VisitUntil => Report::Until(visit_until(args,walker,frame,depth,bytes,actual)),
        callback::Route::Rewrite => Report::Edit(rewrite_all(args,walker,frame,depth,bytes,actual)),
        callback::Route::RewriteUntil => Report::Edit(rewrite_until(args,walker,frame,depth,bytes,actual)),
    };
    proof {
        let after = actual@.0;
        let tree = actual@.2;
        let output = choose|output:Outcome<StageFile<K>,Cause<E,Os<K>,S::Issue>>|
            #[trigger] replay::concluded(&original,depth as nat,initial,actual@,output) && reported(route,output,r);
        after.settlement();
        if output matches Ok(ControlFlow::Break(_)) {
            let log = after.history@;
            let i = log.len()-1;
            assert(log[i] is Word);
            assert(after.steps@[i].0 matches Action::Edit(_,_,_,Err(replay::Failure::Stopped),None));
        }
        if built_in::<S>() {
            witness(after.history@,word_bytes(args@));
            assert forall|files:Files| #[trigger] same_contents(after.history@,files,false) implies
                visited(after.history@,word_bytes(args@),output matches Ok(ControlFlow::Continue(_)),files) by {
                native_visits(&original,depth as nat,initial,after,tree,output,files);
            }
        }
        if !replay {
            visit_effects::<K,F,E,S>(after.steps@,after.history@,Start {io:storage,left:bytes,editor:edit,syntax,root:word_bytes(args@)},after.point());
            assert(after.history@.skip(0) =~= after.history@);
        } else if let Ok(ControlFlow::Continue(value)) = output {
            let argv = match value { Some((words,_)) => word_bytes(words@), None => word_bytes(args@) };
            if built_in::<S>() {
                encoded_stages::<K,F,E,S>(after.steps@,after.history@,after.origin(),after.point());
                assert forall|files:Files| #[trigger] same_contents(after.history@,files,true)
                    implies rewritten_agrees(after.history@,depth as nat,argv,files) by {
                    native_rewrite(&original,depth as nat,initial,after,tree,output,files);
                }
            }
        }
    }
    r
}

type PreparedTool = Tool<Owners<Arc<Lease>>>;
type Transfer<C> = (C,Command,Seq<child_exec::Effect>);

pub(crate) open spec fn inherited_owner<F:OpenFile,C:CallerHooks>(owner:Arc<F>,origin:ForkOrigin,child:&C) -> bool {
    &&& owner.slot() >= 3 && origin.2.contains_key(owner.slot())
    &&& origin.2[owner.slot()].description == owner.description()
    &&& launch_channel::installed_owner(owner,child)
}

// A Tool command submits its prior owners followed by the complete
// prepared suffix, including repetitions. An optional scratch lease has
// its own fresh slot in the next hook. Neither hook can erase the other.
pub(crate) proof fn prepared_install<F:OpenFile,C:CallerHooks>(
    prior:&PreparedTool,args:Vec<Vec<u8>>,owners:Owners<Arc<F>>,tool:&PreparedTool,
    capture:u8,identity:int,admission:Admission,origin:ForkOrigin,lease:Option<Lease>,state:Transfer<C>,writer:i32,
)
    requires tool.prepared(prior,args,owners), submitted(tool,capture,identity,admission,origin,lease),
        launch_channel::installed(state,origin,writer),
    ensures ({
        let all = prior.inputs.0@ + owners.0@.map_values(|f:Arc<F>| Lease::view_of(f));
        let image = child_exec::installed_image(&state.0);
        &&& state.1.fork_fields() == origin.1
        &&& origin.0 == (admission.handle,admission.pid) && image.5.0 == admission.pid
        &&& state.1.identity@ == identity && state.1.pgroup == Some(admission.group.configured())
        &&& origin.1.2 == (prior.vendor@,seq![prior.argv0@] + word_bytes(args@))
        &&& state.0.trace().last() matches child_exec::Effect::Exec(program,argv,_,Ok(_))
            && (program,argv) == origin.1.2
        &&& if launch_channel::shell_fallback(&state.0) {
            child_exec::family::<C::Task>() is Gnu && image.0 == b"/bin/sh"@
        } else { word_bytes(image.1) == origin.1.2.1 }
        &&& state.1.lease_hook(if lease is Some {2} else {1}) == if all.len() == 0 { None } else { Some(all) }
        &&& lease matches Some(file) ==> state.1.lease_hook(1) matches Some(extra) && {
            &&& extra.len() == 1 && staged::duplicate_of(&file,&*extra[0])
            &&& !inheritance::captured(all,extra[0].slot())
            &&& inheritance::marked(extra[0],origin.2,true)
            &&& inherited_owner(extra[0],origin,&state.0)
        }
        &&& crate::exec_runtime::install_effects(image,(state.0.table(),image.4),image.5)
        &&& forall|i:int| 0 <= i < all.len() ==>
            crate::exec_runtime::installed_fd(image.3,(#[trigger] all[i]).slot()) == Some(all[i].description())
        &&& forall|i:int| 0 <= i < owners.0@.len() ==>
            inherited_owner(#[trigger] owners.0@[i],origin,&state.0)
    }),
{
    launch_channel::installed_inputs(state,origin,writer);
    let all = tool.inputs.0@;
    let hooks = origin.1.1;
    let trailing = if lease is Some { 2int } else { 1int };
    let prefix = if lease is Some { hooks.drop_last().drop_last() } else { hooks.drop_last() };
    if hooks.len() > trailing { assert(prefix.last() == hooks[hooks.len()-1-trailing]); }
    assert(state.1.lease_hook(trailing) == if all.len() == 0 { None } else { Some(all) });
    assert forall|slot:u32| #[trigger] native_parent::preserved_later(hooks,state.2,
        hooks.len()-1-trailing,slot) by {
        if lease is Some { assert(hooks[hooks.len()-2] is Lease); }
    }
    assert forall|j:int| 0 <= j < all.len() implies
        launch_channel::installed_owner(#[trigger] all[j],&state.0) by {
        launch_channel::installed_capture(state,origin,writer,trailing,j);
        assert(native_parent::preserved_later(hooks,state.2,hooks.len()-1-trailing,all[j].slot()));
    }
    assert forall|i:int| 0 <= i < owners.0@.len() implies
        inherited_owner(#[trigger] owners.0@[i],origin,&state.0) by {
        let j = prior.inputs.0@.len() + i;
        assert(all[j] == Lease::view_of(owners.0@[i]));
        assert(launch_channel::installed_owner(all[j],&state.0));
        Lease::preserves_owner(owners.0@[i]);
        assert(crate::public_producer::tool_captures(tool)[0][j] == all[j]);
    }
}

// The public Some result fixes the words and owners of this launch.
// A vendor supplies a fresh lookup and bytes. Compare the same occurrence
// with the descriptor and individual transfers, before any decoding.
spec fn same_object<N:Namespace>(files:RegularInput<N>,sample:Option<(FileIdentity,Seq<u8>)>) -> bool {
    sample matches Some((id,bytes)) && files.identifies(id) && files.stable(bytes)
}

proof fn stable_sample<N:Namespace>(files:RegularInput<N>,path:Seq<u8>,before:usize,after:usize,
    data:Seq<u8>,sample:Option<(FileIdentity,Seq<u8>)>)
    requires files.stream_bound(), same_object(files,sample),
        read_budget::read_result::<RegularInput<N>>(files.events(),path,before,after,Ok(data)),
    ensures files.events()[2] matches FileEvent::Stat(_,Ok((version,true))) &&
        sample==Some((version.sampled_identity(),data)),
{
    files.stable_result(path,before,after,Ok(data),sample->Some_0.1);
}

spec fn reopens<K:Environment+Kernel,F,E,S:Vocabulary>(steps:Steps<K,F,E,S>,log:History,reads:ChildReads,edited:bool) -> bool {
    forall|i:int| 0<=i<log.len() ==> match #[trigger] log[i] {
        Reply::Read(addr,path,Some(_)) => uses_original(log,addr,edited) ==> {
            same_object(steps[i].0->Read_0,reads(addr,path))
        },
        _ => true,
    }
}

spec fn sampled<K:Environment+Kernel,F,E,S:Vocabulary>(steps:Steps<K,F,E,S>,log:History,reads:ChildReads,edited:bool) -> bool {
    forall|i:int| 0<=i<log.len() ==> match #[trigger] log[i] {
        Reply::Read(addr,path,Some(input)) => uses_original(log,addr,edited) ==> {
            let files=steps[i].0->Read_0;
            steps[i].0 is Read && (files.events()[2] matches FileEvent::Stat(_,Ok((version,true))) &&
                reads(addr,path)==Some((version.sampled_identity(),input.contents)))
        },
        _ => true,
    }
}

proof fn reopened<K:Environment+Kernel,F:callback::Editor<Arc<StageFile<K>>,E,S>,E,S:Syntax<K>>(
    steps:Steps<K,F,E,S>,log:History,start:Start<K,F,S>,end:Point<K,F>,reads:ChildReads,edited:bool)
    requires trace::<K,F,E,S>(steps,log,start,end), !S::relative(), reopens(steps,log,reads,edited),
    ensures same_contents(log,child_bytes(reads),edited), sampled(steps,log,reads,edited),
{
    assert forall|i:int| 0<=i<log.len() implies match #[trigger] log[i] {
        Reply::Read(addr,path,Some(input)) => uses_original(log,addr,edited) ==> {
            let files=steps[i].0->Read_0;
            steps[i].0 is Read && (files.events()[2] matches FileEvent::Stat(_,Ok((version,true))) &&
                reads(addr,path)==Some((version.sampled_identity(),input.contents)))
        },
        _ => true,
    } by {
        if let Reply::Read(addr,path,Some(input))=log[i] {
            if uses_original(log,addr,edited) {
                let files=steps[i].0->Read_0;
                let receipt=steps[i].0->Read_1;
                let before=at(steps,start,i).left;
                let after=steps[i].1.left;
                assert(steps[i].0 is Read);
                assert(parser_input(files,receipt.events,before,after));
                assert(receipt.events[0] is Decode);
                stable_sample(files,path,before,after,input.contents,reads(addr,path));
            }
        }
    }
}

// Derive expansion over the installed child's reads. Shell fallback
// retains the descriptors but changes argv.
proof fn child_rewrites<'a,D:Inputs<K>,K:Environment+Kernel+ArcDrop,
    F:callback::Editor<Arc<StageFile<K>>,E,Gnu<K>>,E,C:CallerHooks>(
    original:Seq<Vec<u8>>,frame:&Frame<'a>,depth:nat,bytes:usize,
    initial:Walker<D,K,F,E,Gnu<K>>,observed:Walker<D,K,F,E,Gnu<K>>,
    tree:order::Frame,
    output:Outcome<StageFile<K>,Cause<E,Os<K>,Os<K>>>,
    args:Vec<Vec<u8>>,owners:Owners<Arc<StageFile<K>>>,
    prior:&PreparedTool,tool:&PreparedTool,capture:u8,identity:int,
    admission:Admission,origin:ForkOrigin,lease:Option<Lease>,state:Transfer<C>,writer:i32,
    reads:ChildReads,contents:spec_fn(FileIdentity)->Seq<u8>,
)
    requires
        root(original,initial,frame,bytes,true),
        replay::returned(frame,depth,initial,observed,tree,output),
        replay::rewrite_report(output,Ok(Some((args,owners)))),
        reopens(observed.steps@,observed.history@,reads,true),
        tool.prepared(prior,args,owners),
        submitted(tool,capture,identity,admission,origin,lease),
        launch_channel::installed(state,origin,writer),
        staged_reopens(observed.history@,child_exec::installed_image(&state.0),reads,|description:int| K::inode(description),contents),
        !launch_channel::shell_fallback(&state.0),
    ensures child_expands(observed.history@,child_exec::installed_image(&state.0),depth,reads),
        sampled(observed.steps@,observed.history@,reads,true), observed.progress().holds_stages(),
        forall|reg:Registration| #[trigger] observed.progress().registrations().contains(reg) ==> {
            let slot = reg.image.slot;
            let staged = observed.storage.table()[slot];
            &&& origin.2.contains_key(slot) && origin.2[slot].description == staged.description
            &&& crate::exec_runtime::installed_fd(child_exec::installed_image(&state.0).3,slot) == Some(staged.description)
        },
{
    reopened::<K,F,E,Gnu<K>>(observed.steps@,observed.history@,observed.origin(),observed.point(),reads,true);
    encoded_stages::<K,F,E,Gnu<K>>(observed.steps@,observed.history@,observed.origin(),observed.point());
    native_rewrite(frame,depth,initial,observed,tree,output,child_bytes(reads));
    prepared_install(prior,args,owners,tool,capture,identity,admission,origin,lease,state,writer);
    let child = &state.0;
    let image = child_exec::installed_image(child);
    assert(word_bytes(image.1) == seq![prior.argv0@] + word_bytes(args@));
    assert(image.1.len() == word_bytes(image.1).len());
    assert(word_bytes(image.1.skip(1)) =~= word_bytes(args@)) by {
        assert forall|j:int| 0 <= j < args.len() implies
            #[trigger] word_bytes(image.1.skip(1))[j] == word_bytes(args@)[j] by {
            assert(word_bytes(image.1)[j+1] == word_bytes(args@)[j]);
            assert(image.1.skip(1)[j] == image.1[j+1]);
        }
    }
    installed_rewrite(frame,depth,initial,observed,tree,output,args,owners,child.table(),
        image,reads,|description:int| K::inode(description),contents);
}

}
