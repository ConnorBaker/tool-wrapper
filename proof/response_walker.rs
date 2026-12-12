//! Bind the native response load and stage to the actual Walker methods.

use crate::artifact_exact_write::{Error as WriteError, pwrite::Scoped};
use crate::bounds;
use crate::bounds::IncludeField;
use crate::command_drop::{self, ArcDrop, release_arcs};
use crate::file_identity::FileIdentity;
use crate::inheritance::{self, HookTarget, Table};
use crate::launch_channel::{self, ForkOrigin};
use crate::load::{self, FileError, Grammar, Loaded};
use crate::model::gnu_expansion::{
    ChildReads, Files, child_bytes, child_expands, installed_rewrite, native_rewrite,
    rewritten_agrees, staged_reopens, unchanged_files,
};
use crate::model::{Address, Registration, Words};
use crate::native_commit::{self, Call, Observations};
use crate::native_pipes::{
    Command, Lease,
    native_parent::{self, CallerHooks},
};
use crate::observations::{self, History, Reply};
use crate::option::Group;
use crate::public_exec::Tool;
use crate::public_producer::submitted;
use crate::quoting::{
    double_quoted_lines, encoded_lines, gnu_represents, split_gnu, tujob_gnu as lexer, word_bytes,
};
use crate::read_budget::{self, FileEvent, ReadState, RegularFiles};
use crate::replay::{self, Session, Traversal};
use crate::response_input::response_open::{Namespace, Os, RegularInput};
use crate::response_stage::{Kernel, LinuxDescriptors, descriptor_table, stage_encoded};
use crate::staged::{self, Duplicate, OpenFile, Owners};
use crate::supervised_command::{self as child_exec, Child};
use crate::supervision::Admission;
use crate::trace::{event, start};
use core::ops::ControlFlow;
use std::sync::Arc;
use vstd::prelude::*;

verus! {

// Cow::Owned and the Unix PathBuf retain the exact two owned components.
// The qualified io::Error retains the FileError payload at this boundary.
fn load<N:Namespace,G:Grammar<Error=Os<N>>>(
    files:&mut RegularInput<N>, grammar:&mut G, spelling:&[u8], relative:bool, remaining:&mut usize,
) -> (r:Loaded<Os<N>>)
    requires old(files).events().len() == 0, old(grammar).events().len() == 0,
    ensures final(files).origin()==old(files).origin(),
        if relative && final(files).events().len()==0 { *final(files)==*old(files) } else { final(files).recorded() },
        *final(remaining) <= *old(remaining),
        load::loaded::<RegularInput<N>>(relative,spelling@,final(files).events(),final(grammar).events(),
            *old(remaining),*final(remaining),load::projected(r)),
        r matches Ok((path,words)) ==> load::child_input(load::input(final(files).events(),final(grammar).events()),
            relative,spelling@,path@,word_bytes(words@),*old(remaining),*final(remaining)),
{
    include!(concat!(env!("RUST_RESPONSE_WALKER"), "/load.rs"))
}

fn copy(path:&[u8]) -> (r:Vec<u8>)
    ensures r@ == path@,
{
    let mut r = Vec::new();
    r.extend_from_slice(path);
    r
}

fn context<E>(path:&[u8], source:E) -> (r:FileError<E>)
    ensures r.path@ == path@, r.source == source,
{
    include!(concat!(env!("RUST_RESPONSE_WALKER"), "/context.rs"))
}

// Error::source must expose the exact cause packaged by load or context.
impl<E> FileError<E> {
    fn source(&self) -> (r:Option<&E>)
        ensures r == Some(&self.source),
    {
        include!(concat!(env!("RUST_RESPONSE_WALKER"), "/file_cause.rs"))
    }
}

// An included frame always has a source. None in the error source denotes
// grammar rejection before encoding, with the fixed InvalidData diagnostic.
fn stage<K:Kernel>(
    storage:&mut LinuxDescriptors<K>, files:&mut Owners<Arc<Scoped<K::File>>>,
    name:&[u8], path:&[u8], words:&[Vec<u8>], accepts:impl Fn(&Vec<u8>)->bool,
    encode:impl FnOnce(&[Vec<u8>])->Vec<u8>,
) -> (r:Result<Vec<u8>,FileError<Option<WriteError>>>)
    requires encode.requires((words,)),
        forall|i:int| 0 <= i < words.len() ==> accepts.requires((&(#[trigger] words@[i]),)),
    ensures match r {
        Ok(path) => {
            &&& forall|i:int| 0 <= i < words.len() ==> accepts.ensures((&(#[trigger] words@[i]),),true)
            &&& exists|encoded:Vec<u8>| #[trigger] encode.ensures((words,),encoded) &&
                staged::stored(old(files).0@,final(files).0@,encoded@,Ok::<_,WriteError>(path))
                && staged::store_success(old(storage),final(storage),name,encoded@,*final(files).0@.last())
        },
        Err(error) => {
            &&& error.path@ == path@ && final(files).0@ == old(files).0@
            &&& match error.source {
                Some(e) => exists|encoded:Vec<u8>| #[trigger] encode.ensures((words,),encoded) &&
                    staged::store_error(old(storage),final(storage),name,encoded@,e),
                None => *final(storage) == *old(storage) &&
                    exists|i:int| 0 <= i < words.len() && accepts.ensures((&(#[trigger] words@[i]),),false),
            }
        },
    },
{
    include!(concat!(env!("RUST_RESPONSE_WALKER"), "/stage.rs"))
}

fn observe_load<N:Namespace,G:Grammar<Error=Os<N>>>(
    files:&mut RegularInput<N>, grammar:&mut G, spelling:&[u8], relative:bool, remaining:&mut usize,
    Ghost(at):Ghost<Address>, history:&mut Ghost<History>,
) -> (r:Loaded<Os<N>>)
    requires old(files).events().len() == 0, old(grammar).events().len() == 0,
    ensures final(files).origin()==old(files).origin(),
        if relative && final(files).events().len()==0 { *final(files)==*old(files) } else { final(files).recorded() },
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
    let ghost reply = Reply::Read(at,spelling@,if r is Ok { Some(load::input(files.events(),grammar.events())) } else { None });
    *history = Ghost(history@.push(reply));
    r
}

fn observe_stage<K:Kernel>(
    storage:&mut LinuxDescriptors<K>, files:&mut Owners<Arc<Scoped<K::File>>>,
    name:&[u8], path:&[u8], words:&[Vec<u8>], accepts:impl Fn(&Vec<u8>)->bool,
    encode:impl FnOnce(&[Vec<u8>])->Vec<u8>, Ghost(at):Ghost<Address>, Ghost(depth):Ghost<nat>, history:&mut Ghost<History>,
) -> (r:Result<Vec<u8>,FileError<Option<WriteError>>>)
    requires encode.requires((words,)),
        forall|i:int| 0 <= i < words.len() ==> accepts.requires((&(#[trigger] words@[i]),)),
    ensures final(history)@ == old(history)@.push(match r {
            Ok(path) => Reply::Stage(observations::owned_stage(at,depth,path@,word_bytes(words@),final(files).0@.last())),
            Err(_) => Reply::FailedStage(at),
        }),
        match r {
            Ok(path) => exists|encoded:Vec<u8>| #[trigger] encode.ensures((words,),encoded) &&
                staged::stored(old(files).0@,final(files).0@,encoded@,Ok::<_,WriteError>(path))
                && staged::store_success(old(storage),final(storage),name,encoded@,*final(files).0@.last()),
            Err(error) => error.path@ == path@ && final(files).0@ == old(files).0@,
        },
{
    let r = stage(storage,files,name,path,words,accepts,encode);
    let ghost returned = r;
    let ghost reply = match returned {
        Ok(path) => Reply::Stage(observations::owned_stage(at,depth,path@,word_bytes(words@),files.0@.last())),
        Err(_) => Reply::FailedStage(at),
    };
    *history = Ghost(history@.push(reply));
    r
}

enum GrammarError<E> { Syntax(E), InvalidGroup, Nul, Depth, InvalidSpan, InvalidPath }

type Contextual<E> = (Option<Vec<u8>>,GrammarError<E>);

spec fn spelling(source:Option<&[u8]>) -> Option<Seq<u8>> {
    match source { Some(path) => Some(path@), None => None }
}

spec fn location(source:Option<Vec<u8>>) -> Option<Seq<u8>> {
    match source { Some(path) => Some(path@), None => None }
}

fn contextual<E>(source:Option<&[u8]>, error:GrammarError<E>) -> (r:Contextual<E>)
    ensures location(r.0) == spelling(source), r.1 == error,
{
    include!(concat!(env!("RUST_RESPONSE_WALKER"), "/frame_error.rs"))
}

trait Classifier<'a,W,E> {
    spec fn examined(&self) -> Seq<(Seq<Vec<u8>>,Option<Seq<u8>>,Result<Group<'a,W>,E>)>;
    fn next(&mut self,words:&'a [Vec<u8>],source:Option<&'a [u8]>) -> (r:Result<Group<'a,W>,E>)
        ensures final(self).examined() == old(self).examined().push((words@,spelling(source),r));
}

fn group<'a,W,E,C:Classifier<'a,W,E>>(scanner:&mut C, words:&'a[Vec<u8>], source:Option<&'a[u8]>, index:usize)
    -> (r:Result<(usize,Group<'a,W>),Contextual<E>>)
    requires index < words.len(),
    ensures {
        let call = final(scanner).examined().last();
        &&& final(scanner).examined() == old(scanner).examined().push((words@.skip(index as int),spelling(source),call.2))
        &&& match call.2 {
            Err(e) => r matches Err((p,GrammarError::Syntax(cause))) && location(p) == spelling(source) && cause == e,
            Ok(group) if 0 < group.words && index as int + group.words <= words.len() =>
                r matches Ok((next,actual)) && actual == group && next as int == index as int + group.words,
            Ok(_) => r == Err((None,GrammarError::InvalidGroup)),
        }
    },
{
    let with_context = |e:E| -> (r:Contextual<E>) ensures location(r.0) == spelling(source), r.1 == GrammarError::Syntax(e),
    { contextual(source,GrammarError::Syntax(e)) };
    let invalid_group = || -> (r:Contextual<E>) ensures r == (None,GrammarError::InvalidGroup), {
        (None,GrammarError::InvalidGroup)
    };
    let tail = &words[index..];
    proof { assert(tail@ =~= words@.skip(index as int)); }
    include!(concat!(env!("RUST_RESPONSE_WALKER"), "/group.rs"))
}

fn observe_group<'a,W,E,C:Classifier<'a,W,E>>(scanner:&mut C, words:&'a[Vec<u8>], source:Option<&'a[u8]>, index:usize,
    Ghost(at):Ghost<Address>, history:&mut Ghost<History>) -> (r:Result<(usize,Group<'a,W>),Contextual<E>>)
    requires index < words.len(),
    ensures final(history)@ == old(history)@.push(replay::group_reply(at,index as int,r)),
        r matches Ok((next,group)) ==> index < next <= words.len() && next == index + group.words,
{
    let r = group(scanner,words,source,index);
    *history = Ghost(history@.push(replay::group_reply(at,index as int,r)));
    r
}

trait Validator<E> {
    spec fn checked(&self) -> Seq<(Seq<u8>,Result<(),E>)>;
    fn check(&mut self,word:&[u8]) -> (r:Result<(),E>)
        ensures final(self).checked() == old(self).checked().push((word@,r));
}

fn validate<E,V:Validator<E>>(validator:&mut V, source:Option<&[u8]>, word:&[u8]) -> (r:Result<(),Contextual<E>>)
    ensures if word@.contains(0) {
        final(validator).checked() == old(validator).checked() && (r matches Err((p,GrammarError::Nul)) && location(p) == spelling(source))
    } else {
        let answer = final(validator).checked().last().1;
        final(validator).checked() == old(validator).checked().push((word@,answer)) && match answer {
            Ok(()) => r == Ok(()),
            Err(e) => r matches Err((p,GrammarError::Syntax(error))) && error == e && location(p) == spelling(source),
        }
    },
{
    let with_context = |e:E| -> (r:Contextual<E>) ensures location(r.0) == spelling(source), r.1 == GrammarError::Syntax(e),
    { contextual(source,GrammarError::Syntax(e)) };
    include!(concat!(env!("RUST_RESPONSE_WALKER"), "/validate.rs"))
}

}

// The editor and the existing occurrence history stay together. The
// source-bound word call is the only way to borrow the callback or add
// a Word. Discarding a returned decision cannot erase the invocation.
mod callback {
    use super::*;
    verus! {
    #[verifier::reject_recursive_types(E)]
    pub(super) struct Calls<T,E,F:FnMut(&[u8],&mut Owners<T>)->EditResult<E>> {
        edit:F, log:Ghost<History>, root:Ghost<Words>, types:core::marker::PhantomData<(T,E)>,
    }

    impl<T,E,F:FnMut(&[u8],&mut Owners<T>)->EditResult<E>> View for Calls<T,E,F> {
        type V = History;
        closed spec fn view(&self) -> History { self.log@ }
    }
    impl<T,E,F:FnMut(&[u8],&mut Owners<T>)->EditResult<E>> Calls<T,E,F> {
        pub(super) closed spec fn editor(&self) -> F { self.edit }
        pub(super) closed spec fn root(&self) -> Words { self.root@ }
        #[verifier::type_invariant]
        #[verifier::prophetic]
        spec fn valid(&self) -> bool {
            &&& (forall|call:&mut F,word:&[u8],scope:&mut Owners<T>|
                scope.0@.len() == 0 ==> #[trigger] call.requires((word,scope)))
            &&& observations::gnu_profile(self.log@,self.root@)
        }
        pub(super) fn certify(&self)
            ensures observations::gnu_profile(self@,self.root()),
        { proof { use_type_invariant(self); } }

        pub(super) fn new(edit:F,root:Ghost<Words>) -> (r:Self)
            requires forall|call:&mut F,word:&[u8],scope:&mut Owners<T>|
                scope.0@.len() == 0 ==> #[trigger] call.requires((word,scope)),
            ensures r.editor() == edit, r@ == History::empty(), r.root() == root@,
        { Self { edit, log:Ghost(Seq::empty()), root, types:core::marker::PhantomData } }

        pub(super) fn record(&mut self,Ghost(reply):Ghost<Reply>)
            requires !(reply is Word), observations::gnu_reply(old(self)@.push(reply),old(self).root(),reply),
            ensures final(self)@ == old(self)@.push(reply), final(self).root() == old(self).root(),
        {
            proof { use_type_invariant(&*self); observations::checked_append(self.log@,self.root(),reply); }
            self.log = Ghost(self.log@.push(reply));
        }
    }

    pub(super) fn apply<T,E,F:FnMut(&[u8],&mut Owners<T>)->EditResult<E>>(
        files:&mut Owners<T>, word:&[u8], calls:&mut Calls<T,E,F>, Ghost(at):Ghost<Address>, index:usize,
    ) -> (r:Result<Option<Vec<u8>>,replay::Failure<E>>)
        requires observations::original(old(calls)@,old(calls).root(),at,index as int)
            matches Some(raw) && !observations::gnu_include(raw) && seq![word@] == seq![raw],
        ensures final(calls)@ == old(calls)@.push(replay::word_reply(at,index as int,seq![word@],r)),
            final(calls).root() == old(calls).root(),
            replay::committed(old(calls).editor(),final(calls).editor(),word,old(files).0@,final(files).0@,|e| e,r),
    {
        proof { use_type_invariant(&*calls); }
        let r = include!(concat!(env!("RUST_RESPONSE_WALKER"), "/apply.rs"));
        let ghost reply = replay::word_reply(at,index as int,seq![word@],r);
        proof {
            use_type_invariant(&*calls);
            let root = calls.root();
            observations::preserve_source(calls.log@,calls.log@.push(reply),root,at);
            observations::checked_append(calls.log@,root,reply);
        }
        calls.log = Ghost(calls.log@.push(reply));
        r
    }
    }
}
verus! {

trait FieldScanner<E> {
    spec fn scanned(&self) -> Seq<(Seq<u8>,Option<u8>,usize,Result<Option<IncludeField>,E>)>;
    fn next(&mut self,input:&[u8],separator:Option<u8>,cursor:usize) -> (r:Result<Option<IncludeField>,E>)
        ensures final(self).scanned() == old(self).scanned().push((input@,separator,cursor,r));
}

fn next_file<E,S:FieldScanner<E>>(scanner:&mut S,source:Option<&[u8]>,input:&[u8],separator:Option<u8>,cursor:usize,
    Ghost(at):Ghost<Address>, group:usize, history:&mut Ghost<History>) -> (r:Result<Option<IncludeField>,Contextual<E>>)
    ensures {
        let answer = final(scanner).scanned().last().3;
        &&& final(scanner).scanned() == old(scanner).scanned().push((input@,separator,cursor,answer))
        &&& final(history)@ == old(history)@.push(Reply::Field(at,group as int,cursor as int,
            match answer { Ok(f) => Ok(f), Err(_) => Err(()) }))
        &&& match answer {
            Ok(field) => r == Ok(field),
            Err(e) => r matches Err((path,GrammarError::Syntax(cause))) && location(path) == spelling(source) && cause == e,
        }
    },
{
    let with_context = |e:E| -> (r:Contextual<E>) ensures location(r.0) == spelling(source), r.1 == GrammarError::Syntax(e),
    { contextual(source,GrammarError::Syntax(e)) };
    let r = include!(concat!(env!("RUST_RESPONSE_WALKER"), "/next_file.rs"));
    let ghost returned = r;
    let ghost answer = match returned { Ok(field) => Ok(field), Err(_) => Err(()) };
    *history = Ghost(history@.push(Reply::Field(at,group as int,cursor as int,answer)));
    r
}

trait FieldEncoder {
    spec fn encoded(&self) -> Seq<(Seq<u8>,Option<u8>,Option<Seq<u8>>)>;
    fn encode(&mut self,path:Vec<u8>,separator:Option<u8>) -> (r:Option<Vec<u8>>)
        ensures final(self).encoded() == old(self).encoded().push((path@,separator,spelling_vec(r)));
}

spec fn spelling_vec(value:Option<Vec<u8>>) -> Option<Seq<u8>> {
    match value { Some(path) => Some(path@), None => None }
}

fn encode_file<S:FieldEncoder>(encoder:&mut S,path:Vec<u8>,separator:Option<u8>,Ghost(at):Ghost<Address>,
    group:usize, start:usize, history:&mut Ghost<History>) -> (r:Option<Vec<u8>>)
    ensures final(encoder).encoded() == old(encoder).encoded().push((path@,separator,spelling_vec(r))),
        final(history)@ == old(history)@.push(Reply::Encode(at,group as int,start as int,path@,spelling_vec(r))),
{
    let ghost operand = path@;
    let r = include!(concat!(env!("RUST_RESPONSE_WALKER"), "/encode_file.rs"));
    *history = Ghost(history@.push(Reply::Encode(at,group as int,start as int,operand,spelling_vec(r))));
    r
}

fn base<'a>(source:Option<&'a [u8]>,relative:bool,parent:impl Fn(&'a [u8])->Option<&'a [u8]>) -> (r:Option<&'a [u8]>)
    requires forall|path:&[u8]| relative && source == Some(path) ==> #[trigger] parent.requires((path,)),
    ensures match source {
        Some(path) if relative => parent.ensures((path,),r),
        _ => r is None,
    },
{
    include!(concat!(env!("RUST_RESPONSE_WALKER"), "/base.rs"))
}

fn reject(reason: replay::Rejection<'_, Option<&[u8]>>) -> (r:Contextual<()>)
    ensures match reason {
        replay::Rejection::Depth(path) => location(r.0) == Some(path@) && r.1 == GrammarError::Depth,
        replay::Rejection::InvalidPath => r == (None,GrammarError::InvalidPath),
        replay::Rejection::InvalidSpan(source) => location(r.0) == spelling(*source) && r.1 == GrammarError::InvalidSpan,
        replay::Rejection::InvalidFrame(source) => location(r.0) == spelling(*source) && r.1 == GrammarError::InvalidPath,
    },
{
    include!(concat!(env!("RUST_RESPONSE_WALKER"), "/reject.rs"))
}

type Prepared<F> = (Vec<Vec<u8>>,Owners<Arc<F>>);
type Outcome<F,E> = Result<ControlFlow<(),Option<Prepared<F>>>,E>;

spec fn root<I:Session<F,E>,F,E>(args:Seq<Vec<u8>>, walker:I, frame:&F, bytes:usize, mode:bool) -> bool {
    let progress = walker.progress();
    &&& I::source_path(frame) is None
    &&& I::address(frame) == Seq::empty() && I::input(frame) is None && I::base_path(frame) is None
    &&& I::argv(frame) == word_bytes(args)
    &&& I::replay_mode(frame) == mode
    &&& progress.bytes_left == bytes && progress.fault is None
    &&& progress.history == Seq::empty() && progress.owners.len() == 0
    &&& progress.root_words == I::argv(frame)
}

fn walk<I:Session<F,E>,F,E>(args:&[Vec<u8>], walker:I, frame:F, depth:u8, bytes:usize, mode:bool, actual:&mut Ghost<(I,I::End)>)
    -> (r:Outcome<I::File,E>)
    requires root(args@,walker,&frame,bytes,mode),
    ensures replay::concluded(&frame,depth as nat,walker,final(actual)@,r),
{
    include!(concat!(env!("RUST_RESPONSE_WALKER"), "/walk.rs"))
}

fn visit_until<I:Session<F,E>,F,E>(args:&[Vec<u8>], walker:I, frame:F, depth:u8, bytes:usize,actual:&mut Ghost<(I,I::End)>)
    -> (r:Result<ControlFlow<()>,E>)
    requires root(args@,walker,&frame,bytes,false),
    ensures exists|output:Outcome<I::File,E>|
        #[trigger] replay::concluded(&frame,depth as nat,walker,final(actual)@,output) && r == match output {
            Ok(ControlFlow::Break(())) => Ok(ControlFlow::Break(())),
            Ok(ControlFlow::Continue(_)) => Ok(ControlFlow::Continue(())),
            Err(error) => Err(error),
        },
{
    include!(concat!(env!("RUST_RESPONSE_WALKER"), "/visit.rs"))
}

fn rewrite_until<I:Session<F,E>,F,E>(args:&[Vec<u8>], walker:I, frame:F, depth:u8, bytes:usize,actual:&mut Ghost<(I,I::End)>)
    -> (r:Result<Option<Prepared<I::File>>,E>)
    requires root(args@,walker,&frame,bytes,true),
    ensures exists|output:Outcome<I::File,E>|
        #[trigger] replay::concluded(&frame,depth as nat,walker,final(actual)@,output) && replay::rewrite_report(output,r),
{
    include!(concat!(env!("RUST_RESPONSE_WALKER"), "/rewrite.rs"))
}

struct Limits { depth: u8, bytes: usize }

fn default_limits() -> (r:Limits)
    ensures r.depth == 15, r.bytes == 67_108_864,
{
    include!(concat!(env!("RUST_RESPONSE_WALKER"), "/limits.rs"))
}

fn continue_visit<W,V:FnMut(W)>(visit:&mut V,word:W) -> (r:ControlFlow<()>)
    requires forall|call:&mut V| *call == *old(visit) ==> #[trigger] call.requires((word,)),
    ensures r == ControlFlow::Continue(()),
        exists|call:&mut V| *call == *old(visit) && *final(call) == *final(visit) && #[trigger] call.ensures((word,),()),
{
    include!(concat!(env!("RUST_RESPONSE_WALKER"), "/continue_visit.rs"))
}

fn continue_rewrite<T,W,E,F:FnMut(W,&mut Owners<T>)->Result<Option<Vec<u8>>,E>>(
    edit:&mut F,word:W,files:&mut Owners<T>,
) -> (r:Result<ControlFlow<(),Option<Vec<u8>>>,E>)
    requires forall|call:&mut F,scope:&mut Owners<T>| *call == *old(edit) && *scope == *old(files) ==>
        #[trigger] call.requires((word,scope)),
    ensures exists|call:&mut F,scope:&mut Owners<T>,decision:Result<Option<Vec<u8>>,E>|
        *call == *old(edit) && *final(call) == *final(edit) && *scope == *old(files) && *final(scope) == *final(files) &&
        #[trigger] call.ensures((word,scope),decision) &&
        r == match decision { Ok(replacement) => Ok(ControlFlow::Continue(replacement)), Err(e) => Err(e) },
{
    let decision = include!(concat!(env!("RUST_RESPONSE_WALKER"), "/rewrite_decision.rs"));
    proof {
        assert(exists|call:&mut F,scope:&mut Owners<T>|
            *call == *old(edit) && *final(call) == *edit && *scope == *old(files) && *final(scope) == *files &&
            #[trigger] call.ensures((word,scope),decision));
    }
    include!(concat!(env!("RUST_RESPONSE_WALKER"), "/rewrite_lift.rs"))
}

fn visit_all<I:Session<F,E>,F,E>(args:&[Vec<u8>],walker:I,frame:F,depth:u8,bytes:usize,actual:&mut Ghost<(I,I::End)>)
    -> (r:Result<(),E>)
    requires root(args@,walker,&frame,bytes,false),
    ensures exists|output:Outcome<I::File,E>|
        #[trigger] replay::concluded(&frame,depth as nat,walker,final(actual)@,output) && r == match output {
            Ok(_) => Ok(()), Err(error) => Err(error),
        },
{
    include!(concat!(env!("RUST_RESPONSE_WALKER"), "/visit_all.rs"))
}

fn rewrite_all<I:Session<F,E>,F,E>(args:&[Vec<u8>],walker:I,frame:F,depth:u8,bytes:usize,actual:&mut Ghost<(I,I::End)>)
    -> (r:Result<Option<Prepared<I::File>>,E>)
    requires root(args@,walker,&frame,bytes,true),
    ensures exists|output:Outcome<I::File,E>|
        #[trigger] replay::concluded(&frame,depth as nat,walker,final(actual)@,output) && replay::rewrite_report(output,r),
{
    include!(concat!(env!("RUST_RESPONSE_WALKER"), "/rewrite_all.rs"))
}

// The two std leaves are path absolutization and construction of the source-
// linked InvalidData diagnostic. GNU never calls the absolutization method.
trait GnuOs {
    type Error;
    spec fn invalid() -> Self::Error;
    fn invalid_input() -> (e:Self::Error) ensures e == Self::invalid();
    fn absolute(&mut self,spelling:&[u8]) -> (r:Result<Vec<u8>,Self::Error>)
        ensures r matches Ok(path) ==> load::absolute_path(path@);
}

spec fn gnu_event<P:GnuOs>(event:load::Event<P::Error>) -> bool {
    match event {
        load::Event::Absolute(_,_) => true,
        load::Event::Decode(bytes,Ok(words)) => lexer::decoded(bytes,words),
        load::Event::Decode(bytes,Err(e)) => e == P::invalid() &&
            forall|words:load::Argv| !#[trigger] lexer::decoded(bytes,words),
        load::Event::Prepare(_,before,after,result) => before == after && result == Ok(()),
    }
}

struct GnuGrammar<P:GnuOs> { os:P, log:Ghost<Seq<load::Event<P::Error>>> }

impl<P:GnuOs> GnuGrammar<P> {
    #[verifier::type_invariant]
    spec fn truthful(&self) -> bool {
        forall|i:int| 0 <= i < self.log@.len() ==> gnu_event::<P>(#[trigger] self.log@[i])
    }
}

impl<P:GnuOs> Grammar for GnuGrammar<P> {
    type Error = P::Error;
    closed spec fn events(&self) -> Seq<load::Event<P::Error>> { self.log@ }

    fn absolute(&mut self, spelling:&[u8]) -> (r:Result<Vec<u8>,P::Error>) {
        proof { use_type_invariant(&*self); }
        let r = self.os.absolute(spelling);
        let ghost returned = r;
        self.log = Ghost(self.log@.push(load::Event::Absolute(spelling@,
            match returned { Ok(path) => Ok(path@), Err(e) => Err(e) })));
        r
    }

    fn decode(&mut self, contents:&[u8]) -> (r:Result<load::Words,P::Error>) {
        proof { use_type_invariant(&*self); }
        let invalid_input = || -> (e:P::Error) ensures e == P::invalid(), { P::invalid_input() };
        let r = include!(concat!(env!("RUST_RESPONSE_WALKER"), "/decode_gnu.rs"));
        let ghost returned = r;
        let ghost e = load::Event::Decode(contents@,match returned { Ok(words) => Ok(word_bytes(words@)), Err(e) => Err(e) });
        proof {
            if let Ok(words) = returned { lexer::accepted(contents,words); }
            assert(gnu_event::<P>(e));
        }
        self.log = Ghost(self.log@.push(e));
        r
    }

    fn prepare(&mut self, path:&[u8], words:&mut [Vec<u8>]) -> (r:Result<(),P::Error>) {
        proof { use_type_invariant(&*self); }
        let ghost before = word_bytes(words@);
        let r = include!(concat!(env!("RUST_RESPONSE_WALKER"), "/prepare_gnu.rs"));
        self.log = Ghost(self.log@.push(load::Event::Prepare(path@,before,word_bytes(words@),r)));
        r
    }
}

fn classify_gnu(words:&[Vec<u8>]) -> (r:Result<Group<'_,&[u8]>,()>)
    requires words.len() > 0,
    ensures r matches Ok(group) && group.words == 1 && {
        let word = words@[0]@;
        if word.len() > 1 && word[0] == b'@' {
            group.prefix@ == seq![b'@'] && (group.kind matches crate::option::Kind::Files { paths, separator } && paths@ == word.skip(1) && separator is None)
        } else {
            group.prefix@.len() == 0 && (group.kind matches crate::option::Kind::Word(raw) && raw@ == word)
        }
    },
{
    include!(concat!(env!("RUST_RESPONSE_WALKER"), "/classify_gnu.rs"))
}

fn field_gnu(input:&[u8],separator:Option<u8>,cursor:usize) -> (r:Result<Option<IncludeField>,()>)
    requires separator is None, input.len() > 0, cursor == 0 || cursor == input.len(),
    ensures if cursor == 0 {
        r matches Ok(Some(field)) && field.span.start == 0 && field.span.end == input.len()
            && field.next == input.len() && field.decoded is None
    } else { r == Ok(None) },
{
    include!(concat!(env!("RUST_RESPONSE_WALKER"), "/field_gnu.rs"))
}

fn validate_gnu(word:&[u8]) -> (r:Result<(),()>)
    ensures (r is Ok) == (word.len() <= 1 || word@[0] != b'@'),
{
    include!(concat!(env!("RUST_RESPONSE_WALKER"), "/validate_gnu.rs"))
}

fn encode_field_gnu(path:Vec<u8>,separator:Option<u8>) -> (r:Option<Vec<u8>>)
    ensures separator is None && path.len() > 0 ==> r == Some(path),
{
    include!(concat!(env!("RUST_RESPONSE_WALKER"), "/encode_field_gnu.rs"))
}

spec fn received<N:Namespace,P:GnuOs<Error=Os<N>>>(
    files:RegularInput<N>, path:Seq<u8>, before:usize, after:usize, result:load::Report<Os<N>>, data:Option<load::Input>,
) -> bool {
    &&& files.recorded()
    &&& exists|log:Seq<load::Event<Os<N>>>| {
        &&& #[trigger] load::loaded::<RegularInput<N>>(false,path,files.events(),log,before,after,result)
        &&& forall|i:int| 0 <= i < log.len() ==> gnu_event::<P>(#[trigger] log[i])
        &&& data == if result is Ok { Some(load::input(files.events(),log)) } else { None }
    }
}

fn load_gnu<N:Namespace,P:GnuOs<Error=Os<N>>>(
    files:&mut RegularInput<N>, os:P, spelling:&[u8], remaining:&mut usize,
    Ghost(at):Ghost<Address>, history:&mut Ghost<History>,
) -> (r:Loaded<Os<N>>)
    requires old(files).events().len() == 0,
    ensures final(files).origin() == old(files).origin(), final(files).restored(), final(files).stream_bound(), {
        let data = final(history)@.last()->Read_2;
        &&& final(history)@ == old(history)@.push(Reply::Read(at,spelling@,data))
        &&& received::<N,P>(*final(files),spelling@,*old(remaining),*final(remaining),load::projected(r),data)
        &&& match r {
            Ok((path,words)) => data matches Some(input) &&
                load::child_input(input,false,spelling@,path@,word_bytes(words@),*old(remaining),*final(remaining))
                && lexer::decoded(input.contents,input.decoded) && input.prepared == input.decoded
                && word_bytes(words@) == lexer::tokens(input.contents),
            Err(e) => e.path@ == spelling@ && data is None,
        }
    },
{
    let relative = include!(concat!(env!("RUST_RESPONSE_WALKER"), "/relative_gnu.rs"));
    let mut grammar = GnuGrammar { os, log:Ghost(Seq::empty()) };
    let r = load(files,&mut grammar,spelling,relative,remaining);
    let ghost returned = r;
    let ghost data = load::input(files.events(),grammar.events());
    *history = Ghost(history@.push(Reply::Read(at,spelling@,if returned is Ok { Some(data) } else { None })));
    proof {
        use_type_invariant(&grammar);
        let reads = files.events();
        let log = grammar.events();
        assert(forall|i:int| 0 <= i < log.len() ==> gnu_event::<P>(#[trigger] log[i]));
        let t = start(log,load::projected(r));
        assert(load::parsed::<RegularInput<N>>(spelling@,reads,t,*old(remaining),*remaining));
        if log.len() == 0 {
            files.finish(spelling@,*old(remaining),*remaining,Err(t.result->Err_0.1));
        } else {
            files.finish(spelling@,*old(remaining),*remaining,Ok(log[0]->Decode_0));
        }
        if let Ok((path,words)) = returned {
            let data = load::input(reads,log);
            assert(event(t) == log[0]);
            let bytes = log[0]->Decode_0;
            assert(read_budget::read_result::<RegularInput<N>>(reads,spelling@,*old(remaining),*remaining,Ok(bytes)));
            assert(reads[3] matches FileEvent::Closed(_,ReadState::Observed(_,observed)) && observed == bytes);
            assert(log[1] matches load::Event::Prepare(source,original,prepared,Ok(())) &&
                source == path@ && original == data.decoded && prepared == data.prepared);
            assert(gnu_event::<P>(log[0]) && gnu_event::<P>(log[1]));
            assert(lexer::decoded(data.contents,data.decoded));
            lexer::decoded_tokens(data.contents,data.decoded);
            assert(load::child_input(data,false,spelling@,path@,word_bytes(words@),*old(remaining),*remaining));
        }
    }
    r
}

const GNU_NAME: &[u8;12] = include!(concat!(env!("RUST_RESPONSE_WALKER"), "/name_gnu.rs"));

// The traversal must account for exactly the store of this child, including
// creation or write failure and any low-slot duplication and release.
spec fn gnu_stage<K:Kernel>(
    before:&LinuxDescriptors<K>, after:&LinuxDescriptors<K>,
    prior:Seq<Arc<StageFile<K>>>, retained:Seq<Arc<StageFile<K>>>,
    path:Seq<u8>, words:Seq<Vec<u8>>, r:Result<Vec<u8>,FileError<Option<WriteError>>>,
) -> bool {
    match r {
        Ok(name) => {
            let argv = word_bytes(words);
            let bytes = encoded_lines(argv);
            &&& staged::stored(prior,retained,bytes,Ok::<_,WriteError>(name))
            &&& gnu_represents(bytes,argv)
            &&& exists|label:&[u8]| staged::store_success(before,after,label,bytes,*retained.last()) && label@ == GNU_NAME@
        },
        Err(error) => error.path@ == path && retained == prior && match error.source {
            None => *after == *before &&
                exists|i:int| 0 <= i < words.len() && #[trigger] words[i]@.contains(0),
            Some(e) => exists|name:&[u8]| staged::store_error(before,after,name,encoded_lines(word_bytes(words)),e) && name@ == GNU_NAME@,
        },
    }
}

fn stage_gnu<K:Kernel>(
    storage:&mut LinuxDescriptors<K>, files:&mut Owners<Arc<Scoped<K::File>>>, path:&[u8], words:&[Vec<u8>],
) -> (r:Result<Vec<u8>,FileError<Option<WriteError>>>)
    ensures gnu_stage(old(storage),final(storage),old(files).0@,final(files).0@,path@,words@,r),
{
    let accepts = |word:&Vec<u8>| -> (r:bool) ensures r == !word@.contains(0), {
        include!(concat!(env!("RUST_RESPONSE_WALKER"), "/accepts_gnu.rs"))
    };
    let encode = |words:&[Vec<u8>]| -> (r:Vec<u8>)
        ensures r@ == encoded_lines(word_bytes(words@)),
            (forall|i:int| 0 <= i < words.len() ==> !(#[trigger] words@[i]@.contains(0))) ==>
                gnu_represents(r@,word_bytes(words@)),
    { include!(concat!(env!("RUST_RESPONSE_WALKER"), "/encode_gnu.rs")) };
    stage(storage,files,GNU_NAME.as_slice(),path,words,accepts,encode)
}

// The executable traversal is the production shared kernel. These are its
// GNU argument, diagnostic and returning OS projections.
enum GnuError<E,O> {
    Callback(E),
    File(FileError<O>),
    Stage(FileError<Option<WriteError>>),
    Grammar(Contextual<()>),
}

// Capture the cause at the operation that can fail. Only an editor can
// stop the walk. A file or syntax failure must surface as an I/O error.
spec fn io_fault<T,C,E>(reply:Result<T,C>,tag:spec_fn(C)->E) -> Option<replay::Failure<E>> {
    match reply { Ok(_) => None, Err(e) => Some(replay::Failure::Io(tag(e))) }
}

fn source_bytes(source:&Option<Vec<u8>>) -> (r:Option<&[u8]>)
    ensures spelling(r) == spelling_vec(*source),
{
    match source { Some(path) => Some(path.as_slice()), None => None }
}

// Projection of the pinned alloc Cow<[Vec<u8>]>. Borrowing does not copy
// the root, and its first replacement is the only copy-on-write transition.
enum GnuArgs<'a> { Borrowed(&'a [Vec<u8>]), Owned(Vec<Vec<u8>>) }

fn owned_args(args:&[Vec<u8>]) -> (r:Vec<Vec<u8>>)
    ensures word_bytes(r@) == word_bytes(args@), r.len() == args.len(),
{
    // The slice clone publishes all initialized slots in their source order.
    // This projection observes the initialized prefix, with capacity hidden.
    let mut words = Vec::new();
    let mut i = 0;
    while i < args.len()
        invariant i <= args.len(), words.len() == i, word_bytes(words@) == word_bytes(args@).take(i as int),
        decreases args.len()-i,
    {
        let bytes = args[i].as_slice();
        proof { assert(bytes@ == args@[i as int]@); }
        let entry = copy(bytes);
        let ghost prior = words@;
        words.push(entry);
        proof {
            assert forall|j:int| 0 <= j < i+1 implies #[trigger] word_bytes(words@)[j] == word_bytes(args@)[j] by {
                assert(word_bytes(words@)[j] == words@[j]@);
                assert(word_bytes(args@)[j] == args@[j]@);
                if j == i {
                    assert(words@[i as int] == entry);
                    assert(entry@ == bytes@);
                } else {
                    assert(words@[j] == prior[j]);
                    assert(prior[j]@ == word_bytes(prior)[j]);
                    assert(word_bytes(args@).take(i as int)[j] == word_bytes(args@)[j]);
                }
            }
            assert(word_bytes(words@) =~= word_bytes(args@).take(i as int+1));
        }
        i += 1;
    }
    proof { assert(word_bytes(args@).take(i as int) =~= word_bytes(args@)); }
    words
}

impl<'a> GnuArgs<'a> {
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

struct GnuFrame<'a> {
    args: GnuArgs<'a>,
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

trait Inputs<K:Namespace+Kernel,P:GnuOs<Error=Os<K>>> {
    // Scratch space and the grammar's OS calls. No condition on the
    // supplied descriptor table, history, or outcome of the read.
    fn observe(&mut self) -> (&mut RegularInput<K>,P);

    // into_files moves the owner vector out before the editor is
    // destroyed. Observe the process again if its destructor returns.
    fn after_scope(&mut self,storage:&mut LinuxDescriptors<K>,log:Ghost<History>)
        ensures native_commit::retains(&old(storage).0,&final(storage).0),
            held(log@,&old(storage).0) ==> held(log@,&final(storage).0);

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
struct GnuSession<D:Inputs<K,P>,K:Namespace+Kernel,P:GnuOs<Error=Os<K>>,
    F:FnMut(&[u8],&mut Owners<Arc<StageFile<K>>>)->EditResult<E>,E> {
    inputs: D,
    storage: LinuxDescriptors<K>,
    start: Ghost<K>,
    readers: Ghost<Seq<RegularInput<K>>>,
    files: Owners<Arc<StageFile<K>>>,
    history: callback::Calls<Arc<StageFile<K>>,E,F>,
    remaining: usize,
    fault: Ghost<Option<replay::Failure<GnuError<E,Os<K>>>>>,
    types: core::marker::PhantomData<P>,
}

// Pair each Read with the actual path, open, stream and close observation
// supplied at its ordinal. A failed read is terminal, so its error and
// remaining budget are determined by the final report.
spec fn matched<N:Namespace,P:GnuOs<Error=Os<N>>>(files:RegularInput<N>, reply:Reply) -> bool {
    files.origin().0 == crate::native_task::HOST && files.restored() && files.stream_bound() && match reply {
        Reply::Read(_,path,Some(data)) => exists|before:usize,after:usize|
            #[trigger] received::<N,P>(files,path,before,after,Ok((data.source,data.prepared)),Some(data)),
        Reply::Read(_,_,None) => files.recorded(),
        _ => false,
    }
}

// At each read, the slots retained by earlier stages belong to its own
// starting table. The completed read remains a prefix of the same actor.
spec fn held<K:Namespace>(log:History,io:&K) -> bool {
    replay::registered(observations::registrations(log),crate::response_stage::descriptor_table(io))
}

spec fn framed<N:Namespace>(readers:Seq<RegularInput<N>>,log:History,start:&N,i:int) -> bool {
    let reads = observations::reads(log);
    let prior = log.take(i);
    let j = observations::reads(prior).len() as int;
    &&& j < reads.len() && reads[j] == log[i]
    &&& held(prior,&readers[j].origin().1)
    &&& native_commit::retains(&(if j == 0 { *start } else { readers[j-1].actor() }),&readers[j].origin().1)
}

spec fn linked<K:Namespace,P:GnuOs<Error=Os<K>>>(reader:RegularInput<K>,reply:Reply,io:&K) -> bool {
    matched::<K,P>(reader,reply) && native_commit::retains(&reader.actor(),io)
}

spec fn read_trace<N:Namespace,P:GnuOs<Error=Os<N>>>(readers:Seq<RegularInput<N>>,log:History,start:&N,io:&N) -> bool {
    let reads = observations::reads(log);
    &&& native_commit::retains(start,io)
    &&& readers.len() == reads.len()
    &&& forall|i:int| 0 <= i < reads.len() ==> linked::<N,P>(readers[i],#[trigger] reads[i],io)
    &&& forall|i:int| 0 <= i < log.len() && #[trigger] log[i] is Read ==> framed(readers,log,start,i)
}

spec fn failed_read<N:Namespace,P:GnuOs<Error=Os<N>>>(
    readers:Seq<RegularInput<N>>, left:usize, e:FileError<Os<N>>,
) -> bool {
    readers.len() > 0 && exists|before:usize|
        #[trigger] received::<N,P>(readers.last(),e.path@,before,left,Err((e.path@,e.source)),None)
}

// On a failed walk the final observation identifies which file or word
// failed. No later callback, file lookup or stage can appear in this log.
spec fn stopped_at<E,O>(log:History,root:Words,fault:replay::Failure<GnuError<E,O>>) -> bool {
    match fault {
        replay::Failure::Stopped | replay::Failure::Io(GnuError::Callback(_)) =>
            log.len() > 0 && (log.last() matches Reply::Word(_,_,word) && word.replacement is None),
        replay::Failure::Io(GnuError::File(e)) =>
            log.len() > 0 && (log.last() matches Reply::Read(_,path,None) && e.path@ == path),
        replay::Failure::Io(GnuError::Stage(e)) =>
            log.len() > 0 && (log.last() matches Reply::FailedStage(at) &&
                (observations::child_input(log,at) matches Some(input) && input.source == e.path@)),
        replay::Failure::Io(GnuError::Grammar((path,GrammarError::Depth))) =>
            path matches Some(p) && observations::pending_include(log,root,p@),
        replay::Failure::Io(GnuError::Grammar((path,reason))) =>
            log.len() > 0 && (log.last() matches Reply::Word(at,_,word) && location(path) == observations::origin(log,at)
                && (word.replacement matches Some(raw) &&
                    if raw.contains(0) { reason is Nul } else { observations::gnu_include(raw) && reason is Syntax })),
    }
}

impl<D:Inputs<K,P>,K:Namespace+Kernel,P:GnuOs<Error=Os<K>>,
     F:FnMut(&[u8],&mut Owners<Arc<StageFile<K>>>)->EditResult<E>,E> GnuSession<D,K,P,F,E> {
    proof fn align(&self,before:&Self,reply:Reply)
        requires native_commit::retains(&before.storage.0,&self.storage.0),
            if reply is Read {
                let reader = self.readers@.last();
                &&& self.readers@ == before.readers@.push(reader)
                &&& reader.origin().1 == before.storage.0 && reader.actor() == self.storage.0
                &&& matched::<K,P>(reader,reply)
            } else { self.readers@ == before.readers@ },
        ensures before.progress().input_origin is Some ==>
            read_trace::<K,P>(self.readers@,before.history@.push(reply),&before.start@,&self.storage.0),
    {
        let old = before.history@;
        let log = old.push(reply);
        let prior = before.readers@;
        let readers = self.readers@;
        let earlier = observations::reads(old);
        let reads = observations::reads(log);
        observations::append(old,reply);
        if before.progress().input_origin is Some {
            let start = &before.start@;
            native_commit::retain(start,&before.storage.0,&self.storage.0);
            assert forall|i:int| 0 <= i < reads.len() implies
                linked::<K,P>(readers[i],#[trigger] reads[i],&self.storage.0) by {
                if i < earlier.len() {
                    assert(earlier[i] == reads[i] && readers[i] == prior[i]);
                    native_commit::retain(&prior[i].actor(),&before.storage.0,&self.storage.0);
                }
            }
            assert forall|i:int| 0 <= i < log.len() && #[trigger] log[i] is Read implies framed(readers,log,start,i) by {
                if i < old.len() {
                    assert(old[i] == log[i]);
                    assert(log.take(i) =~= old.take(i));
                    let j = observations::reads(old.take(i)).len() as int;
                    assert(readers[j] == prior[j]);
                    if j > 0 { assert(readers[j-1] == prior[j-1]); }
                } else {
                    assert(log.take(i) =~= old);
                    if earlier.len() > 0 {
                        let j = earlier.len() - 1;
                        assert(earlier[j] == reads[j] && readers[j] == prior[j]);
                    }
                }
            }
        }
    }
}

impl<'a,D:Inputs<K,P>,K:Namespace+Kernel,P:GnuOs<Error=Os<K>>,
     F:FnMut(&[u8],&mut Owners<Arc<StageFile<K>>>)->EditResult<E>,E> replay::Traversal<GnuFrame<'a>> for GnuSession<D,K,P,F,E> {
    type Error = replay::Failure<GnuError<E,Os<K>>>;
    type File = StageFile<K>;
    type Native = K;
    type Word<'w> = &'w [u8];

    #[verifier::prophetic]
    closed spec fn delivered(&self,word:&[u8],after:&Self,r:Result<Option<Vec<u8>>,Self::Error>) -> bool {
        &&& replay::committed(self.history.editor(),after.history.editor(),word,self.files.0@,after.files.0@,|e| GnuError::Callback(e),r)
        &&& editor_returned(&self.storage,&after.storage,after.history@.len())
    }
    closed spec fn staged(&self,child:&GnuFrame<'a>,after:&Self,r:Result<Vec<u8>,Self::Error>) -> bool {
        let stored = |reply| gnu_stage(&self.storage,&after.storage,self.files.0@,after.files.0@,
            spelling_vec(child.source)->Some_0,child.args.words(),reply);
        match r {
            Ok(path) => stored(Ok(path)),
            Err(replay::Failure::Io(GnuError::Stage(e))) => stored(Err(e)),
            _ => false,
        }
    }
    closed spec fn progress(&self) -> replay::Progress<Self::Error,Self::File,Self::Native> {
        replay::Progress { history: self.history@, root_words: self.history.root(), bytes_left: self.remaining, owners: self.files.0@,
            storage: self.storage.0, input_origin: if held(self.history@,&self.storage.0)
                && read_trace::<K,P>(self.readers@,self.history@,&self.start@,&self.storage.0) { Some(self.start@) } else { None },
            fault: self.fault@, fault_at: |log,root,fault| stopped_at(log,root,fault)
                && (fault matches replay::Failure::Io(GnuError::File(e)) ==> failed_read::<K,P>(self.readers@,self.remaining,e)) }
    }
    closed spec fn file_relative() -> bool { false }
    closed spec fn gnu() -> bool { true }
    closed spec fn source_path(frame:&GnuFrame<'a>) -> Option<Seq<u8>> { spelling_vec(frame.source) }
    closed spec fn observe(word:&&[u8]) -> Words { seq![(*word)@] }
    closed spec fn argv(frame:&GnuFrame<'a>) -> Words { word_bytes(frame.args.words()) }
    closed spec fn address(frame:&GnuFrame<'a>) -> Address { frame.at@ }
    closed spec fn input(frame:&GnuFrame<'a>) -> Option<load::Input> { frame.input@ }
    closed spec fn base_path(frame:&GnuFrame<'a>) -> Option<Seq<u8>> { None }
    closed spec fn replay_mode(frame:&GnuFrame<'a>) -> bool { frame.replay }
    closed spec fn encoding() -> spec_fn(Words,Seq<u8>)->bool { |argv:Words,bytes:Seq<u8>| gnu_represents(bytes,argv) }
    closed spec fn ordinary(word:Seq<u8>) -> bool { !observations::gnu_include(word) }

    fn len(&self,frame:&GnuFrame<'a>) -> usize { frame.args.as_slice().len() }

    fn group<'w>(&mut self,frame:&'w GnuFrame<'a>,index:usize) -> (r:Result<(usize,Group<'w,&'w[u8]>),Self::Error>) {
        let args = frame.args.as_slice();
        let tail = &args[index..];
        proof { assert(tail@[0] == frame.args.words()[index as int]); }
        let syntax = classify_gnu(tail);
        let group = match syntax { Ok(group) => group, Err(_) => { proof { assert(false); } verus_exec_expr! { unreachable!() } } };
        let step = replay::group_step(index,args.len(),group);
        let next = match step { Some(next) => next, None => { proof { assert(false); } verus_exec_expr! { unreachable!() } } };
        let r = Ok(next);
        let ghost reply = replay::group_reply(frame.at@,index as int,r);
        proof {
            observations::preserve_source(self.history@,self.history@.push(reply),self.history.root(),frame.at@);
            observations::append(self.history@,reply);
            self.align(old(self),reply);
        }
        self.history.record(Ghost(reply));
        r
    }

    fn apply(&mut self,frame:&GnuFrame<'a>,index:usize,word:&[u8]) -> (r:Result<Option<Vec<u8>>,Self::Error>) {
        let r = callback::apply(&mut self.files,word,&mut self.history,frame.at,index);
        self.inputs.after_editor(&mut self.storage,Ghost(self.history@));
        let ghost history = self.history@;
        let ghost raw = r;
        self.fault = Ghost(match raw {
            Ok(_) => None,
            Err(replay::Failure::Io(e)) => Some(replay::Failure::Io(GnuError::Callback(e))),
            Err(replay::Failure::Stopped) => Some(replay::Failure::Stopped),
        });
        let r = match r {
            Ok(replacement) => Ok(replacement),
            Err(replay::Failure::Io(error)) => Err(replay::Failure::Io(GnuError::Callback(error))),
            Err(replay::Failure::Stopped) => Err(replay::Failure::Stopped),
        };
        let ghost reply: Reply = replay::word_reply(frame.at@,index as int,seq![word@],r);
        proof {
            assert(history == old(self).history@.push(reply));
            observations::append(old(self).history@,reply);
            self.align(old(self),reply);
            assert(observations::effects(history) == observations::effects(old(self).history@)+seq![reply.effect()->Some_0]);
            assert(replay::prefix(old(self).files.0@,self.files.0@)) by {
                if r matches Ok(Some(_)) {
                    assert forall|i:int| 0 <= i < old(self).files.0@.len() implies old(self).files.0@[i] == #[trigger] self.files.0@[i] by {};
                }
            }
        }
        r
    }

    fn validate(&mut self, frame:&GnuFrame<'a>,word:&[u8]) -> (r:Result<(),Self::Error>) {
        let source = source_bytes(&frame.source);
        let checked = if !bounds::nul_free(word) { Err(contextual(source,GrammarError::Nul)) }
            else { match validate_gnu(word) { Ok(()) => Ok(()), Err(()) => Err(contextual(source,GrammarError::Syntax(()))) } };
        self.fault = Ghost(io_fault(checked,|e| GnuError::Grammar(e)));
        match checked { Ok(()) => Ok(()), Err(e) => Err(replay::Failure::Io(GnuError::Grammar(e))) }
    }

    fn replace(&self,frame:&mut GnuFrame<'a>,index:usize,word:Vec<u8>) {
        frame.args.replace(index,word);
    }

    fn base<'w>(frame:&'w GnuFrame<'a>) -> Option<&'w [u8]> {
        let relative = include!(concat!(env!("RUST_RESPONSE_WALKER"), "/relative_gnu.rs"));
        base(source_bytes(&frame.source),relative,|_:&[u8]| None)
    }

    fn replaying(&self,frame:&GnuFrame<'a>) -> bool { frame.replay }

    fn load(&mut self,parent:&GnuFrame<'a>,group:usize,start:usize,path:&[u8]) -> (r:Result<GnuFrame<'a>,Self::Error>) {
        let (files,os) = self.inputs.observe();
        files.swap_actor(&mut self.storage.0);
        let at = Ghost(parent.at@.push((group as int,start as int)));
        let mut history = Ghost(self.history@);
        let loaded = load_gnu(files,os,path,&mut self.remaining,at,&mut history);
        let ghost end = *files;
        self.readers = Ghost(self.readers@.push(end));
        files.swap_actor(&mut self.storage.0);
        let ghost reply = history@.last();
        proof {
            assert(history@ == old(self).history@.push(reply));
            assert(reply.effect() == Some(crate::model::Event::Read(at@,path@)));
            observations::append(old(self).history@,reply);
            assert(observations::effects(history@) == observations::effects(old(self).history@)+seq![reply.effect()->Some_0]);
            if let Some(data) = reply->Read_2 {
                assert(received::<K,P>(end,path@,old(self).remaining,self.remaining,
                    Ok((data.source,data.prepared)),Some(data)));
            } else {
                let e = loaded->Err_0;
                assert(received::<K,P>(self.readers@.last(),e.path@,old(self).remaining,self.remaining,
                    Err((e.path@,e.source)),None));
                assert(failed_read::<K,P>(self.readers@,self.remaining,e));
            }
            assert(matched::<K,P>(end,reply));
            self.align(old(self),reply);
        }
        self.history.record(Ghost(reply));
        self.fault = Ghost(io_fault(loaded,|e| GnuError::File(e)));
        match loaded {
            Ok((source,args)) => {
                let ghost input = reply->Read_2;
                Ok(GnuFrame { args:GnuArgs::Owned(args), source:Some(source), at, input:Ghost(input), replay:parent.replay })
            },
            Err(e) => Err(replay::Failure::Io(GnuError::File(e))),
        }
    }

    fn stage(&mut self,child:GnuFrame<'a>,depth:u8) -> (r:Result<Vec<u8>,Self::Error>) {
        let staged = stage_gnu(&mut self.storage,&mut self.files,source_bytes(&child.source).unwrap(),child.args.as_slice());
        let ghost raw = staged;
        let ghost reply = match raw {
            Ok(path) => Reply::Stage(observations::owned_stage(child.at@,depth as nat,path@,word_bytes(child.args.words()),self.files.0@.last())),
            Err(_) => Reply::FailedStage(child.at@),
        };
        proof {
            observations::append(self.history@,reply);
            self.align(old(self),reply);
            observations::lookup_prefix(self.history@,self.history@.push(reply),(child.at@,observations::Site::Read));
        }
        self.history.record(Ghost(reply));
        self.fault = Ghost(io_fault(staged,|e| GnuError::Stage(e)));
        match staged { Ok(path) => Ok(path), Err(e) => Err(replay::Failure::Io(GnuError::Stage(e))) }
    }

    fn next_file(&mut self,frame:&GnuFrame<'a>,group:usize,input:&[u8],separator:Option<u8>,cursor:usize) -> (r:Result<Option<IncludeField>,Self::Error>) {
        let field = IncludeField::plain(input,separator,cursor);
        let ghost answer = field;
        let ghost reply = Reply::Field(frame.at@,group as int,cursor as int,Ok(answer));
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
        Ok(field)
    }

    fn encode_file(&mut self,frame:&GnuFrame<'a>,group:usize,start:usize,path:Vec<u8>,separator:Option<u8>) -> (r:Option<Vec<u8>>) {
        let ghost operand = path@;
        let r = encode_field_gnu(path,separator);
        let ghost reply = Reply::Encode(frame.at@,group as int,start as int,operand,spelling_vec(r));
        proof {
            observations::append(self.history@,reply);
            self.align(old(self),reply);
        }
        self.history.record(Ghost(reply));
        r
    }

    fn reject(&mut self,reason:replay::Rejection<'_,GnuFrame<'a>>) -> (r:Self::Error) {
        use replay::Rejection::*;
        let source = match reason {
            Depth(path) => reject(Depth(path)),
            _ => { proof { assert(false); } verus_exec_expr! { unreachable!() } },
        };
        self.fault = Ghost(Some(replay::Failure::Io(GnuError::Grammar(source))));
        replay::Failure::Io(GnuError::Grammar(source))
    }
}

// The terminal receipt starts after destruction of the caller's editor.
fn drop_inputs<K:ArcDrop,F:OpenFile>(io:&mut K,files:Owners<Arc<F>>) -> (counts:Ghost<Seq<usize>>)
    ensures command_drop::retired(files.0@,counts@,descriptor_table(old(io)),descriptor_table(final(io))),
        command_drop::closes(old(io),final(io),command_drop::last_slots(files.0@,counts@)),
    no_unwind
{
    proof { io.descriptor_cut(); }
    let counts = include!(concat!(env!("NATIVE_ARC"), "/input-files.rs"));
    proof { io.descriptor_cut(); }
    counts
}

type WalkEnd<K> = (K,K,Seq<usize>);

impl<'a,D:Inputs<K,P>,K:Namespace+Kernel+ArcDrop,P:GnuOs<Error=Os<K>>,
     F:FnMut(&[u8],&mut Owners<Arc<StageFile<K>>>)->EditResult<E>,E> replay::Session<GnuFrame<'a>,GnuError<E,Os<K>>> for GnuSession<D,K,P,F,E> {
    fn into_argv(frame:GnuFrame<'a>) -> Vec<Vec<u8>> { frame.args.into_owned() }
    closed spec fn certified(&self) -> bool { observations::gnu_profile(self.history@,self.history.root()) }
    type End = WalkEnd<K>;

    closed spec fn finished(&self,keep:bool,end:Self::End) -> bool {
        let owners = self.files.0@;
        &&& native_commit::retains(&self.storage.0,&end.0)
        &&& held(self.history@,&self.storage.0) ==> held(self.history@,&end.0)
        &&& if keep { end.0 == end.1 && end.2.len() == 0 } else {
            &&& command_drop::retired(owners,end.2,descriptor_table(&end.0),descriptor_table(&end.1))
            &&& command_drop::closes(&end.0,&end.1,command_drop::last_slots(owners,end.2))
        }
    }

    fn discard(mut self,end:&mut Ghost<Self::End>) {
        self.history.certify();
        self.inputs.after_scope(&mut self.storage,Ghost(self.history@));
        let mut io = self.storage.0;
        let ghost start = io;
        let priors = drop_inputs(&mut io,self.files);
        *end = Ghost((start,io,priors@));
    }

    fn into_files(mut self,end:&mut Ghost<Self::End>) -> Owners<Arc<Self::File>> {
        self.history.certify();
        self.inputs.after_scope(&mut self.storage,Ghost(self.history@));
        *end = Ghost((self.storage.0,self.storage.0,Seq::empty()));
        self.files
    }
}
// Fix the actual history before quantifying over later reads. A callback
// break shares the public None report with an unchanged traversal but
// supplies only the prefix law in replay::returned.
fn rewrite_gnu<'a,D:Inputs<K,P>,K:Namespace+Kernel+ArcDrop,P:GnuOs<Error=Os<K>>,
    F:FnMut(&[u8],&mut Owners<Arc<StageFile<K>>>)->EditResult<E>,E>(
    args:&'a [Vec<u8>], input:D, storage:K, edit:F, depth:u8, bytes:usize,
    actual:&mut Ghost<(GnuSession<D,K,P,F,E>,WalkEnd<K>)>,
) -> (r:Result<Option<Prepared<StageFile<K>>>,GnuError<E,Os<K>>>)
    requires forall|call:&mut F, word:&[u8],scope:&mut Owners<Arc<StageFile<K>>>|
        scope.0@.len() == 0 ==> #[trigger] call.requires((word,scope)),
    ensures exists|initial:GnuSession<D,K,P,F,E>,frame:GnuFrame<'a>,after:GnuSession<D,K,P,F,E>,
        output:Outcome<StageFile<K>,GnuError<E,Os<K>>>| {
        &&& root(args@,initial,&frame,bytes,true)
        &&& initial.history.editor() == edit && initial.inputs == input && initial.storage.0 == storage
        &&& final(actual)@.0 == after && after.finished(r matches Ok(Some(_)),final(actual)@.1)
        &&& #[trigger] replay::returned(&frame,depth as nat,initial,after,output)
        &&& replay::rewrite_report(output,r)
        &&& after.progress().holds_stages()
        &&& native_commit::retains(&storage,&after.storage.0)
        &&& read_trace::<K,P>(after.readers@,after.history@,&storage,&after.storage.0)
        &&& after.fault@ matches Some(fault) ==> stopped_at(after.history@,after.history.root(),fault)
        &&& r matches Err(GnuError::File(e)) ==> failed_read::<K,P>(after.readers@,after.remaining,e)
        &&& output matches Ok(ControlFlow::Continue(value)) ==> forall|files:Files|
            #[trigger] unchanged_files(after.history@,files) ==>
                rewritten_agrees(after.history@,depth as nat,
                    match value { Some((words,_)) => word_bytes(words@), None => word_bytes(args@) },files)
    },
{
    let root_words = Ghost(word_bytes(args@));
    let walker = GnuSession {
        inputs: input, start:Ghost(storage), storage:LinuxDescriptors(storage), readers:Ghost(Seq::empty()),
        files:Owners(Vec::new()), remaining:bytes,
        history:callback::Calls::new(edit,root_words), fault:Ghost(None), types:core::marker::PhantomData,
    };
    let frame = GnuFrame { args:GnuArgs::Borrowed(args),source:None,at:Ghost(Seq::empty()),input:Ghost(None),replay:true };
    let ghost initial = walker;
    let ghost original = frame;
    let r = rewrite_until(args,walker,frame,depth,bytes,actual);
    proof {
        let after = actual@.0;
        let output = choose|output:Outcome<StageFile<K>,GnuError<E,Os<K>>>|
            #[trigger] replay::concluded(&original,depth as nat,initial,actual@,output) && replay::rewrite_report(output,r);
        if let Ok(ControlFlow::Continue(value)) = output {
            let actual = match value { Some((words,_)) => word_bytes(words@), None => word_bytes(args@) };
            assert forall|files:Files| #[trigger] unchanged_files(after.history@,files)
                implies rewritten_agrees(after.history@,depth as nat,actual,files) by {
                native_rewrite(&original,depth as nat,initial,after,output,files);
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
// Derive expansion over the installed child's reads. Shell fallback
// retains the descriptors but changes argv.
proof fn child_rewrites<'a,D:Inputs<K,P>,K:Namespace+Kernel+ArcDrop,P:GnuOs<Error=Os<K>>,
    F:FnMut(&[u8],&mut Owners<Arc<StageFile<K>>>)->EditResult<E>,E,C:CallerHooks>(
    original:Seq<Vec<u8>>,frame:&GnuFrame<'a>,depth:nat,bytes:usize,
    initial:GnuSession<D,K,P,F,E>,observed:GnuSession<D,K,P,F,E>,
    output:Outcome<StageFile<K>,GnuError<E,Os<K>>>,
    args:Vec<Vec<u8>>,owners:Owners<Arc<StageFile<K>>>,
    prior:&PreparedTool,tool:&PreparedTool,capture:u8,identity:int,
    admission:Admission,origin:ForkOrigin,lease:Option<Lease>,state:Transfer<C>,writer:i32,
    reads:ChildReads,object:spec_fn(int)->FileIdentity,contents:spec_fn(FileIdentity)->Seq<u8>,
)
    requires
        root(original,initial,frame,bytes,true),
        replay::returned(frame,depth,initial,observed,output),
        replay::rewrite_report(output,Ok(Some((args,owners)))),
        unchanged_files(observed.history@,child_bytes(reads)),
        tool.prepared(prior,args,owners),
        submitted(tool,capture,identity,admission,origin,lease),
        launch_channel::installed(state,origin,writer),
        staged_reopens(observed.history@,child_exec::installed_image(&state.0),reads,object,contents),
        !launch_channel::shell_fallback(&state.0),
    ensures child_expands(observed.history@,child_exec::installed_image(&state.0),depth,reads),
        observed.progress().holds_stages(),
        forall|reg:Registration| #[trigger] observed.progress().registrations().contains(reg) ==> {
            let slot = reg.image.slot;
            let staged = observed.storage.table()[slot];
            &&& origin.2.contains_key(slot) && origin.2[slot].description == staged.description
            &&& crate::exec_runtime::installed_fd(child_exec::installed_image(&state.0).3,slot) == Some(staged.description)
        },
{
    native_rewrite(frame,depth,initial,observed,output,child_bytes(reads));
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
    installed_rewrite(frame,depth,initial,observed,output,args,owners,child.table(),
        image,reads,object,contents);
}

}
