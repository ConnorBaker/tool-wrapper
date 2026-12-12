//! Bind the native response load and stage to the actual Walker methods.

use crate::artifact_exact_write::{Error as WriteError, pwrite::Scoped};
use crate::bounds;
use crate::bounds::IncludeField;
use crate::file_identity::FileIdentity;
use crate::load::{self, FileError, Grammar, Loaded};
use crate::model::gnu_expansion::{
    ChildReads, captured_owners, child_bytes, child_expands, installed_rewrite, rewritten_agrees,
    staged_reopens,
};
use crate::model::{Address, Words};
use crate::native_pipes::{Capture, Command, native_parent::lease_enabled};
use crate::observations::{self, History, Reply};
use crate::option::Group;
use crate::quoting::{
    double_quoted_lines, encoded_lines, gnu_represents, split_gnu, tujob_gnu as lexer, word_bytes,
};
use crate::read_budget::{self, FileEvent, ReadState, RegularFiles};
use crate::replay::{self, Session};
use crate::response_input::response_open::{Namespace, Os, RegularInput};
use crate::response_stage::{Kernel, LinuxDescriptors, stage_encoded};
use crate::staged::{self, Duplicate, Owners};
use crate::supervised_command::{self as child_exec, Child};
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
    ensures *final(remaining) <= *old(remaining),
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
    ensures *final(remaining) <= *old(remaining),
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

fn observe_apply<T,W,E,F:FnMut(W,&mut Owners<T>)->Result<ControlFlow<(),Option<Vec<u8>>>,E>>(
    files:&mut Owners<T>, word:W, edit:&mut F, Ghost(at):Ghost<Address>, index:usize, Ghost(view):Ghost<load::Argv>, history:&mut Ghost<History>,
) -> (r:Result<Option<Vec<u8>>,replay::Failure<E>>)
    requires forall|call:&mut F, scope:&mut Owners<T>| *call == *old(edit) && scope.0@.len() == 0 ==>
        #[trigger] call.requires((word,scope)),
    ensures final(history)@ == old(history)@.push(replay::word_reply(at,index as int,view,r)),
        replay::committed(*old(edit),*final(edit),word,old(files).0@,final(files).0@,|e| e,r),
{
    let r = include!(concat!(env!("RUST_RESPONSE_WALKER"), "/apply.rs"));
    *history = Ghost(history@.push(replay::word_reply(at,index as int,view,r)));
    r
}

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

fn walk<I:Session<F,E>,F,E>(args:&[Vec<u8>], walker:I, frame:F, depth:u8, bytes:usize, mode:bool)
    -> (r:Outcome<I::File,E>)
    requires root(args@,walker,&frame,bytes,mode),
    ensures exists|after:I| #[trigger] replay::returned(&frame,depth as nat,walker,after,r),
{
    include!(concat!(env!("RUST_RESPONSE_WALKER"), "/walk.rs"))
}

fn visit_until<I:Session<F,E>,F,E>(args:&[Vec<u8>], walker:I, frame:F, depth:u8, bytes:usize)
    -> (r:Result<ControlFlow<()>,E>)
    requires root(args@,walker,&frame,bytes,false),
    ensures exists|after:I, output:Outcome<I::File,E>|
        #[trigger] replay::returned(&frame,depth as nat,walker,after,output) && r == match output {
            Ok(ControlFlow::Break(())) => Ok(ControlFlow::Break(())),
            Ok(ControlFlow::Continue(_)) => Ok(ControlFlow::Continue(())),
            Err(error) => Err(error),
        },
{
    include!(concat!(env!("RUST_RESPONSE_WALKER"), "/visit.rs"))
}

fn rewrite_until<I:Session<F,E>,F,E>(args:&[Vec<u8>], walker:I, frame:F, depth:u8, bytes:usize)
    -> (r:Result<Option<Prepared<I::File>>,E>)
    requires root(args@,walker,&frame,bytes,true),
    ensures exists|after:I, output:Outcome<I::File,E>|
        #[trigger] replay::returned(&frame,depth as nat,walker,after,output) && r == match output {
            Ok(ControlFlow::Break(())) => Ok(None),
            Ok(ControlFlow::Continue(value)) => Ok(value),
            Err(error) => Err(error),
        },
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

fn visit_all<I:Session<F,E>,F,E>(args:&[Vec<u8>],walker:I,frame:F,depth:u8,bytes:usize)
    -> (r:Result<(),E>)
    requires root(args@,walker,&frame,bytes,false),
    ensures exists|after:I,output:Outcome<I::File,E>|
        #[trigger] replay::returned(&frame,depth as nat,walker,after,output) && r == match output {
            Ok(_) => Ok(()), Err(error) => Err(error),
        },
{
    include!(concat!(env!("RUST_RESPONSE_WALKER"), "/visit_all.rs"))
}

fn rewrite_all<I:Session<F,E>,F,E>(args:&[Vec<u8>],walker:I,frame:F,depth:u8,bytes:usize)
    -> (r:Result<Option<Prepared<I::File>>,E>)
    requires root(args@,walker,&frame,bytes,true),
    ensures exists|after:I,output:Outcome<I::File,E>|
        #[trigger] replay::returned(&frame,depth as nat,walker,after,output) && r == match output {
            Ok(ControlFlow::Break(())) => Ok(None),
            Ok(ControlFlow::Continue(value)) => Ok(value),
            Err(error) => Err(error),
        },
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

fn load_gnu<N:Namespace,P:GnuOs<Error=Os<N>>>(
    files:&mut RegularInput<N>, os:P, spelling:&[u8], remaining:&mut usize,
    Ghost(at):Ghost<Address>, history:&mut Ghost<History>,
) -> (r:Loaded<Os<N>>)
    requires old(files).events().len() == 0,
    ensures exists|log:Seq<load::Event<Os<N>>>| {
        let reads = final(files).events();
        &&& #[trigger] load::loaded::<RegularInput<N>>(false,spelling@,final(files).events(),log,
            *old(remaining),*final(remaining),load::projected(r))
        &&& forall|i:int| 0 <= i < log.len() ==> gnu_event::<P>(#[trigger] log[i])
        &&& final(history)@ == old(history)@.push(Reply::Read(at,spelling@,if r is Ok { Some(load::input(reads,log)) } else { None }))
        &&& r matches Ok((path,words)) ==> {
            let data = load::input(reads,log);
            &&& load::child_input(data,false,spelling@,path@,word_bytes(words@),*old(remaining),*final(remaining))
            &&& lexer::decoded(data.contents,data.decoded) && data.prepared == data.decoded
            &&& word_bytes(words@) == lexer::tokens(data.contents)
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
        if let Ok((path,words)) = returned {
            let data = load::input(reads,log);
            let t = start(log,load::projected(r));
            assert(load::parsed::<RegularInput<N>>(spelling@,reads,t,*old(remaining),*remaining));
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

fn stage_gnu<K:Kernel>(
    storage:&mut LinuxDescriptors<K>, files:&mut Owners<Arc<Scoped<K::File>>>, path:&[u8], words:&[Vec<u8>],
) -> (r:Result<Vec<u8>,FileError<Option<WriteError>>>)
    ensures match r {
        Ok(name) => {
            let argv = word_bytes(words@);
            let bytes = encoded_lines(argv);
            &&& staged::stored(old(files).0@,final(files).0@,bytes,Ok::<_,WriteError>(name))
            &&& gnu_represents(bytes,argv)
            &&& exists|label:&[u8]| staged::store_success(old(storage),final(storage),label,bytes,*final(files).0@.last()) && label@ == GNU_NAME@
        },
        Err(error) => error.path@ == path@ && final(files).0@ == old(files).0@ && match error.source {
            None => *final(storage) == *old(storage) &&
                exists|i:int| 0 <= i < words.len() && #[trigger] words@[i]@.contains(0),
            Some(e) => exists|name:&[u8]| staged::store_error(old(storage),final(storage),name,encoded_lines(word_bytes(words@)),e) && name@ == GNU_NAME@,
        },
    },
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

trait Inputs<N:Namespace,P:GnuOs<Error=Os<N>>> {
    fn observe(&mut self) -> (result:(RegularInput<N>,P))
        ensures result.0.events().len() == 0;
}

type StageFile<K> = Scoped<<K as Kernel>::File>;
type EditResult<E> = Result<ControlFlow<(),Option<Vec<u8>>>,E>;

#[verifier::reject_recursive_types(E)]
struct GnuSession<D:Inputs<N,P>,N:Namespace,P:GnuOs<Error=Os<N>>,K:Kernel,
    F:FnMut(&[u8],&mut Owners<Arc<StageFile<K>>>)->EditResult<E>,E> {
    inputs: D,
    storage: LinuxDescriptors<K>,
    files: Owners<Arc<StageFile<K>>>,
    edit: F,
    remaining: usize,
    history: Ghost<History>,
    original: Ghost<Words>,
    fault: Ghost<Option<replay::Failure<GnuError<E,Os<N>>>>>,
    types: core::marker::PhantomData<(N,P)>,
}

impl<D:Inputs<N,P>,N:Namespace,P:GnuOs<Error=Os<N>>,K:Kernel,
     F:FnMut(&[u8],&mut Owners<Arc<StageFile<K>>>)->EditResult<E>,E> GnuSession<D,N,P,K,F,E> {
    #[verifier::type_invariant]
    #[verifier::prophetic]
    spec fn callbacks_return(&self) -> bool {
        &&& (forall|call:&mut F, word:&[u8],scope:&mut Owners<Arc<StageFile<K>>>|
            scope.0@.len() == 0 ==> #[trigger] call.requires((word,scope)))
        &&& observations::gnu_profile(self.history@,self.original@)
    }
}

impl<'a,D:Inputs<N,P>,N:Namespace,P:GnuOs<Error=Os<N>>,K:Kernel,
     F:FnMut(&[u8],&mut Owners<Arc<StageFile<K>>>)->EditResult<E>,E> replay::Traversal<GnuFrame<'a>> for GnuSession<D,N,P,K,F,E> {
    type Error = replay::Failure<GnuError<E,Os<N>>>;
    type File = StageFile<K>;
    type Word<'w> = &'w [u8];

    #[verifier::prophetic]
    closed spec fn delivered(&self,word:&[u8],after:&Self,r:Result<Option<Vec<u8>>,Self::Error>) -> bool {
        replay::committed(self.edit,after.edit,word,self.files.0@,after.files.0@,|e| GnuError::Callback(e),r)
    }
    closed spec fn progress(&self) -> replay::Progress<Self::Error,Self::File> {
        replay::Progress { history: self.history@, root_words: self.original@, bytes_left: self.remaining, owners: self.files.0@, fault: self.fault@ }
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
        proof { use_type_invariant(&*self); }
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
            observations::preserve_source(self.history@,self.history@.push(reply),self.original@,frame.at@);
            observations::append(self.history@,reply);
            observations::checked_append(self.history@,self.original@,reply);
        }
        self.history = Ghost(self.history@.push(reply));
        r
    }

    fn apply(&mut self,frame:&GnuFrame<'a>,index:usize,word:&[u8]) -> (r:Result<Option<Vec<u8>>,Self::Error>) {
        proof { use_type_invariant(&*self); }
        let ghost observed = seq![word@];
        let view = Ghost(observed);
        let mut history = self.history;
        let r = observe_apply(&mut self.files,word,&mut self.edit,frame.at,index,view,&mut history);
        let ghost old_reply = history@.last();
        let r = match r {
            Ok(replacement) => Ok(replacement),
            Err(replay::Failure::Io(error)) => Err(replay::Failure::Io(GnuError::Callback(error))),
            Err(replay::Failure::Stopped) => Err(replay::Failure::Stopped),
        };
        let ghost reply: Reply = replay::word_reply(frame.at@,index as int,seq![word@],r);
        proof {
            assert(old_reply == reply);
            assert(history@ == old(self).history@.push(reply));
            observations::append(old(self).history@,reply);
            assert(observations::effects(history@) == observations::effects(old(self).history@)+seq![reply.effect()->Some_0]);
            observations::preserve_source(self.history@,history@,self.original@,frame.at@);
            observations::checked_append(self.history@,self.original@,reply);
            assert(replay::prefix(old(self).files.0@,self.files.0@)) by {
                if r matches Ok(Some(_)) {
                    assert forall|i:int| 0 <= i < old(self).files.0@.len() implies old(self).files.0@[i] == #[trigger] self.files.0@[i] by {};
                }
            }
        }
        self.history = history;
        let ghost returned = r;
        self.fault = Ghost(match returned { Ok(_) => None, Err(e) => Some(e) });
        r
    }

    fn validate(&mut self, frame:&GnuFrame<'a>,word:&[u8]) -> (r:Result<(),Self::Error>) {
        proof { use_type_invariant(&*self); }
        let source = source_bytes(&frame.source);
        let checked = if !bounds::nul_free(word) { Err(contextual(source,GrammarError::Nul)) }
            else { match validate_gnu(word) { Ok(()) => Ok(()), Err(()) => Err(contextual(source,GrammarError::Syntax(()))) } };
        let r = match checked { Ok(()) => Ok(()), Err(e) => Err(replay::Failure::Io(GnuError::Grammar(e))) };
        let ghost returned = r;
        self.fault = Ghost(match returned { Ok(_) => None, Err(e) => Some(e) });
        r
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
        proof { use_type_invariant(&*self); }
        let (mut files,os) = self.inputs.observe();
        let at = Ghost(parent.at@.push((group as int,start as int)));
        let mut history = self.history;
        let loaded = load_gnu(&mut files,os,path,&mut self.remaining,at,&mut history);
        let ghost reply = history@.last();
        proof {
            assert(history@ == old(self).history@.push(reply));
            assert(reply.effect() == Some(crate::model::Event::Read(at@,path@)));
            observations::append(old(self).history@,reply);
            assert(observations::effects(history@) == observations::effects(old(self).history@)+seq![reply.effect()->Some_0]);
            observations::checked_append(self.history@,self.original@,reply);
        }
        self.history = history;
        let r = match loaded {
            Ok((source,args)) => {
                let ghost input = reply->Read_2;
                Ok(GnuFrame { args:GnuArgs::Owned(args), source:Some(source), at, input:Ghost(input), replay:parent.replay })
            },
            Err(e) => Err(replay::Failure::Io(GnuError::File(e))),
        };
        let ghost returned = r;
        self.fault = Ghost(match returned { Ok(_) => None, Err(e) => Some(e) });
        r
    }

    fn stage(&mut self,child:GnuFrame<'a>,depth:u8) -> (r:Result<Vec<u8>,Self::Error>) {
        proof { use_type_invariant(&*self); }
        let staged = stage_gnu(&mut self.storage,&mut self.files,source_bytes(&child.source).unwrap(),child.args.as_slice());
        let r = match staged { Ok(path) => Ok(path), Err(e) => Err(replay::Failure::Io(GnuError::Stage(e))) };
        let ghost returned = r;
        let ghost reply = match returned {
            Ok(path) => Reply::Stage(observations::owned_stage(child.at@,depth as nat,path@,word_bytes(child.args.words()),self.files.0@.last())),
            Err(_) => Reply::FailedStage(child.at@),
        };
        proof {
            observations::append(self.history@,reply);
            observations::checked_append(self.history@,self.original@,reply);
        }
        self.history = Ghost(self.history@.push(reply));
        let ghost returned = r;
        self.fault = Ghost(match returned { Ok(_) => None, Err(e) => Some(e) });
        r
    }

    fn next_file(&mut self,frame:&GnuFrame<'a>,group:usize,input:&[u8],separator:Option<u8>,cursor:usize) -> (r:Result<Option<IncludeField>,Self::Error>) {
        proof { use_type_invariant(&*self); }
        let field = IncludeField::plain(input,separator,cursor);
        let ghost answer = field;
        let ghost reply = Reply::Field(frame.at@,group as int,cursor as int,Ok(answer));
        proof {
            observations::preserve_source(self.history@,self.history@.push(reply),self.original@,frame.at@);
            observations::append(self.history@,reply);
            observations::checked_append(self.history@,self.original@,reply);
        }
        self.history = Ghost(self.history@.push(reply));
        proof {
            assert(reply.effect() == Some(crate::model::Event::NextField(frame.at@,group as int,cursor as int)));
            assert(observations::effects(self.history@) == observations::effects(old(self).history@) + seq![reply.effect()->Some_0]);
        }
        Ok(field)
    }

    fn encode_file(&mut self,frame:&GnuFrame<'a>,group:usize,start:usize,path:Vec<u8>,separator:Option<u8>) -> (r:Option<Vec<u8>>) {
        proof { use_type_invariant(&*self); }
        let ghost operand = path@;
        let r = encode_field_gnu(path,separator);
        let ghost reply = Reply::Encode(frame.at@,group as int,start as int,operand,spelling_vec(r));
        proof {
            observations::append(self.history@,reply);
            observations::checked_append(self.history@,self.original@,reply);
        }
        self.history = Ghost(self.history@.push(reply));
        r
    }

    fn reject(&mut self,reason:replay::Rejection<'_,GnuFrame<'a>>) -> (r:Self::Error) {
        proof { use_type_invariant(&*self); }
        let source = match reason {
            replay::Rejection::Depth(path) => contextual(Some(path),GrammarError::Depth),
            replay::Rejection::InvalidPath => contextual(None,GrammarError::InvalidPath),
            replay::Rejection::InvalidSpan(frame) => contextual(source_bytes(&frame.source),GrammarError::InvalidSpan),
            replay::Rejection::InvalidFrame(frame) => contextual(source_bytes(&frame.source),GrammarError::InvalidPath),
        };
        let r = replay::Failure::Io(GnuError::Grammar(source));
        self.fault = Ghost(Some(r));
        r
    }
}

impl<'a,D:Inputs<N,P>,N:Namespace,P:GnuOs<Error=Os<N>>,K:Kernel,
     F:FnMut(&[u8],&mut Owners<Arc<StageFile<K>>>)->EditResult<E>,E> replay::Session<GnuFrame<'a>,GnuError<E,Os<N>>> for GnuSession<D,N,P,K,F,E> {
    fn into_argv(frame:GnuFrame<'a>) -> Vec<Vec<u8>> { frame.args.into_owned() }
    closed spec fn certified(&self) -> bool { observations::gnu_profile(self.history@,self.original@) }
    fn into_files(self) -> Owners<Arc<Self::File>> {
        proof { use_type_invariant(&self); }
        self.files
    }
}
fn rewrite_gnu<'a,D:Inputs<N,P>,N:Namespace,P:GnuOs<Error=Os<N>>,K:Kernel,
    F:FnMut(&[u8],&mut Owners<Arc<StageFile<K>>>)->EditResult<E>,E>(
    args:&'a [Vec<u8>], input:D, storage:K, edit:F, depth:u8, bytes:usize,
    Ghost(files): Ghost<spec_fn(Address,Seq<u8>)->Option<Seq<u8>>>,
) -> (r:Outcome<StageFile<K>,GnuError<E,Os<N>>>)
    requires forall|call:&mut F, word:&[u8],scope:&mut Owners<Arc<StageFile<K>>>|
        scope.0@.len() == 0 ==> #[trigger] call.requires((word,scope)),
    ensures exists|initial:GnuSession<D,N,P,K,F,E>,frame:GnuFrame<'a>,after:GnuSession<D,N,P,K,F,E>| {
        &&& root(args@,initial,&frame,bytes,true)
        &&& initial.edit == edit && initial.inputs == input && initial.storage.0 == storage
        &&& #[trigger] replay::returned(&frame,depth as nat,initial,after,r)
        &&& r matches Ok(ControlFlow::Continue(value)) ==>
            crate::model::gnu_expansion::unchanged_files(after.history@,files) ==>
            crate::model::gnu_expansion::rewritten_agrees(after.history@,word_bytes(frame.args.words()),depth as nat,
                match value { Some((args,_)) => word_bytes(args@), None => word_bytes(frame.args.words()) },files)
    },
{
    let root_words = Ghost(word_bytes(args@));
    let walker = GnuSession {
        inputs: input, storage:LinuxDescriptors(storage), files:Owners(Vec::new()), edit, remaining:bytes,
        history:Ghost(Seq::empty()), original:root_words, fault:Ghost(None), types:core::marker::PhantomData,
    };
    let frame = GnuFrame { args:GnuArgs::Borrowed(args),source:None,at:Ghost(Seq::empty()),input:Ghost(None),replay:true };
    let ghost initial = walker;
    let ghost original = frame;
    let r = walk(args,walker,frame,depth,bytes,true);
    proof {
        let after = choose|after:GnuSession<D,N,P,K,F,E>| #[trigger] replay::returned(&original,depth as nat,initial,after,r);
        assert(after.certified());
        if r matches Ok(ControlFlow::Continue(_)) && crate::model::gnu_expansion::unchanged_files(after.history@,files) {
            crate::model::gnu_expansion::native_rewrite(&original,depth as nat,initial,after,r,files);
        }
        assert(replay::returned(&original,depth as nat,initial,after,r));
    }
    r
}
// A response capture can occur before application hooks. Its original
// descriptors must still be enabled in the child that installed this image.
pub(crate) proof fn child_rewrites<I:replay::Session<F,E>,F,E,C:Child>(
    frame:&F,depth:nat,initial:I,observed:I,output:replay::ReplayResult<I::File,E>,
    args:Vec<Vec<u8>>,owners:crate::staged::Owners<Arc<I::File>>,
    child:&C,requested:Seq<Vec<u8>>,invocation:&Command,slot:int,
    reads:ChildReads,object:spec_fn(int)->FileIdentity,contents:spec_fn(FileIdentity)->Seq<u8>,
)
    requires
        replay::returned(frame,depth,initial,observed,output),
        output == Ok(core::ops::ControlFlow::Continue(Some((args,owners)))),
        initial.progress().history.len() == 0,
        I::encoding() == |argv:Words,bytes:Seq<u8>| gnu_represents(bytes,argv),
        rewritten_agrees(observed.progress().history,I::argv(frame),depth,
            crate::quoting::word_bytes(args@),child_bytes(reads)),
        child_exec::successful_replacement(child,requested.map_values(|word:Vec<u8>| word@)),
        {
            let image = child_exec::installed_image(child);
            &&& image.1.len() > 0
            &&& crate::quoting::word_bytes(image.1.skip(1)) == crate::quoting::word_bytes(args@)
            &&& staged_reopens(observed.progress().history,image,reads,object,contents)
        },
        0 <= slot < invocation.hooks@.len(),
        invocation.hooks@[slot].capture() matches Capture::Lease(captured) &&
            captured_owners(owners.0@,captured) && lease_enabled(invocation.hooks@[slot],child.table()),
    ensures child_expands(observed.progress().history,child_exec::installed_image(child),depth,reads),
{
    let entry = invocation.hooks@[slot].capture();
    installed_rewrite(frame,depth,initial,observed,output,args,owners,entry->Lease_0,child.table(),
        child_exec::installed_image(child),reads,object,contents);
}


}
