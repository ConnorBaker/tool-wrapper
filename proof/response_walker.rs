//! Bind the native response load and stage to the actual Walker methods.

use crate::artifact_exact_write::{Error as WriteError, pwrite::Scoped};
use crate::bounds;
use crate::bounds::IncludeField;
use crate::load::{self, FileError, Grammar, Loaded};
use crate::model::Address;
use crate::observations::{self, History, Reply};
use crate::option::Group;
use crate::quoting::{
    double_quoted_lines, encoded_lines, gnu_represents, split_gnu, tujob_gnu as lexer, word_bytes,
};
use crate::read_budget::{self, FileEvent, ReadState, RegularFiles};
use crate::replay::{self, Session};
use crate::response_input::response_open::{Namespace, Os, RegularInput};
use crate::response_stage::{Kernel, LinuxDescriptors, stage_encoded};
use crate::staged::{self, Owners, Storage};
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
        },
        Err(error) => {
            &&& error.path@ == path@ && final(files).0@ == old(files).0@
            &&& match error.source {
                Some(e) => exists|encoded:Vec<u8>| #[trigger] encode.ensures((words,),encoded) &&
                    staged::store_error(old(storage),name,encoded@,e,
                        final(storage).releases().skip(old(storage).releases().len() as int)),
                None => final(storage).releases() == old(storage).releases() &&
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
                staged::stored(old(files).0@,final(files).0@,encoded@,Ok::<_,WriteError>(path)),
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
        exists|proposed:Seq<T>,decision:Result<ControlFlow<(),Option<Vec<u8>>>,E>|
            #[trigger] replay::callback_observed(*old(edit),*final(edit),word,proposed,decision) &&
            r == replay::callback_outcome(decision) && final(files).0@ == if r matches Ok(Some(_)) {
                old(files).0@ + proposed
            } else { old(files).0@ },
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
        },
        Err(error) => error.path@ == path@ && final(files).0@ == old(files).0@ && match error.source {
            None => final(storage).releases() == old(storage).releases() &&
                exists|i:int| 0 <= i < words.len() && #[trigger] words@[i]@.contains(0),
            Some(e) => exists|name:&[u8]| staged::store_error(old(storage),name,encoded_lines(word_bytes(words@)),e,
                final(storage).releases().skip(old(storage).releases().len() as int)) && name@ == GNU_NAME@,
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

}
