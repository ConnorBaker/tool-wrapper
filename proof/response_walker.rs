//! Bind the native response load and stage to the actual Walker methods.

use crate::artifact_exact_write::{Error as WriteError, pwrite::Scoped};
use crate::bounds;
use crate::load::{self, FileError, Grammar, Loaded};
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

type Prepared<F> = (Vec<Vec<u8>>,Owners<Arc<F>>);
type Outcome<F,E> = Result<ControlFlow<(),Option<Prepared<F>>>,E>;

spec fn root<I:Session<F,E>,F,E>(args:Seq<Vec<u8>>, walker:I, frame:&F, bytes:usize, mode:bool) -> bool {
    let progress = walker.progress();
    &&& I::source_path(frame) is None
    &&& I::argv(frame) == word_bytes(args) && I::argv(frame) == I::plan(frame).source().argv
    &&& I::plan(frame).replay == mode
    &&& progress.bytes_left == bytes && progress.fault is None
    &&& progress.visits.len() == 0 && progress.owners.len() == 0
    &&& progress.registrations == Set::empty()
}

fn walk<I:Session<F,E>,F,E>(args:&[Vec<u8>], walker:I, frame:F, depth:u8, bytes:usize, mode:bool)
    -> (r:Outcome<I::File,E>)
    requires root(args@,walker,&frame,bytes,mode),
    ensures exists|after:I| #[trigger] replay::returned(I::plan(&frame),depth as nat,walker,after,r),
{
    include!(concat!(env!("RUST_RESPONSE_WALKER"), "/walk.rs"))
}

fn visit_until<I:Session<F,E>,F,E>(args:&[Vec<u8>], walker:I, frame:F, depth:u8, bytes:usize)
    -> (r:Result<ControlFlow<()>,E>)
    requires root(args@,walker,&frame,bytes,false),
    ensures exists|after:I, output:Outcome<I::File,E>|
        #[trigger] replay::returned(I::plan(&frame),depth as nat,walker,after,output) && r == match output {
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
        #[trigger] replay::returned(I::plan(&frame),depth as nat,walker,after,output) && r == match output {
            Ok(ControlFlow::Break(())) => Ok(None),
            Ok(ControlFlow::Continue(value)) => Ok(value),
            Err(error) => Err(error),
        },
{
    include!(concat!(env!("RUST_RESPONSE_WALKER"), "/rewrite.rs"))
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

fn load_gnu<N:Namespace,P:GnuOs<Error=Os<N>>>(
    files:&mut RegularInput<N>, os:P, spelling:&[u8], remaining:&mut usize,
) -> (r:Loaded<Os<N>>)
    requires old(files).events().len() == 0,
    ensures exists|log:Seq<load::Event<Os<N>>>| {
        let reads = final(files).events();
        &&& #[trigger] load::loaded::<RegularInput<N>>(false,spelling@,final(files).events(),log,
            *old(remaining),*final(remaining),load::projected(r))
        &&& forall|i:int| 0 <= i < log.len() ==> gnu_event::<P>(#[trigger] log[i])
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
