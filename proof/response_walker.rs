//! Compose the shared response drivers with the Unix adapter contracts.

use crate::bounds;
use crate::bounds::IncludeField;
use crate::command_drop;
use crate::file_identity::FileIdentity;
use crate::inheritance::{self, HookTarget, Table};
use crate::issue::{Cause, Contextual, GrammarError};
use crate::launch_channel::{self, ForkOrigin};
use crate::load::{self, FileError, Grammar, Loaded};
use crate::model::gnu_expansion::{
    ChildReads, Files, child_bytes, child_expands, comparable, installed_rewrite, native_rewrite,
    native_visits, rewritten_agrees, same_contents, staged_reopens, uses_original, visited,
    witness,
};
use crate::model::{self, Address, Registration, Words};
use crate::native_commit::{self, Call, Observations};
use crate::native_direct_output::PathIo;
use crate::native_pipes::{
    Command, Lease,
    native_parent::{self, CallerHooks},
};
use crate::observations::{self, History, Reply};
use crate::option::{Group, Kind};
use crate::path_coordinates::{self, ResolveError};
use crate::public_exec::Tool;
use crate::public_producer::submitted;
use crate::quoting::{
    double_quoted_lines, encoded_lines, gnu_represents, split_gnu, tujob_gnu as lexer, word_bytes,
};
use crate::read_budget::{self, FileEvent};
use crate::replay::{self, Args, Failure, Frame, Traversal};
use crate::response_diagnostic::{Category, Details, carries, category, literal};
use crate::response_open::RegularInput;
use crate::response_stage::descriptor_table;
use crate::staged::StageError;
use crate::staged::{self, OpenFile, Owners, owner_slots};
use crate::std_wait::io_errno;
use crate::supervised_command::{self as child_exec, Child};
use crate::supervision::Admission;
use crate::trace::{event, start};
use crate::unix_path::EMPTY_PATH_MESSAGE;
use core::ops::ControlFlow;
use std::io;
use std::{ffi::CStr, fs::File};
use vstd::prelude::*;
use vstd::string::StringSliceAdditionalSpecFns;

verus! {

// A decode or preparation failure can follow a successful, charged read.
spec fn parser_input<N:PathIo>(files:RegularInput<N>,log:Seq<load::Event>,before:usize,after:usize) -> bool {
    let i:int=if log.len()>0 && log.first() is Absolute {1} else {0};
    &&& files.events().len()>0 && !files.events()[0]->Path_0.contains(0u8) ==>
        forall|image:Seq<u8>| #[trigger] files.available(image) ==> (i<log.len() <==> image.len()<=before)
    &&& i<log.len() ==> (log[i] matches load::Event::Decode(bytes,_) &&
        bytes==files.events()[3]->Closed_0.accepted() && before==after+bytes.len() &&
        forall|image:Seq<u8>| #[trigger] files.stable(image) ==> bytes==image)
}

// Only failed resolution can stop a load before it attempts a read.
// A later decode or preparation error still releases the opened file.
proof fn finish_read<N:PathIo>(files:RegularInput<N>,path:Seq<u8>,
    t:load::LoadTrace,before:usize,after:usize,
)
    requires load::parsed(path,files.events(),t,before,after),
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

spec fn spelling(source:Option<&[u8]>) -> Option<Seq<u8>> {
    match source { Some(path) => Some(path@), None => None }
}

spec fn location(source:Option<Vec<u8>>) -> Option<Seq<u8>> {
    match source { Some(path) => Some(path@), None => None }
}

type Answer<'a,W> = io::Result<Group<'a,W>>;
type Classified<'a,W> = Result<(usize,Group<'a,W>),Contextual>;

}

verus! {
// A syntax chooses the value borrowed by a callback. Its projection
// into a trace is separate from the actual value passed to the editor.
pub(super) trait Vocabulary {
    type Word<'a>;
    spec fn relative() -> bool;
    fn file_relative() -> (r:bool)
        ensures r==Self::relative(), Self::gnu() ==> !r;
    spec fn gnu() -> bool;
    proof fn gnu_base() ensures Self::gnu() ==> !Self::relative();
    spec fn observed(word:&Self::Word<'_>) -> Words;
}

enum Rejection { Quoting, Replacement }
spec fn invalid(e:io::Error,reason:Rejection) -> bool {
    literal(e,Category::InvalidData,true,match reason {
        Rejection::Quoting => bounds::GNU_QUOTING_ERROR.spec_bytes(),
        Rejection::Replacement => bounds::GNU_REPLACEMENT_ERROR.spec_bytes(),
    })
}

struct Gnu;
impl Vocabulary for Gnu {
    type Word<'a> = &'a [u8];
    open spec fn relative() -> bool { false }
    fn file_relative() -> bool { bounds::gnu_file_relative() }
    open spec fn gnu() -> bool { true }
    proof fn gnu_base() {}
    open spec fn observed(word:&&[u8]) -> Words { seq![(*word)@] }
}
}

// The editor and the existing occurrence history stay together. The
// source-bound word call is the only way to borrow the callback or add
// a Word. Discarding a returned decision cannot erase the invocation.
mod callback {
    use super::*;
    verus! {
    // The actual editor stays callable on ordinary typed inputs. Only a
    // Continue requires another callable state. Error and break end the walk.
    pub(super) open spec fn ordinary<S:Vocabulary>(word:S::Word<'_>) -> bool {
        let shown = S::observed(&word);
        S::gnu() ==> shown.len()==1 && !observations::gnu_include(shown[0])
    }

    #[verifier::prophetic]
    pub(super) open spec fn called<F:FnMut(W)->EditResult,W>(before:F,after:F,word:W,result:EditResult) -> bool {
        exists|call:&mut F| *call==before && *final(call)==after && #[trigger] call.ensures((word,),result)
    }

    #[verifier::prophetic]
    pub(super) open spec fn stable<S:Vocabulary,F:FnMut(S::Word<'_>)->EditResult>(p:spec_fn(F)->bool) -> bool {
        &&& forall|call:&mut F,word:S::Word<'_>| p(*call) && ordinary::<S>(word) ==> #[trigger] call.requires((word,))
        &&& forall|state:F,next:F,word:S::Word<'_>,r:EditResult|
            p(state) && ordinary::<S>(word) && #[trigger] called(state,next,word,r)
                && (r matches Ok(replay::Edit::Keep | replay::Edit::Replace(..))) ==> p(next)
    }

    #[verifier::prophetic]
    pub(super) open spec fn admitted<S:Vocabulary,F:FnMut(S::Word<'_>)->EditResult>(edit:F) -> bool {
        exists|p:spec_fn(F)->bool| #[trigger] stable::<S,F>(p) && p(edit)
    }


    }
}
verus! {

// These calls take the grammar by reference. Their typed receipts are
// needed only until the caller has formed the corresponding observation.
enum FieldCall {
    Check(Seq<u8>,io::Result<()>),
    Scan(Seq<u8>,Option<u8>,usize,io::Result<Option<IncludeField>>),
    Spell(Seq<u8>,Option<u8>,Option<Seq<u8>>),
}

trait Fields: Vocabulary {
    spec fn permits(&self,call:FieldCall) -> bool;
    spec fn ordinary(word:Seq<u8>) -> bool;
    fn validate_replacement(&self,word:&[u8]) -> (r:io::Result<()>)
        ensures self.permits(FieldCall::Check(word@,r)), r is Ok ==> Self::ordinary(word@),
            Self::gnu() ==> (r is Ok) == !observations::gnu_include(word@);
    fn next_file(&self,input:&[u8],separator:Option<u8>,cursor:usize) -> (r:io::Result<Option<IncludeField>>)
        ensures self.permits(FieldCall::Scan(input@,separator,cursor,r)),
            Self::gnu() ==> plain_field(input@,separator,cursor,r);
    fn encode_file(&self,path:Vec<u8>,separator:Option<u8>) -> (r:Option<Vec<u8>>)
        ensures self.permits(FieldCall::Spell(path@,separator,spelling_vec(r))),
            Self::gnu() && separator is None && path.len()>0 ==> r == Some(path);
}

spec fn plain_field(input:Seq<u8>,sep:Option<u8>,cursor:usize,r:io::Result<Option<IncludeField>>) -> bool {
    &&& r is Ok
    &&& r matches Ok(Some(f)) ==> f.valid(cursor as int,input.len()) && f.decoded is None
        && f.next == f.span.end && bounds::field_range(input,sep,cursor as int,f.span.start as int,f.span.end as int)
    &&& r == Ok(None) ==> forall|i:int| cursor <= i < input.len() ==> Some(#[trigger] input[i]) == sep
    &&& sep is None && cursor < input.len() ==> (r matches Ok(Some(f)) && f.span.start == cursor && f.next == input.len())
}

impl Fields for Gnu {
    closed spec fn ordinary(word:Seq<u8>) -> bool { !observations::gnu_include(word) }
    closed spec fn permits(&self,call:FieldCall) -> bool {
        match call {
            FieldCall::Check(word,r) => match r {
                Ok(()) => Self::ordinary(word),
                Err(e) => !Self::ordinary(word) && invalid(e,Rejection::Replacement),
            },
            FieldCall::Scan(input,sep,cursor,r) => plain_field(input,sep,cursor,r),
            FieldCall::Spell(path,sep,r) => r == if path.len()==0 || (sep matches Some(b) && path.contains(b)) { None } else { Some(path) },
        }
    }
    fn validate_replacement(&self,word:&[u8]) -> io::Result<()> {
        match bounds::gnu_include(word) {
            Some(_) => Err(bounds::invalid_data(bounds::GNU_REPLACEMENT_ERROR)),
            None => Ok(()),
        }
    }
    fn next_file(&self,input:&[u8],separator:Option<u8>,cursor:usize) -> io::Result<Option<IncludeField>> {
        Ok(IncludeField::plain(input,separator,cursor))
    }
    fn encode_file(&self,path:Vec<u8>,separator:Option<u8>) -> Option<Vec<u8>> {
        bounds::encode_plain(path,separator)
    }
}

// An unsuccessful check cannot be explained by a deferred path error.
spec fn verdict<S:Fields>(syntax:&S,origin:Option<Seq<u8>>,word:Seq<u8>,checked:Result<(),Contextual>) -> bool {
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

spec fn spelling_vec(value:Option<Vec<u8>>) -> Option<Seq<u8>> {
    match value { Some(path) => Some(path@), None => None }
}

type Outcome = replay::ReplayResult;

#[verifier::prophetic]
spec fn root<I:Traversal>(args:Seq<Vec<u8>>, walker:I, frame:&Frame<'_>, bytes:usize) -> bool {
    let progress = walker.progress();
    &&& Frame::path(frame) is None
    &&& Frame::address(frame) == Seq::empty() && Frame::opened(frame) is None && I::base_path(frame) is None
    &&& Frame::words(frame) == word_bytes(args)
    &&& progress.bytes_left == bytes && progress.ready() && progress.input_origin is Some
    &&& progress.history == Seq::empty() && progress.owners.len() == 0
    &&& progress.root_words == Frame::words(frame)
}

spec fn empty_source(e:io::Error) -> bool {
    literal(e,Category::InvalidInput,false,EMPTY_PATH_MESSAGE.spec_bytes())
}

spec fn resolved(path:Seq<u8>,r:io::Result<Seq<u8>>,samples:load::DirectorySamples) -> bool {
    let result = path_coordinates::resolved_bytes(path,samples);
    let success = r matches Ok(p) && result==Some(Ok(p));
    if path.len()==0 {
        samples.len()==0 && result==Some(Err(ResolveError::EmptyPath))
            && (r matches Err(e) && empty_source(e))
    } else if load::absolute_path(path) {
        samples.len()==0 && success
    } else {
        samples.len()==1 && match samples[0] {
            Ok(_) => success,
            Err(n) => result==Some(Err(ResolveError::CurrentDirectory(n))) && (r matches Err(e) && io_errno(&e)==Some(n)),
        }
    }
}

spec fn gnu_event(event:load::Event) -> bool {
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
trait DecodeLaw: Vocabulary {
    spec fn valid(&self,event:load::Event) -> bool;
}

spec fn permitted<S:DecodeLaw>(syntax:&S,e:load::Event) -> bool {
    match e {
        load::Event::Absolute(spelling,r,delta) => resolved(spelling,r,delta),
        _ => syntax.valid(e) && (S::gnu() ==> gnu_event(e)),
    }
}

trait Decoder: DecodeLaw + Sized {

    fn decode(&self, contents:&[u8]) -> (r:io::Result<load::Words>)
        ensures permitted::<Self>(self,load::Event::Decode(contents@,match r { Ok(words) => Ok(word_bytes(words@)), Err(e)=>Err(e) }));

    fn prepare(&self,path:&[u8],words:&mut [Vec<u8>]) -> (r:io::Result<()>)
        ensures permitted::<Self>(self,load::Event::Prepare(path@,word_bytes(old(words)@),word_bytes(final(words)@),r)),
            final(words).len()==old(words).len();
}

impl DecodeLaw for Gnu {
    closed spec fn valid(&self,event:load::Event) -> bool { gnu_event(event) }
}

impl Decoder for Gnu {
    fn decode(&self, contents:&[u8]) -> (r:io::Result<load::Words>) {
        let invalid_input = || -> (e:io::Error) ensures invalid(e,Rejection::Quoting),
        { bounds::invalid_data(bounds::GNU_QUOTING_ERROR) };
        let r = split_gnu(contents).ok_or_else(invalid_input);
        proof { let out = r; if let Ok(words) = out { lexer::accepted(contents,words); } }
        r
    }

    fn prepare(&self,path:&[u8],words:&mut [Vec<u8>]) -> io::Result<()> {
        Ok(())
    }
}

// The last receipt says whether this load reached a user grammar call.
spec fn decoded(events:Seq<load::Event>) -> bool {
    events.len()>0 && (events.last() is Decode || events.last() is Prepare)
}

struct Decoding<'a,S:Decoder> {
    syntax:&'a S, log:Ghost<Seq<load::Event>>,
}

impl<'a,S:Decoder> Grammar for Decoding<'a,S> {
    type Origin = S;
    closed spec fn origin(&self) -> Self::Origin { *self.syntax }
    closed spec fn linked(&self) -> bool {
        forall|i:int| 0 <= i < self.log@.len() ==> permitted::<S>(self.syntax,#[trigger] self.log@[i])
    }
    closed spec fn events(&self) -> Seq<load::Event> { self.log@ }

    fn absolute(&mut self, spelling:&[u8]) -> (r:io::Result<Vec<u8>>) {
        let mut samples = Ghost(Seq::empty());
        let r = crate::unix_path::absolute_bytes(spelling,&mut samples);
        let ghost delta = samples@;
        let ghost returned = match &r { Ok(path) => Ok(path@), Err(e) => Err(*e) };
        proof {
            let expected = path_coordinates::resolved_bytes(spelling@,delta)->Some_0;
            path_coordinates::resolution_samples(spelling@,delta,expected);
            assert(resolved(spelling@,returned,delta));
        }
        self.log = Ghost(self.log@.push(load::Event::Absolute(spelling@,returned,delta)));
        assert(self.log@.first()==self.log@.last());
        r
    }

    fn decode(&mut self, contents:&[u8]) -> (r:io::Result<load::Words>) {
        let r = self.syntax.decode(contents);
        let ghost returned = r;
        self.log = Ghost(self.log@.push(load::Event::Decode(contents@,
            match returned { Ok(words) => Ok(word_bytes(words@)), Err(e) => Err(e) })));
        r
    }

    fn prepare(&mut self,path:&[u8],words:&mut [Vec<u8>]) -> (r:io::Result<()>) {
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
    spec fn grouping(&self,tail:Words,source:Option<Seq<u8>>,answer:Answer<'_,Self::Word<'_>>) -> bool;
    fn next<'w>(&self,words:&'w [Vec<u8>],source:Option<&[u8]>) -> (r:Answer<'w,Self::Word<'w>>)
        requires words.len()>0,
        ensures self.grouping(word_bytes(words@),spelling(source),r),
            Self::gnu() ==> (r matches Ok(group) && gnu_group::<Self>(words@[0]@,group));
}

impl Classify for Gnu {
    closed spec fn grouping(&self,tail:Words,source:Option<Seq<u8>>,answer:Answer<'_,&[u8]>) -> bool {
        tail.len()>0 && (answer matches Ok(group) && gnu_group::<Self>(tail[0],group))
    }
    fn next<'w>(&self,words:&'w [Vec<u8>],_source:Option<&[u8]>) -> Answer<'w,&'w[u8]> {
        Ok(bounds::gnu_group(words))
    }
}

fn classify<'w,S:Classify>(syntax:&S,frame:&'w Frame<'_>,index:usize,
    Ghost(root):Ghost<Words>,Ghost(log):Ghost<History>,
) -> (r:Classified<'w,S::Word<'w>>)
    requires index < frame.args@.len(),
        replay::group_input(log,root,frame.at@,index as int,
            word_bytes(frame.args@).skip(index as int),spelling_vec(frame.source)),
    ensures grouped(syntax,root,log,frame.at@,index as int,r),
        r matches Ok((next,group)) ==> index < next <= frame.args@.len() && next == index + group.words,
        S::gnu() ==> {
            let reply = replay::group_reply(frame.at@,index as int,r);
            &&& r matches Ok((next,group)) && next == index + 1 && gnu_group::<S>(frame.args@[index as int]@,group)
            &&& observations::gnu_reply(log.push(reply),root,reply)
            &&& observations::original(log.push(reply),root,frame.at@,index as int) == Some(frame.args@[index as int]@)
        },
{
    let words = replay::args_slice(&frame.args);
    let source = frame.source();
    let tail = &words[index..];
    let answer = syntax.next(tail,source);
    let ghost observed = answer;
    let r = replay::classify_group(index,words.len(),source,answer);
    proof {
        assert(tail@ =~= frame.args@.skip(index as int));
        assert(word_bytes(tail@) =~= word_bytes(frame.args@).skip(index as int));
        assert(replay::admitted_group(index as int,frame.args@.len(),spelling(source),observed,r));
        if S::gnu() {
            let input = observations::source(log,root,frame.at@)->Some_0;
            let i = index as int;
            assert(input.skip(i)[0] == word_bytes(frame.args@).skip(i)[0]);
            assert(tail@[0] == frame.args@[i]);
            let reply = replay::group_reply(frame.at@,index as int,r);
            observations::preserve_source(log,log.push(reply),root,frame.at@);
        }
    }
    r
}

spec fn received<N:PathIo,S:Decoder>(
    syntax:&S,files:RegularInput<N>,path:Seq<u8>,before:usize,after:usize,
    receipt:Seq<load::Event>,result:load::Report,data:Option<load::Input>,
) -> bool {
    let log = receipt;
    &&& parser_input(files,log,before,after)
    &&& if S::relative() && files.events().len()==0 { files.origin()==files.actor() } else { files.recorded() }
    &&& load::loaded(S::relative(),path,files.events(),log,before,after,result)
    &&& forall|i:int| 0 <= i < log.len() ==> permitted::<S>(syntax,#[trigger] log[i])
    &&& data == if result is Ok { Some(load::input(files.events(),log)) } else { None }
}

#[verifier::opaque]
spec fn read_data<N:PathIo>(files:RegularInput<N>,receipt:Seq<load::Event>,r:Loaded) -> Option<load::Input> {
    if r is Ok { Some(load::input(files.events(),receipt)) } else { None }
}

fn read<N:PathIo,S:Decoder>(
    files:&mut RegularInput<N>,syntax:&S,spelling:&[u8],remaining:&mut usize,
) -> (reply:(Loaded,Ghost<Seq<load::Event>>))
    requires old(files).events().len() == 0, old(files).stream_bound(),
    ensures final(files).origin() == old(files).origin(), final(files).restored(), final(files).stream_bound(), {
        let (r,receipt) = reply;
        let data = read_data(*final(files),receipt@,r);
        &&& *final(remaining)<=*old(remaining)
        &&& received::<N,S>(syntax,*final(files),spelling@,*old(remaining),*final(remaining),
            receipt@,load::projected(r),data)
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
    let mut grammar = Decoding::<S> { syntax, log:Ghost(Seq::empty()) };
    let r = load::run(files,&mut grammar,spelling,relative,remaining);
    let ghost returned = r;
    let ghost log = grammar.events();
    proof {
        reveal(read_data);
        let reads = files.events();
        assert(forall|i:int| 0 <= i < log.len() ==> permitted::<S>(syntax,#[trigger] log[i]));
        let t = start(log,load::projected(r));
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
        if S::gnu() {
            assert(forall|i:int| 0 <= i < log.len() ==> gnu_event(#[trigger] log[i]));
            if let Ok((path,words)) = returned {
                let data = load::input(reads,log);
                assert(event(t) == log[0]);
                let bytes = log[0]->Decode_0;
                assert(read_budget::read_result(reads,spelling@,*old(remaining),*remaining,Ok(bytes)));
                assert(reads[3] matches FileEvent::Closed(file) && file.accepted()==bytes);
                assert(log[1] matches load::Event::Prepare(source,original,prepared,Ok(())) &&
                    source == path@ && original == data.decoded && prepared == data.prepared);
                assert(gnu_event(log[0]) && gnu_event(log[1]));
                assert(lexer::decoded(data.contents,data.decoded));
                lexer::decoded_tokens(data.contents,data.decoded);
                assert(load::child_input(data,false,spelling@,path@,word_bytes(words@),*old(remaining),*remaining));
            }
        }
    }
    (r,Ghost(grammar.events()))
}

trait Codec: Vocabulary {
    spec fn label() -> Seq<u8>;
    spec fn accepts(&self,word:Seq<u8>,answer:bool) -> bool;
    // A particular encoder chooses a spelling. The traversal needs its meaning.
    spec fn produces(&self,words:Words,bytes:Seq<u8>) -> bool;
    spec fn encoding() -> spec_fn(Words,Seq<u8>)->bool;

    fn staged_name() -> (name:&'static CStr) ensures crate::installed_open::label(name) == Self::label();
    fn can_encode(&self,word:&Vec<u8>) -> (r:bool) ensures self.accepts(word@,r);
    fn encode(&self,words:&[Vec<u8>]) -> (bytes:Vec<u8>)
        requires forall|i:int| 0 <= i < words.len() ==> self.accepts(#[trigger] words@[i]@,true),
        ensures self.produces(word_bytes(words@),bytes@), (Self::encoding())(word_bytes(words@),bytes@);
}

impl Codec for Gnu {
    closed spec fn label() -> Seq<u8> { b"gnu-response"@ }
    closed spec fn accepts(&self,word:Seq<u8>,answer:bool) -> bool { answer == !word.contains(0) }
    closed spec fn produces(&self,words:Words,bytes:Seq<u8>) -> bool { bytes == encoded_lines(words) }
    closed spec fn encoding() -> spec_fn(Words,Seq<u8>)->bool { |argv:Words,bytes:Seq<u8>| gnu_represents(bytes,argv) }

    fn staged_name() -> &'static CStr { bounds::GNU_STAGED_NAME }
    fn can_encode(&self,word:&Vec<u8>) -> bool { bounds::nul_free(word.as_slice()) }
    fn encode(&self,words:&[Vec<u8>]) -> Vec<u8> { double_quoted_lines(words) }
}

// Every successful GNU read can be rendered. Decoding this spelling
// preserves the words and rendering them again gives the identical bytes.
proof fn gnu_normal_form(
    gnu:&Gnu,input:&[u8], first:load::Words, words:&[Vec<u8>],
    bytes:Vec<u8>, text:&[u8], reply:io::Result<load::Words>,
)
    requires <Gnu as Decoder>::decode.ensures((gnu,input),Ok(first)), first@ == words@,
    ensures
        <Gnu as Codec>::encode.requires((gnu,words)),
        <Gnu as Codec>::encode.ensures((gnu,words),bytes) && text@ == bytes@ &&
            <Gnu as Decoder>::decode.ensures((gnu,text),reply) ==>
            (reply matches Ok(again) && word_bytes(again@) == word_bytes(words@)
                && encoded_lines(word_bytes(again@)) == bytes@ && lexer::tokens(bytes@) == lexer::tokens(input@)),
{
    let argv = word_bytes(words@);
    lexer::decoded_tokens(input@,argv);
    assert forall|i:int| 0 <= i < words.len() implies gnu.accepts(#[trigger] words@[i]@,true) by {
        assert(argv[i] == words@[i]@);
    }
    if <Gnu as Codec>::encode.ensures((gnu,words),bytes) {
        lexer::encoded_tokens(bytes@,argv);
    }
}

spec fn accepted_words<S:Codec>(syntax:&S,words:Words,end:int) -> bool {
    forall|i:int| 0<=i<end ==> syntax.accepts(#[trigger] words[i],true)
}

type StageResult = Result<Registration,(Address,nat,Words,FileError<StageError>)>;

spec fn stored_file<K:PathIo,S:Codec>(
    syntax:&S,start:&K,log:History,before:&K,after:&K,
    prior:Seq<File>, retained:Seq<File>,path:Seq<u8>, stage:StageResult,
) -> bool {
    let reported = |n,image| image_returned(start,before,prior,log,S::gnu(),n,image);
    let encoded = |words:Words,bytes:Seq<u8>| reported(words.len(),Some(bytes))
        && syntax.produces(words,bytes) && (S::encoding())(words,bytes);
    match stage {
        Ok(reg) => {
            let image = reg.image;
            let owner = retained.last();
            &&& accepted_words(syntax,image.words,image.words.len() as int) && encoded(image.words,image.bytes)
            &&& model::backs(owner,image)
            &&& exists|name:&CStr| staged::registered(before,after,name,prior,retained,image.bytes,image.path)
                && #[trigger] crate::installed_open::label(name)==S::label()
        },
        Err((_,_,words,error)) => error.path@ == path && retained == prior && match error.source {
            StageError::Word(i) => *after == *before && i < words.len() && accepted_words(syntax,words,i as int)
                && syntax.accepts(words[i as int],false) && reported(i as nat+1,None),
            StageError::Store(e) => accepted_words(syntax,words,words.len() as int) && exists|label:&CStr,bytes:Seq<u8>|
                #[trigger] staged::store_error(before,after,label,Some(bytes),e) && crate::installed_open::label(label) == S::label() && encoded(words,bytes),
        },
    }
}

// Capture the cause at the operation that can fail. Only an editor can
// stop the walk. Other failures reach the caller with their original cause.
spec fn observed_failure<T,C>(reply:Result<T,C>,tag:spec_fn(C)->Cause) -> Option<Failure> {
    match reply { Ok(_) => None, Err(e) => Some(Failure::Error(tag(e))) }
}

// Observe the returning edit once, including files owned by a replacement.
// The actual owned files supply their bindings. A private response stage
// can be reopened on a separate slot but cannot be offered as its owner.
spec fn editor_returned<K:PathIo>(prior:&K,after:&K,
    log:History,live:Seq<File>,offered:Seq<File>,
) -> bool {
    &&& native_commit::retains(prior,after)
    &&& after.history() == prior.history().push((Call::EditorReturned(log.len()+1),native_commit::Reply::Done))
    &&& held(log,prior) ==> held(log,after)
    &&& occupied(live,prior) ==> occupied(live,after)
    &&& occupied(offered,after)
    &&& owner_slots(offered).no_duplicates()
    &&& owner_slots(live).to_set().disjoint(owner_slots(offered).to_set())
}

// A returning extension may change unrelated slots and the flags of
// caller-owned files. Ownership protects occupancy. Private registrations
// additionally preserve the actual binding and close-on-exec flag.
spec fn checkpoint<K:PathIo>(before:&K,after:&K,log:History,live:Seq<File>,call:Call) -> bool {
    &&& native_commit::retains(before,after)
    &&& after.history() == before.history().push((call,native_commit::Reply::Done))
    &&& held(log,before) ==> held(log,after)
    &&& occupied(live,before) ==> occupied(live,after)
}

// Partial move of Walker.files leaves syntax and edit to drop in field
// order. Each returning destructor sees the private bindings intact.
spec fn scope_end<K:PathIo>(before:&K,after:&K,log:History,live:Seq<File>) -> bool {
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

trait Syntax: Classify + Decoder + Fields + Codec {}
impl<S:Classify+Decoder+Fields+Codec> Syntax for S {}

// A user classifier can run a tool. Observe the table again on return.
// The grammar's own effects are opaque, and Rust ownership still protects
// the retained vector. The built-in grammar needs no such observation.
spec fn grammar_returned<K:PathIo>(before:&K,after:&K,live:Seq<File>,log:History,reply:Reply,pure:bool) -> bool {
    if pure { *before==*after }
    else { checkpoint(before,after,log,live,Call::GrammarReturned(log.len()+1,reply)) }
}

spec fn image_returned<K:PathIo>(before:&K,ready:&K,live:Seq<File>,log:History,
    gnu:bool,n:nat,image:Option<Seq<u8>>) -> bool {
    if gnu { *before==*ready }
    else { checkpoint(before,ready,log,live,Call::ImageReturned(log.len()+1,n,image)) }
}

// The callback has transferred the proposal before validation. A NUL
// short-circuits the grammar and so cannot consume an external reply.
spec fn validation<K:PathIo>(before:&K,after:&K,live:Seq<File>,log:History,
    gnu:bool,word:Seq<u8>,accepted:bool) -> bool {
    if gnu || word.contains(0) { *before==*after }
    else { checkpoint(before,after,log,live,Call::ValidationReturned(log.len(),word,accepted)) }
}

trait Inputs<K:PathIo>: Sized {
    fn after_syntax<S:Vocabulary>(&mut self,storage:&mut K,syntax:S,
        live:&Owners<File>,log:Ghost<History>)
        ensures checkpoint(old(storage),final(storage),log@,live.0@,Call::GrammarDropped(log@.len())),
            S::gnu() ==> descriptor_table(final(storage))==descriptor_table(old(storage));

    fn after_editor_drop<S:Vocabulary,F:FnMut(S::Word<'_>)->EditResult>(
        &mut self,storage:&mut K,live:&Owners<File>,editor:F,log:Ghost<History>)
        ensures checkpoint(old(storage),final(storage),log@,live.0@,Call::EditorDropped(log@.len()));

    fn after_grammar<S:Vocabulary>(&mut self,storage:&mut K,syntax:&S,
        live:&Owners<File>,log:Ghost<History>,called:Ghost<bool>)
        requires log@.len()>0, log@.last() is Read ||
            (called@ && (log@.last() is Group || log@.last() is Field || log@.last() is Encode)),
        ensures grammar_returned(old(storage),final(storage),live.0@,log@.drop_last(),log@.last(),S::gnu() || !called@);

    fn after_image<S:Codec>(&mut self,storage:&mut K,syntax:&S,
        live:&Owners<File>,prior:Ghost<History>,n:Ghost<nat>,image:&Result<Vec<u8>,usize>)
        ensures image_returned(old(storage),final(storage),live.0@,prior@,S::gnu(),n@,match *image { Ok(b) => Some(b@), Err(_) => None });

    fn after_validation<S:Fields>(&mut self,storage:&mut K,syntax:&S,
        live:&Owners<File>,log:Ghost<History>,check:Ghost<Option<(Seq<u8>,Result<(),Contextual>)>>)
        ensures match check@ {
            Some((word,result)) => validation(old(storage),final(storage),live.0@,log@,S::gnu(),word,result is Ok),
            None => *final(storage) == *old(storage) && *final(self) == *old(self),
        };

    // Named Rust and Linux boundary. The replacement, typed word and
    // editor's own state give no access to an internal stage's File owner.
    fn after_editor(&mut self,storage:&mut K,log:Ghost<History>,
        live:Ghost<Seq<File>>,offered:Ghost<Seq<File>>)
        ensures editor_returned(old(storage),final(storage),log@,live@,offered@);
}

type EditResult = io::Result<replay::Edit>;

struct Walker<D:Inputs<K>,K:PathIo,F,S:Vocabulary> {
    native: replay::Walker<S,F>,
    inputs: D,
    reader: RegularInput<K>,
    start: Ghost<(K,usize,F)>,
    receipts: Receipts<K,F,S>,
    rejection: Ghost<Option<Contextual>>,
}

// The native step for each reply starts where its predecessor ended.
// Returning user grammar calls can change unrelated slots. The other cases
// retain only the observations needed to explain their own transition.
struct Start<K,F,S> { io:K,left:usize,editor:F,syntax:S,root:Words }

struct Point<K:PathIo,F> {
    editor: F,
    io: K,
    owners: Seq<File>,
    left: usize,
}

enum Action<K:PathIo,S:Vocabulary> {
    // A logical snapshot. The executable word still borrows its frame.
    Group(Classified<'static,S::Word<'static>>,Address,int),
    Scan(Address,int,int,Result<Option<IncludeField>,Contextual>),
    Encode(Address,int,int,Seq<u8>,Option<Seq<u8>>),
    Read(RegularInput<K>,Seq<load::Event>,Loaded,Address,Seq<u8>),
    Edit(K,EditResult,Option<Result<(),Contextual>>,(Address,int,S::Word<'static>)),
    Stage(K,int,StageResult),
}

impl<K:PathIo,S:Vocabulary> Action<K,S> {
    spec fn reply(self) -> Reply {
        match self {
            Self::Group(r,at,i) => replay::group_reply(at,i,r),
            Self::Scan(at,i,cursor,r) => Reply::Field(at,i,cursor,match r { Ok(field) => Ok(field), Err(_) => Err(()) }),
            Self::Encode(at,i,cursor,path,r) => Reply::Encode(at,i,cursor,path,r),
            Self::Read(files,receipt,r,at,path) => Reply::Read(at,path,read_data(files,receipt,r)),
            Self::Edit(_,decision,_,(at,i,word)) => {
                let proposal: Result<Option<Vec<u8>>, Failure> =
                    replay::project_proposal(decision);
                replay::word_reply(at,i,S::observed(&word),proposal)
            },
            Self::Stage(_,_,Ok(reg)) => Reply::Stage(reg),
            Self::Stage(_,_,Err((at,..))) => Reply::FailedStage(at),
        }
    }
}

type Step<K,F,S> = (Action<K,S>,Point<K,F>);
type Steps<K,F,S> = Seq<Step<K,F,S>>;

spec fn observed<K:PathIo,F,S:Vocabulary>(step:Step<K,F,S>) -> Reply {
    step.0.reply()
}

struct Receipts<K:PathIo,F,S:Vocabulary> {
    root: Ghost<Words>,
    steps: Ghost<Steps<K,F,S>>,
}

impl<K:PathIo,F,S:Vocabulary> Receipts<K,F,S> {
    spec fn log(&self) -> History { replies(self.steps@) }

    #[verifier::type_invariant]
    spec fn valid(&self) -> bool { S::gnu() ==> observations::gnu_profile(self.log(),self.root@) }

    fn new(root:Ghost<Words>) -> (r:Self)
        ensures r.root==root, r.steps@==Seq::empty(), r.log()==Seq::empty(),
    {
        proof {
            reveal(replies);
            assert(replies::<K,F,S>(Seq::empty()) =~= Seq::empty());
        }
        Self { root, steps:Ghost(Seq::empty()) }
    }

    fn append(&mut self, value:Ghost<Step<K,F,S>>)
        requires S::gnu() ==> observations::gnu_reply(old(self).log().push(observed(value@)),old(self).root@,observed(value@)),
        ensures final(self).root == old(self).root,
            final(self).steps@ == old(self).steps@.push(value@),
            final(self).log() == old(self).log().push(observed(value@)),
    {
        proof {
            use_type_invariant(&*self);
            append_reply::<K,F,S>(self.steps@,value@);
            if S::gnu() { observations::checked_append(self.log(),self.root@,observed(value@)); }
        }
        self.steps = Ghost(self.steps@.push(value@));
    }
}

#[verifier::opaque]
spec fn replies<K:PathIo,F,S:Vocabulary>(steps:Steps<K,F,S>) -> History {
    steps.map_values(|entry:Step<K,F,S>| observed(entry))
}

proof fn append_reply<K:PathIo,F,S:Vocabulary>(steps:Steps<K,F,S>,value:Step<K,F,S>)
    ensures replies(steps.push(value))==replies(steps).push(observed(value)),
{
    reveal(replies);
    assert(replies(steps.push(value)) =~= replies(steps).push(observed(value)));
}

// Only a callback can request a stop. A primitive error retains that
// occurrence's own diagnostic. An unrepresentable rebase can be deferred.
spec fn halt<K:PathIo,S:Vocabulary>(action:Action<K,S>) -> Option<Failure> {
    match action {
        Action::Group(r,..) => observed_failure(r,|e| Cause::Grammar(e)),
        Action::Scan(_,_,_,r) => observed_failure(r,|e| Cause::Grammar(e)),
        Action::Encode(..) => None,
        Action::Read(_,_,r,..) => observed_failure(r,|e| Cause::Load(e)),
        Action::Stage(_,_,r) => observed_failure(r,|(at,depth,words,e)| Cause::Stage(e)),
        Action::Edit(_,decision,review,..) => match replay::project_proposal(decision) {
            Err(stop) => Some(stop),
            Ok(_) => match review {
                Some(checked) => observed_failure(checked,|e| Cause::Grammar(e)),
                None => None,
            },
        },
    }
}

spec fn advances<K:PathIo,S:Vocabulary>(action:Action<K,S>) -> bool {
    halt(action) is None
}

spec fn at<K:PathIo,F,S:Vocabulary>(steps:Steps<K,F,S>,start:Start<K,F,S>,i:int) -> Point<K,F> {
    if i == 0 { Point { editor:start.editor, io:start.io, owners:Seq::empty(), left:start.left } }
    else { steps[i-1].1 }
}

spec fn classified_word<K:PathIo,F,S:Vocabulary>(steps:Steps<K,F,S>,i:int) -> Option<S::Word<'static>> {
    if 0<i<=steps.len() {
        match steps[i-1].0 {
            Action::Group(Ok((_,Group {kind:Kind::Word(word),..})),..) => Some(word),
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
    r:Classified<'_,S::Word<'_>>) -> bool {
    observations::source(log,root,at) matches Some(args) && 0<=i<args.len() && {
        let source = observations::origin(log,at);
        exists|answer:Answer<'_,S::Word<'_>>| #[trigger] syntax.grouping(args.skip(i),source,answer)
            && replay::admitted_group(i,args.len(),source,answer,r)
    }
}

spec fn scanned<S:Fields>(syntax:&S,log:History,at:Address,i:int,cursor:int,answer:io::Result<Option<IncludeField>>) -> bool {
    crate::paths::operand(log,at,i) matches Some((input,sep)) && 0<=cursor<=input.len()
        && syntax.permits(FieldCall::Scan(input,sep,cursor as usize,answer))
}

spec fn word_group(log:History,at:Address,i:int) -> bool {
    &&& log.len()>0
    &&& log.last() matches Reply::Group(address,key,Some((_,_,observations::Shape::Word))) && address==at && key==i
}

spec fn receives_word<K:PathIo,F,S:Vocabulary>(
    steps:Steps<K,F,S>,i:int,action:Action<K,S>,
) -> bool {
    action matches Action::Edit(_,_,_,(_,_,word)) ==> classified_word(steps,i) == Some(word)
}

#[verifier::prophetic]
spec fn transition<K:PathIo,
    F:FnMut(S::Word<'_>)->EditResult,S:Syntax>(
    syntax:&S,root:Words,log:History,reply:Reply,before:Point<K,F>,action:Action<K,S>,after:Point<K,F>,
) -> bool {
    &&& reply == action.reply()
    &&& native_commit::retains(&before.io,&after.io)
    &&& held(log,&before.io)
    &&& !(reply is Read) ==> before.left == after.left
    &&& !(reply is Word) ==> before.editor == after.editor
    &&& match action {
        Action::Group(r,addr,i) => {
            &&& before.owners == after.owners
            &&& grouped(syntax,root,log,addr,i,r)
            &&& grammar_returned(&before.io,&after.io,before.owners,log,reply,S::gnu())
        },
        Action::Scan(at,i,cursor,r) => before.owners == after.owners
            && grammar_returned(&before.io,&after.io,before.owners,log,reply,S::gnu())
            && match r {
                Ok(field) => scanned(syntax,log,at,i,cursor,Ok(field)),
                Err((p,GrammarError::Field(e))) => location(p)==observations::origin(log,at) && scanned(syntax,log,at,i,cursor,Err(e)),
                _ => false,
            },
        Action::Encode(at,i,_,path,value) => before.owners == after.owners
            && grammar_returned(&before.io,&after.io,before.owners,log,reply,S::gnu())
            && (crate::paths::operand(log,at,i) matches Some((_,sep)) && syntax.permits(FieldCall::Spell(path,sep,value))),
        Action::Read(files,receipt,result,_,path) => {
            let data = read_data(files,receipt,result);
            &&& crate::paths::follows(log,reply,S::relative())
            &&& files.origin() == before.io
            &&& grammar_returned(&files.actor(),&after.io,before.owners,log,reply,S::gnu() || !decoded(receipt))
            &&& files.restored() && files.stream_bound() && before.owners == after.owners
            &&& received::<K,S>(syntax,files,path,before.left,after.left,receipt,load::projected(result),data)
            &&& match load::projected(result) {
                Ok(pair) => data matches Some(input) && pair == (input.source,input.prepared),
                Err(e) => data is None && ((!S::relative() || load::absolute_path(path)) ==> e.0 == path),
            }
        },
        Action::Edit(mid,decision,review,(addr,i,word)) => {
            let added = replay::transferred(decision);
            &&& word_group(log,addr,i)
            &&& callback::called(before.editor,after.editor,word,decision)
            &&& after.owners == before.owners + added
            &&& editor_returned(&before.io,&mid,log,before.owners,added)
            &&& held(log,&after.io)
            &&& (review is Some) == (decision matches Ok(replay::Edit::Replace(..)))
            &&& review is None ==> mid == after.io
            &&& review matches Some(checked) ==> {
                let full = log.push(reply);
                &&& replay::replacement(full) matches Some((origin,raw)) && verdict(syntax,origin,raw,checked) &&
                    validation(&mid,&after.io,after.owners,full,S::gnu(),raw,checked is Ok)
            }
        },
        Action::Stage(ready,entered,stage) => {
            let path = log[entered-1]->Read_2->Some_0.source;
            let (at,depth,words) = match stage {
                Ok(reg) => (reg.address,reg.depth,reg.image.words),
                Err((at,depth,words,_)) => (at,depth,words),
            };
            &&& replay::staged_arguments(log,entered,at,path,words,depth,S::relative())
            &&& stored_file(syntax,&before.io,log,&ready,&after.io,before.owners,after.owners,path,stage)
        },
    }
}

#[verifier::prophetic]
spec fn trace<K:PathIo,
    F:FnMut(S::Word<'_>)->EditResult,S:Syntax>(
    steps:Steps<K,F,S>, log:History, start:Start<K,F,S>, end:Point<K,F>,
) -> bool {
    &&& log.len() == steps.len() && log == replies(steps) && at(steps,start,log.len() as int)==end
    &&& native_commit::retains(&start.io,&end.io)
    &&& valid_owners(end.owners,&end.io)
    &&& forall|i:int| 0<=i<log.len() ==> {
        &&& transition::<K,F,S>(&start.syntax,start.root,log.take(i),#[trigger] log[i],at(steps,start,i),steps[i].0,steps[i].1)
        &&& receives_word(steps,i,steps[i].0)
        &&& i+1<log.len() ==> advances(steps[i].0)
    }
}

proof fn encoded_stages<K:PathIo,
    F:FnMut(S::Word<'_>)->EditResult,S:Syntax>(
    steps:Steps<K,F,S>, log:History, start:Start<K,F,S>, end:Point<K,F>,
)
    requires trace::<K,F,S>(steps,log,start,end),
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
            assert(transition::<K,F,S>(&start.syntax,start.root,prefix,log[i],before,action,after));
            assert(action matches Action::Stage(_,_,Ok(_)));
        }
    }
}

spec fn occupied<K:PathIo>(files:Seq<File>,io:&K) -> bool {
    staged::occupied(files,descriptor_table(io))
}

spec fn valid_owners<K:PathIo>(files:Seq<File>,io:&K) -> bool {
    occupied(files,io) && owner_slots(files).no_duplicates()
}

proof fn owners_join<K:PathIo>(left:Seq<File>,right:Seq<File>,io:&K)
    requires valid_owners(left,io), valid_owners(right,io),
        owner_slots(left).to_set().disjoint(owner_slots(right).to_set()),
    ensures valid_owners(left+right,io),
{
    let a = owner_slots(left);
    let b = owner_slots(right);
    assert(owner_slots(left+right) =~= a+b);
    assert forall|i:int,j:int| 0<=i<a.len() && 0<=j<b.len() implies a[i]!=b[j] by {
        assert(a.to_set().contains(a[i]));
        assert(b.to_set().contains(b[j]));
    }
    vstd::seq_lib::lemma_no_dup_in_concat(a,b);
    assert forall|i:int| 0<=i<(left+right).len() implies {
        let file = #[trigger] (left+right)[i];
        &&& file.slot() <= i32::MAX
        &&& descriptor_table(io).contains_key(file.slot())
        &&& descriptor_table(io)[file.slot()].description == file.description()
    } by {
        if i<left.len() { assert((left+right)[i] == left[i]); }
        else { assert((left+right)[i] == right[i-left.len()]); }
    }
}

proof fn preserve_inputs<K:PathIo,
    F:FnMut(S::Word<'_>)->EditResult,S:Syntax>(
    syntax:&S,root:Words,prior:History,before:Point<K,F>,action:Action<K,S>,after:Point<K,F>,
)
    requires valid_owners(before.owners,&before.io),
        transition::<K,F,S>(syntax,root,prior,action.reply(),before,action,after),
    ensures valid_owners(after.owners,&after.io),
{
    match action {
        Action::Edit(mid,decision,..) => {
            owners_join(before.owners,replay::transferred(decision),&mid);
        },
        Action::Read(files,..) => {
            assert(descriptor_table(&before.io)==descriptor_table(&files.actor()));
            assert(occupied(before.owners,&files.actor()));
        },
        Action::Stage(ready,_,Ok(_)) => {
            let owner = after.owners.last();
            assert(occupied(before.owners,&ready));
            assert(!owner_slots(before.owners).contains(owner.slot()));
            assert(owner_slots(after.owners) =~= owner_slots(before.owners).push(owner.slot()));
        },
        _ => {},
    }
}

// An internal rejection can follow a successful primitive. Otherwise
// the result is fixed by the last action, even for nondeterministic syntax.
spec fn failure<K:PathIo,F,S:Vocabulary>(steps:Steps<K,F,S>,fault:Failure) -> bool {
    match if steps.len()>0 { halt(steps.last().0) } else { None } {
        Some(observed) => fault == observed,
        None => fault matches Failure::Error(Cause::Grammar((_,reason))) &&
            (reason is Depth || reason is InvalidPath || reason is InvalidRebase || reason is InvalidSpan),
    }
}

// Recover the operand from the group that introduced it. The generic
// walker need only carry the group and the cursor, for every syntax.
proof fn gnu_operand(log:History,root:Words,at:Address,i:int)
    requires observations::gnu_profile(log,root), crate::paths::operand(log,at,i) is Some,
    ensures (observations::original(log,root,at,i) matches Some(raw) &&
        observations::gnu_include(raw) && crate::paths::operand(log,at,i)==Some((raw.skip(1),None))),
{
    let key=(at,observations::Site::Group(i));
    let keys=observations::keys(log);
    keys.index_of_first_ensures(key);
    let j=keys.index_of_first(key)->Some_0;
    assert(log[j].key()==key);
}

// On a failed walk the final observation identifies which file or word
// failed. No later callback, file lookup or stage can appear in this log.
spec fn stopped_at<S:Classify+Fields>(log:History,root:Words,fault:Failure,syntax:&S) -> bool {
    let gnu = S::gnu();
    let relative = S::relative();
    match fault {
        Failure::Stopped | Failure::Error(Cause::Callback(_)) =>
            log.len() > 0 && (log.last() matches Reply::Word(_,_,word) && word.replacement is None),
        Failure::Error(Cause::Load(e)) =>
            log.len() > 0 && (log.last() matches Reply::Read(_,path,None) && ((!relative || load::absolute_path(path)) ==> e.path@ == path)),
        Failure::Error(Cause::Stage(e)) =>
            log.len() > 0 && (log.last() matches Reply::FailedStage(at) &&
                (observations::child_input(log,at) matches Some(input) && input.source == e.path@)),
        Failure::Error(Cause::Grammar((path,GrammarError::Depth))) =>
            path matches Some(p) && (gnu ==> observations::pending_include(log,root,p@)) &&
                (crate::paths::request(log,relative) matches Some((_,target)) && target==p@),
        Failure::Error(Cause::Grammar((path,reason))) if !gnu => match reason {
            GrammarError::InvalidGroup | GrammarError::Group(_) => log.len()>0 && (log.last() matches Reply::Group(at,i,None) &&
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
        Failure::Error(Cause::Grammar((path,reason))) =>
            replay::replacement(log) matches Some((at,raw)) && location(path)==at &&
                if raw.contains(0) { reason is Nul } else {
                    observations::gnu_include(raw) && (reason matches GrammarError::Replacement(e) && syntax.permits(FieldCall::Check(raw,Err(e))))
                },
    }
}

impl<D:Inputs<K>,K:PathIo,
     F:FnMut(S::Word<'_>)->EditResult,S:Syntax> Walker<D,K,F,S> {
    spec fn log(&self) -> History { self.receipts.log() }

    fn finish_scope(mut self) -> (r:(K,Owners<File>))
        ensures occupied(self.native.files.0@,&self.reader.storage) ==> occupied(r.1.0@,&r.0), S::gnu() ==> observations::gnu_profile(self.log(),self.receipts.root@),
            scope_end(&self.reader.storage,&r.0,self.log(),self.native.files.0@), r.1==self.native.files,
    {
        proof { use_type_invariant(&self.receipts); }
        let ghost log = self.log();
        let ghost before=self.reader.storage;
        self.inputs.after_syntax(&mut self.reader.storage,self.native.syntax,&self.native.files,Ghost(log));
        let ghost mid=self.reader.storage;
        self.inputs.after_editor_drop::<S,F>(&mut self.reader.storage,&self.native.files,self.native.editor,Ghost(log));
        proof {
            native_commit::retain(&before,&mid,&self.reader.storage);
            assert(self.reader.storage.slots_at(before.history().len() as int + 1)==native_commit::current_slots(&mid));
        }
        (self.reader.storage,self.native.files)
    }

    spec fn origin(&self) -> Start<K,F,S> {
        Start { io:self.start@.0,left:self.start@.1,editor:self.start@.2,syntax:self.native.syntax,root:self.receipts.root@ }
    }

    spec fn point(&self) -> Point<K,F> {
        Point { editor:self.native.editor, io:self.reader.storage, owners:self.native.files.0@, left:self.native.remaining }
    }

    // Only a structural rejection has no operation of its own in the log.
    spec fn fault(&self) -> Option<Failure> {
        if let Some(reason) = self.rejection@ {
            Some(Failure::Error(Cause::Grammar(reason)))
        } else if self.receipts.steps@.len()>0 { halt(self.receipts.steps@.last().0) } else { None }
    }

    #[verifier::spinoff_prover]
    fn record(&mut self,Ghost(action):Ghost<Action<K,S>>,Ghost(before):Ghost<Self>)
        requires old(self).origin()==before.origin(), before.progress().ready(),
            native_commit::retains(&before.reader.storage,&old(self).reader.storage),
            old(self).receipts.steps@ == before.receipts.steps@,
            S::gnu() ==> {
                let reply = action.reply();
                observations::gnu_reply(before.log().push(reply),before.receipts.root@,reply)
            },
            before.progress().input_origin is Some ==> {
                &&& receives_word(before.receipts.steps@,before.receipts.steps@.len() as int,action)
                &&& transition::<K,F,S>(&old(self).native.syntax,old(self).receipts.root@,before.log(),action.reply(),
                    before.point(),action,old(self).point())
            },
        ensures final(self).point()==old(self).point(), final(self).origin()==old(self).origin(),
            final(self).inputs==old(self).inputs, final(self).rejection==old(self).rejection,
            final(self).receipts.steps@ == before.receipts.steps@.push((action,old(self).point())),
            final(self).log() == before.log().push(action.reply()),
            before.progress().input_origin is Some ==>
                trace::<K,F,S>(final(self).receipts.steps@,final(self).log(),final(self).origin(),final(self).point()),
    {
        hide(transition);
        let ghost value = (action,self.point());
        let ghost reply = observed(value);
        proof {
            if before.progress().input_origin is Some {
                let log = before.log().push(reply);
                let steps = before.receipts.steps@.push(value);
                let start = self.origin();
                let last = before.log().len() as int;
                assert(trace::<K,F,S>(before.receipts.steps@,before.log(),start,before.point()));
                assert(log.take(last) =~= before.log());
                assert(steps[last] == value && at(steps,start,log.len() as int)==self.point());
                append_reply::<K,F,S>(before.receipts.steps@,value);
                native_commit::retain(&start.io,&before.reader.storage,&self.reader.storage);
                assert forall|i:int| 0<=i<log.len() implies {
                    &&& transition::<K,F,S>(&start.syntax,start.root,log.take(i),#[trigger] log[i],at(steps,start,i),
                        steps[i].0,steps[i].1)
                    &&& receives_word(steps,i,steps[i].0)
                    &&& i+1<log.len() ==> advances(steps[i].0)
                } by {
                    if i>0 { assert(steps[i-1]==before.receipts.steps@[i-1]); }
                    if i<last {
                        assert(log[i]==before.log()[i]);
                        assert(log.take(i) =~= before.log().take(i));
                        assert(steps[i]==before.receipts.steps@[i]);
                        assert(transition::<K,F,S>(&start.syntax,start.root,before.log().take(i),before.log()[i],
                            at(before.receipts.steps@,start,i),before.receipts.steps@[i].0,before.receipts.steps@[i].1));
                        assert(receives_word(before.receipts.steps@,i,before.receipts.steps@[i].0));
                    } else {
                        assert(log[i]==reply && i==last && at(steps,start,i)==before.point());
                    }
                }
                preserve_inputs::<K,F,S>(&start.syntax,start.root,before.log(),before.point(),action,self.point());
                assert(trace::<K,F,S>(steps,log,start,self.point()));
            }
        }
        self.receipts.append(Ghost(value));
    }

}

impl<D:Inputs<K>,K:PathIo,
     F:FnMut(S::Word<'_>)->EditResult,S:Syntax> replay::Traversal for Walker<D,K,F,S> {
    type Native = K;
    type Origin = Start<K,F,S>;
    type Word<'w> = S::Word<'w>;

    closed spec fn chosen(&self,frame:&Frame<'_>,index:usize,word:S::Word<'_>) -> bool {
        word_group(self.log(),frame.at@,index as int) &&
            classified_word(self.receipts.steps@,self.receipts.steps@.len() as int) == Some(word) &&
            (S::gnu() ==> (observations::original(self.log(),self.receipts.root@,frame.at@,index as int) matches Some(raw)
                && !observations::gnu_include(raw) && S::observed(&word)==seq![raw]))
    }

    #[verifier::prophetic]
    closed spec fn progress(&self) -> replay::Progress<Self::Native,Self::Origin> {
        replay::Progress { history: self.log(), root_words: self.receipts.root@, bytes_left: self.native.remaining, owners: self.native.files.0@,
            storage: self.reader.storage, input_origin: if held(self.log(),&self.reader.storage)
                && (self.fault() is None ==> callback::admitted::<S,F>(self.native.editor))
                && model::backed(observations::registrations(self.log()),self.native.files.0@)
                && trace::<K,F,S>(self.receipts.steps@,self.log(),self.origin(),self.point()) { Some(self.origin()) } else { None },
            fault: self.fault(), fault_at: |log,root,fault| stopped_at(log,root,fault,&self.native.syntax) && failure(self.receipts.steps@,fault) }
    }
    closed spec fn file_relative() -> bool { S::relative() }
    closed spec fn gnu() -> bool { S::gnu() }
    closed spec fn observe(word:&S::Word<'_>) -> Words { S::observed(word) }
    closed spec fn base_path(frame:&Frame<'_>) -> Option<Seq<u8>> {
        crate::paths::directory(S::relative(),spelling_vec(frame.source))
    }
    closed spec fn encoding() -> spec_fn(Words,Seq<u8>)->bool { S::encoding() }
    closed spec fn ordinary(word:Seq<u8>) -> bool { S::ordinary(word) }

    fn group<'w>(&mut self,frame:&'w Frame<'_>,index:usize) -> (r:Result<(usize,Group<'w,S::Word<'w>>),Failure>) {
        let classified = classify(&self.native.syntax,frame,index,Ghost(self.receipts.root@),Ghost(self.log()));
        let r = match classified {
            Ok(value) => Ok(value),
            Err(e) => Err(e.into()),
        };
        let ghost action = Action::<K,S>::Group(classified,frame.at@,index as int);
        let ghost reply = action.reply();
        let history = Ghost(self.log().push(reply));
        assert(history@.drop_last() =~= self.log());
        self.inputs.after_grammar(&mut self.reader.storage,&self.native.syntax,&self.native.files,history,Ghost(true));
        proof {
            observations::preserve_source(self.log(),self.log().push(reply),self.receipts.root@,frame.at@);
            observations::append(self.log(),reply);
        }
        self.record(Ghost(action),Ghost(*old(self)));
        r
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(50)]
    fn edit(&mut self,frame:&Frame<'_>,index:usize,word:S::Word<'_>,before_word:&[u8]) -> (output:Result<Option<Vec<u8>>,Failure>) {
        let ghost invoked_word = word;
        let source = frame.source();
        let decision = crate::invoke::one(&mut self.native.editor,word);
        self.inputs.after_editor(&mut self.reader.storage,Ghost(old(self).log()),Ghost(self.native.files.0@),Ghost(replay::transferred(decision)));
        let ghost mid = self.reader.storage;
        let ghost decision_snapshot = decision;
        let ghost proposal: Result<Option<Vec<u8>>,Failure> = replay::project_proposal(decision_snapshot);
        let ghost reply = replay::word_reply(frame.at@,index as int,S::observed(&invoked_word),proposal);
        let ghost log = self.log().push(reply);
        proof {
            observations::preserve_source(old(self).log(),log,self.receipts.root@,frame.at@);
        }
        let syntax = &self.native.syntax;
        let validate = |value:&[u8]| -> (r:io::Result<()>)
            requires !value@.contains(0),
            ensures syntax.permits(FieldCall::Check(value@,r)), r is Ok ==> S::ordinary(value@),
                S::gnu() ==> (r is Ok) == !observations::gnu_include(value@),
            { syntax.validate_replacement(value) };
        let output = replay::apply_edit(
            &mut self.native.files,decision,before_word,source,validate);
        let ghost review = match &output {
            Ok(Some(_)) => Some(Ok(())),
            Err(Failure::Error(Cause::Grammar(error))) => Some(Err(*error)),
            _ => None,
        };
        let ghost report = match (replay::replacement(log),review) {
            (Some((_,word)),Some(answer)) => Some((word,answer)),
            _ => None,
        };
        proof {
            if let Ok(replay::Edit::Replace(value,_)) = decision_snapshot {
                let word = before_word@ + value@;
                assert(replay::replacement(log)==Some((spelling_vec(frame.source),word)));
                assert(review matches Some(answer) && verdict(&self.native.syntax,spelling(source),word,answer));
            }
        }
        self.inputs.after_validation(&mut self.reader.storage,&self.native.syntax,&self.native.files,Ghost(log),Ghost(report));
        proof {
            native_commit::retain(&old(self).reader.storage,&mid,&self.reader.storage);
            observations::append(old(self).log(),reply);
            assert(replay::prefix(old(self).native.files.0@,self.native.files.0@)) by {
                if proposal matches Ok(Some(_)) {
                    assert forall|i:int| 0 <= i < old(self).native.files.0@.len() implies old(self).native.files.0@[i] == #[trigger] self.native.files.0@[i] by {};
                }
            }
            let regs = old(self).progress().registrations();
            if model::backed(regs,old(self).native.files.0@) {
                model::keep_owners(regs,old(self).native.files.0@,self.native.files.0@);
            }
            assert(callback::called(old(self).native.editor,self.native.editor,invoked_word,decision_snapshot));
        }
        let ghost action = Action::Edit(mid,decision_snapshot,review,(frame.at@,index as int,invoked_word));
        assert(halt(action) == match output { Ok(_) => None, Err(error) => Some(error) });
        self.record(Ghost(action),Ghost(*old(self)));
        output
    }

    fn base<'w>(frame:&'w Frame<'_>) -> Option<&'w [u8]> {
        let relative = S::file_relative();
        load::base(frame.source(),relative)
    }

    #[verifier::spinoff_prover]
    fn load<'a>(&mut self,parent:&Frame<'a>,group:usize,start:usize,path:&[u8]) -> (r:Result<Frame<'a>,Failure>) {
        self.reader.begin();
        let at = Ghost(parent.at@.push((group as int,start as int)));
        let (loaded,Ghost(log)) = read(&mut self.reader,&self.native.syntax,path,&mut self.native.remaining);
        let ghost end = self.reader;
        let ghost action = Action::<K,S>::Read(end,log,loaded,at@,path@);
        let ghost reply = action.reply();
        let history = Ghost(self.log().push(reply));
        assert(history@.drop_last() =~= self.log());
        self.inputs.after_grammar(&mut self.reader.storage,&self.native.syntax,&self.native.files,history,Ghost(decoded(log)));
        proof { native_commit::retain(&old(self).reader.storage,&end.actor(),&self.reader.storage); }
        proof {
            reveal(crate::paths::follows);
            assert(history@ == old(self).log().push(reply));
            observations::append(old(self).log(),reply);
        }
        self.record(Ghost(action),Ghost(*old(self)));
        match loaded {
            Ok((source,args)) => {
                let ghost input = reply->Read_2;
                Ok(Frame { args:Args::Owned(args), source:Some(source), at, input:Ghost(input) })
            },
            Err(e) => Err(e.into()),
        }
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(35)]
    fn stage(&mut self,child:Frame<'_>,depth:u8) -> (r:Result<Vec<u8>,Failure>) {
        let ghost entered = choose|n:int| #[trigger] replay::staged_arguments(self.log(),n,Frame::address(&child),
            Frame::path(&child)->Some_0,Frame::words(&child),depth as nat,S::relative());
        let mut ready = Ghost((self.reader.storage,arbitrary()));
        let history = Ghost(self.log());
        let syntax = &self.native.syntax;
        let accepts = |word:&Vec<u8>| -> (r:bool) ensures syntax.accepts(word@,r),
            { syntax.can_encode(word) };
        let encode = |words:&[Vec<u8>]| -> (bytes:Vec<u8>)
            requires forall|i:int| 0 <= i < words.len() ==> syntax.accepts(#[trigger] words@[i]@,true),
            ensures syntax.produces(word_bytes(words@),bytes@), (S::encoding())(word_bytes(words@),bytes@),
            { syntax.encode(words) };
        let observe = |storage:&mut K, live:&Owners<File>, image:&Result<Vec<u8>,usize>,
            checked:Ghost<nat>, inputs:&mut D| -> (r:())
            ensures image_returned(old(storage),final(storage),live.0@,history@,S::gnu(),checked@,
                match *image { Ok(bytes) => Some(bytes@), Err(_) => None }),
            { inputs.after_image(storage,syntax,live,history,checked,image); };
        let path = child.source.unwrap();
        let stored = staged::stage_encoded(&mut self.reader.storage,&mut self.native.files,S::staged_name(),replay::args_slice(&child.args),
            accepts,encode,observe,&mut self.inputs,&mut ready);
        let staged = stored.map_err(|source:StageError| -> (r:FileError<StageError>)
            ensures r.path==path, r.source==source,
            { load::at(path,source) });
        let ghost raw = staged;
        let ghost words = word_bytes(child.args@);
        let ghost receipt = match raw {
            Ok(path) => {
                let owner = self.native.files.0@.last();
                let image = model::Image { path:path@, words, slot:owner.slot(), description:owner.description(), bytes:ready@.1->Ok_0@ };
                Ok(Registration { address:child.at@, depth:depth as nat, image })
            },
            Err(error) => Err((child.at@,depth as nat,words,error)),
        };
        proof {
            native_commit::retain(&old(self).reader.storage,&ready@.0,&self.reader.storage);
            assert(stored_file(syntax,&old(self).reader.storage,history@,&ready@.0,&self.reader.storage,
                old(self).native.files.0@,self.native.files.0@,path@,receipt));
        }
        let ghost action = Action::<K,S>::Stage(ready@.0,entered,receipt);
        let ghost reply = action.reply();
        proof {
            observations::append(self.log(),reply);
            let regs = old(self).progress().registrations();
            if let Reply::Stage(reg) = reply {
                if model::backed(regs,old(self).native.files.0@) {
                    model::register_owner(regs,old(self).native.files.0@,reg,self.native.files.0@.last());
                }
            }
            if old(self).progress().input_origin is Some {
                let ghost n = old(self).log().len() as int;
                assert(transition::<K,F,S>(&self.native.syntax,self.receipts.root@,old(self).log(),
                    reply,old(self).point(),action,self.point())) by {
                    reveal(replay::staged_arguments);
                }
            }
            assert(0 < entered <= self.log().len() &&
                (self.log()[entered-1] matches Reply::Read(at,_,Some(input))
                && at==child.at@ && input.source==spelling_vec(child.source)->Some_0)) by {
                reveal(replay::staged_arguments);
            }
            observations::lookup_observed(self.log(),entered-1);
            observations::lookup_prefix(self.log(),self.log().push(reply),(child.at@,observations::Site::Read));
        }
        self.record(Ghost(action),Ghost(*old(self)));
        let result = match staged { Ok(path) => Ok(path), Err(e) => Err(e.into()) };
        proof {
            if let Err(e) = raw {
                assert(result==Err(Failure::Error(Cause::Stage(e))));
                assert(observations::child_input(self.log(),child.at@)->Some_0.source == e.path@);
                assert(stopped_at(self.log(),self.receipts.root@,result->Err_0,&self.native.syntax));
            }
            assert(self.progress().reports(result));
        }
        result
    }

    fn next_file(&mut self,frame:&Frame<'_>,group:usize,input:&[u8],separator:Option<u8>,cursor:usize) -> (r:Result<Option<IncludeField>,Failure>) {
        proof {
            use_type_invariant(&self.receipts);
            if S::gnu() { gnu_operand(self.log(),self.receipts.root@,frame.at@,group as int); }
        }
        let answer = self.native.syntax.next_file(input,separator,cursor);
        let ghost observed = answer;
        let field = replay::field_reply(frame.source(),answer);
        assert(scanned(&self.native.syntax,self.log(),frame.at@,group as int,cursor as int,observed));
        let ghost action = Action::<K,S>::Scan(frame.at@,group as int,cursor as int,field);
        let ghost reply = action.reply();
        let history = Ghost(self.log().push(reply));
        assert(history@.drop_last() =~= self.log());
        assert(history@.last()==reply);
        self.inputs.after_grammar(&mut self.reader.storage,&self.native.syntax,&self.native.files,history,Ghost(true));
        proof {
            observations::preserve_source(self.log(),self.log().push(reply),self.receipts.root@,frame.at@);
            observations::append(self.log(),reply);
        }
        self.record(Ghost(action),Ghost(*old(self)));
        match field { Ok(f) => Ok(f), Err(e) => Err(e.into()) }
    }

    fn encode_file(&mut self,frame:&Frame<'_>,group:usize,Ghost(cursor):Ghost<int>,path:Vec<u8>,separator:Option<u8>) -> (r:Option<Vec<u8>>) {
        proof {
            use_type_invariant(&self.receipts);
            S::gnu_base();
            if S::gnu() { gnu_operand(self.log(),self.receipts.root@,frame.at@,group as int); }
        }
        let ghost operand = path@;
        let r = self.native.syntax.encode_file(path,separator);
        let ghost action = Action::<K,S>::Encode(frame.at@,group as int,cursor,operand,spelling_vec(r));
        let ghost reply = action.reply();
        let history = Ghost(self.log().push(reply));
        assert(history@.drop_last() =~= self.log());
        assert(history@.last()==reply);
        self.inputs.after_grammar(&mut self.reader.storage,&self.native.syntax,&self.native.files,history,Ghost(true));
        proof { observations::append(self.log(),reply); }
        self.record(Ghost(action),Ghost(*old(self)));
        r
    }

    fn reject(&mut self,reason:replay::Rejection<'_, '_>) -> (r:Failure) {
        let ghost rejected = reason;
        let source = replay::rejection(reason);
        proof {
            use_type_invariant(&self.receipts);
            let log=self.log();
            let root=self.receipts.root@;
            if S::gnu() {
                S::gnu_base();
                if let Reply::Field(at,i,_,Ok(Some(field)))=log.last() {
                    if crate::paths::operand(log,at,i) is Some { gnu_operand(log,root,at,i); }
                }
                if let replay::Rejection::InvalidFrame(frame) = rejected {
                    reveal(replay::invalid_frame);
                    reveal(crate::chronology::ledger_closed);
                    assert forall|base:int| 0<=base<=log.len() implies !crate::render::missed(log,frame.at@,base) by {}
                }
            }
        }
        self.rejection = Ghost(Some(source));
        source.into()
    }

    type End = WalkEnd<K>;

    closed spec fn finished(&self,keep:bool,end:Self::End) -> bool {
        let owners = self.native.files.0@;
        &&& scope_end(&self.reader.storage,&end.0,self.log(),owners)
        &&& if keep { end.0 == end.1 } else { staged::released(owners,&end.0,&end.1) }
    }

    fn finish(self,args:Option<Vec<Vec<u8>>>,end:&mut Ghost<Self::End>) -> Option<crate::tool::PreparedArgs<Owners<File>>> {
        let (io,files) = self.finish_scope();
        let mut storage = io;
        let ghost start = storage;
        let result = replay::finish_owners(&mut storage,files,args);
        *end = Ghost((start,storage));
        result
    }
}

type WalkEnd<K> = (K,K);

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
proof fn resolution<'a,D:Inputs<K>,K:PathIo,
    S:Syntax,F:FnMut(S::Word<'_>)->EditResult>(
    frame:&Frame<'a>,depth:nat,before:Walker<D,K,F,S>,after:Walker<D,K,F,S>,
    output:Outcome,i:int,
)
    requires replay::returned(frame,depth,before,after,output),
    ensures ({
        let steps=after.receipts.steps@;
        let log=after.log();
        let failure=match output {
            Err(e) => Some(e),
            _ => None,
        };
        &&& S::relative() && 0<=i<log.len() && log[i] is Read ==> {
            let path=log[i]->Read_1;
            &&& field_path(log.take(i),path)
            &&& path.len()==0 ==> i+1==log.len() && (failure matches Some(Cause::Load(f))
                && f.path@==path && f.source is Resolve)
        }
        &&& failure matches Some(cause) ==> (cause matches
            Cause::Load(FileError {path,source:load::LoadError::Resolve(e)}) ==> {
            let prior=at(steps,after.origin(),steps.len()-1);
            &&& S::relative() && !load::absolute_path(path@)
            &&& log.len()>0 && (log.last() matches Reply::Read(_,name,None) && name==path@)
            &&& cause.original()==Some(&e) && cause.filename()==Some(path@) && cause.classification()==category(&e)
            &&& after.point()==prior
            &&& steps.last().0 matches Action::Read(files,receipt,Err(failed),..) && cause==Cause::Load(failed) &&
                files.events().len()==0 && files.actor()==prior.io && receipt.len()==1 &&
                (receipt[0] matches load::Event::Absolute(name,Err(issue),samples) && name==path@ && issue==e &&
                    if path.len()==0 {
                        samples.len()==0 && empty_source(e)
                    } else {
                        samples.len()==1 && (samples[0] matches Err(n) && io_errno(&e)==Some(n))
                    })
        })
    }),
{
    // A resolution failure precedes file reads and GNU decoding.
    hide(read_budget::read_result);
    hide(gnu_event);
    hide(literal);
    hide(crate::paths::request);
    let steps=after.receipts.steps@;
    let log=after.log();
    if S::relative() && 0<=i<log.len() && log[i] is Read {
        from_field(log.take(i),log[i]);
        if log[i]->Read_1.len()==0 {
            assert(!advances(steps[i].0));
            assert(steps.last()==steps[i]);
        }
    }
    if let Err(Cause::Load(FileError {source:load::LoadError::Resolve(_),..}))=output {
        let j=steps.len()-1;
        assert(transition::<K,F,S>(&after.native.syntax,after.receipts.root@,log.take(j),log[j],
            at(steps,after.origin(),j),steps[j].0,steps[j].1));
    }
}

// A returned file error identifies the last attempt. Earlier includes
// can spend bytes and the encoder can change the descriptor table.
proof fn file_refusal<'a,D:Inputs<K>,K:PathIo,
    F:FnMut(S::Word<'_>)->EditResult,S:Syntax>(
    frame:&Frame<'a>,depth:nat,before:Walker<D,K,F,S>,after:Walker<D,K,F,S>,
    output:Outcome,cause:Cause,
)
    requires replay::returned(frame,depth,before,after,output),
        output==Err(cause),
    ensures ({
        let steps=after.receipts.steps@;
        let prior=at(steps,after.origin(),steps.len()-1);
        let unspent=steps.len()>0 && after.native.remaining==prior.left
            && after.point().owners==prior.owners && after.point().editor==prior.editor;
        match cause {
            Cause::Load(FileError {path,source:load::LoadError::Read(e)}) => steps.last().0 matches Action::Read(files,receipt,Err(failed),..)
                && unspent && !decoded(receipt) && failed.path==path && failed.source==load::LoadError::Read(e)
                && files.origin()==prior.io
                && files.restored() && files.stream_bound() && files.failure(path@,e),
            Cause::Stage(issue) => steps.last().0 matches Action::Stage(ready,entered,Err((_,_,words,failed)))
                && unspent && failed==issue && after.log().drop_last()[entered-1]->Read_2->Some_0.source==issue.path@
                && descriptor_table(&ready)==descriptor_table(&after.point().io)
                && match issue.source {
                    StageError::Word(i) => ready==after.point().io && i<words.len()
                        && accepted_words(&after.native.syntax,words,i as int) && after.native.syntax.accepts(words[i as int],false),
                    StageError::Store(e) => exists|name:&CStr,bytes:Seq<u8>|
                        #[trigger] staged::store_error(&ready,&after.point().io,name,Some(bytes),e)
                        && crate::installed_open::label(name)==S::label() && (S::encoding())(words,bytes)
                        && image_returned(&prior.io,&ready,prior.owners,after.log().drop_last(),S::gnu(),words.len(),Some(bytes)),
                },
            _ => true,
        }
    }),
{
    if cause is Stage || (cause matches Cause::Load(FileError {source:load::LoadError::Read(_),..})) {
        let steps=after.receipts.steps@;
        let log=after.log();
        let i=steps.len()-1;
        let prior=at(steps,after.origin(),i);
        assert(log.take(i) =~= log.drop_last());
        assert(transition::<K,F,S>(&after.native.syntax,after.receipts.root@,log.take(i),log[i],
            prior,steps[i].0,steps[i].1));
        if let Cause::Load(FileError {path,source:load::LoadError::Read(e)})=cause {
            let files=steps[i].0->Read_0;
            assert(read_budget::read_result(files.events(),path@,prior.left,after.native.remaining,Err(e)));
            files.finish(path@,prior.left,after.native.remaining,Err(e));
        }
    }
}

// Public callback and syntax failures already carry io::Error. Exercise
// all five public observations on the actual cause returned by the session.
fn diagnose<'a,D:Inputs<K>,K:PathIo,
    S:Syntax,F:FnMut(S::Word<'_>)->EditResult>(
    Ghost(frame):Ghost<&Frame<'a>>,Ghost(depth):Ghost<nat>,
    Ghost(before):Ghost<Walker<D,K,F,S>>,Ghost(after):Ghost<Walker<D,K,F,S>>,
    output:Outcome,
) -> (r:Option<io::Error>)
    requires replay::returned(frame,depth,before,after,output),
    ensures match output {
        Err(cause) => {
            let fault=Failure::Error(cause);
            &&& after.fault()==Some(fault) && failure(after.receipts.steps@,fault)
            &&& stopped_at(after.log(),after.receipts.root@,fault,&after.native.syntax)
            &&& r matches Some(io) && carries(io,cause.classification(),Details::Response(cause))
        },
        Ok(_) => r is None,
    },
{
    let cause=match output {
        Err(e) => e,
        _ => return None,
    };
    let original=cause.io_error();
    let source=cause.source();
    let path=cause.path_bytes();
    let kind=cause.kind();
    assert(output==Err(cause) && source==original && source==cause.original());
    assert(spelling(path)==cause.filename());
    let io=cause.into_io_error();
    assert(carries(io,kind,Details::Response(cause)));
    Some(io)
}

// The walk exposes the original reason. A NUL fails before
// calling the validator and therefore cannot acquire its message.
proof fn gnu_rejection<'a,D:Inputs<K>,K:PathIo,
    F:FnMut(&[u8])->EditResult>(
    frame:&Frame<'a>,depth:nat,before:Walker<D,K,F,Gnu>,after:Walker<D,K,F,Gnu>,
    output:Outcome,cause:Cause,
)
    requires replay::returned(frame,depth,before,after,output),
        output==Err(cause),
    ensures match cause {
        Cause::Load(FileError { source:load::LoadError::Decode(e),.. }) => invalid(e,Rejection::Quoting),
        Cause::Grammar((_,GrammarError::Replacement(e))) => invalid(e,Rejection::Replacement),
        _ => true,
    },
{
    if let Cause::Load(FileError { source:load::LoadError::Decode(e),.. }) = cause {
        let steps=after.receipts.steps@;
        let log=after.log();
        let i=steps.len()-1;
        assert(transition::<K,F,Gnu>(&after.native.syntax,after.receipts.root@,log.take(i),log[i],
            at(steps,after.origin(),i),steps[i].0,steps[i].1));
        if let Action::Read(_,receipt,..) = steps[i].0 {
            assert(gnu_event(receipt[0]));
        }
    }
}

proof fn no_owners<K:PathIo,
    F:FnMut(S::Word<'_>)->EditResult,S:Syntax>(
    steps:Steps<K,F,S>,log:History,start:Start<K,F,S>,end:Point<K,F>,i:int,
)
    requires trace::<K,F,S>(steps,log,start,end), !observations::edited(log),
        forall|j:int| 0<=j<log.len() ==> !(#[trigger] log[j] is Stage) && !(log[j] is FailedStage),
        0<=i<=log.len(),
    ensures at(steps,start,i).owners.len()==0,
    decreases i,
{
    if i>0 {
        no_owners::<K,F,S>(steps,log,start,end,i-1);
        assert(!observations::replacement(log[i-1]));
        assert(transition::<K,F,S>(&start.syntax,start.root,log.take(i-1),log[i-1],at(steps,start,i-1),steps[i-1].0,steps[i-1].1));
    }
}

// A returned walk transfers or retires the actual owner of each stage.
spec fn delivered<F:OpenFile,K:Observations>(files:Seq<F>,end:WalkEnd<K>,keep:bool,reg:Registration) -> bool {
    exists|j:int| 0<=j<files.len() && #[trigger] model::backs(files[j],reg.image)
        && (keep || {
            &&& command_drop::close_at(&end.1,end.0.history().len()+j,reg.image.slot)
            &&& !crate::native_directory::descriptors(native_commit::current_slots(&end.1)).contains_key(reg.image.slot)
        })
}

proof fn registered_delivery<D:Inputs<K>,K:PathIo,
    F:FnMut(S::Word<'_>)->EditResult,S:Syntax>(
    walk:Walker<D,K,F,S>,end:WalkEnd<K>,keep:bool,reg:Registration,
)
    requires walk.progress().holds_stages(), walk.finished(keep,end),
        observations::registrations(walk.log()).contains(reg),
    ensures delivered(walk.native.files.0@,end,keep,reg),
{
    reveal(command_drop::batch_close);
    let files = walk.native.files.0@;
    let i = choose|i:int| 0<=i<files.len() && #[trigger] model::backs(files[i],reg.image);
    assert(owner_slots(files)[i]==reg.image.slot);
    assert(owner_slots(files).to_set().contains(reg.image.slot));
}

// Any staging attempt requires an earlier replacement. This applies to
// failures and early stops, including errors from a read-only callback.
proof fn visit_effects<K:PathIo,
    F:FnMut(S::Word<'_>)->EditResult,S:Syntax>(
    steps:Steps<K,F,S>,log:History,start:Start<K,F,S>,end:Point<K,F>,
)
    requires trace::<K,F,S>(steps,log,start,end), !observations::edited(log),
    ensures forall|i:int| 0<=i<log.len() ==> !(#[trigger] log[i] is Stage) && !(log[i] is FailedStage),
        end.owners.len()==0,
{
    assert forall|i:int| 0<=i<log.len() implies !(#[trigger] log[i] is Stage) && !(log[i] is FailedStage) by {
        if log[i] is Stage || log[i] is FailedStage {
            let before = log.take(i);
            let action = steps[i].0;
            assert(transition::<K,F,S>(&start.syntax,start.root,before,log[i],
                at(steps,start,i),action,steps[i].1));
            assert(action is Stage);
            reveal(replay::staged_arguments);
            observations::edited_suffix(before,action->Stage_1);
            observations::edited_join(before,log.skip(i));
            assert(before+log.skip(i) =~= log);
        }
    }
    no_owners::<K,F,S>(steps,log,start,end,log.len() as int);
}

spec fn built_in<S:Fields+Codec>() -> bool {
    &&& S::gnu() && !S::relative()
    &&& forall|word:Seq<u8>| #[trigger] S::ordinary(word) ==> !observations::gnu_include(word)
    &&& S::encoding() == |argv:Words,bytes:Seq<u8>| gnu_represents(bytes,argv)
}

proof fn gnu_profile<P:PathIo>()
    ensures built_in::<Gnu>(),
{}

// A stop records the consumed prefix. Only completion admits a replay.
fn entry<'a,D:Inputs<K>,K:PathIo,
    F:FnMut(S::Word<'_>)->EditResult,S:Syntax>(
    args:&'a [Vec<u8>], input:D, storage:K, syntax:S, edit:F, depth:u8, bytes:usize,
    actual:&mut Ghost<(Walker<D,K,F,S>,WalkEnd<K>)>,
) -> (r:Outcome)
    requires callback::admitted::<S,F>(edit),
    ensures {
        exists|initial:Walker<D,K,F,S>,frame:Frame<'a>,after:Walker<D,K,F,S>| {
            &&& root(args@,initial,&frame,bytes)
            &&& initial.native.syntax==syntax && after.native.syntax==syntax && initial.native.editor == edit && initial.inputs == input && initial.reader.storage == storage
            &&& final(actual)@.0 == after && after.finished(r matches Ok(ControlFlow::Continue(Some(_))),final(actual)@.1)
            &&& #[trigger] replay::returned(&frame,depth as nat,initial,after,r)
            &&& after.progress().holds_stages()
            &&& forall|reg:Registration| #[trigger] observations::registrations(after.log()).contains(reg) ==>
                delivered(after.native.files.0@,final(actual)@.1,r matches Ok(ControlFlow::Continue(Some(_))),reg)
            &&& native_commit::retains(&storage,&after.reader.storage)
            &&& trace::<K,F,S>(after.receipts.steps@,after.log(),Start {io:storage,left:bytes,editor:edit,syntax,root:word_bytes(args@)},after.point())
            &&& after.fault() matches Some(fault) ==> stopped_at(after.log(),after.receipts.root@,fault,&syntax) && failure(after.receipts.steps@,fault)
            &&& !observations::edited(after.log()) ==> after.native.files.0@.len()==0 &&
                !(r matches Ok(ControlFlow::Continue(Some(_)))) &&
                forall|i:int| 0<=i<after.log().len() ==> !(#[trigger] after.log()[i] is Stage) && !(after.log()[i] is FailedStage)
            &&& built_in::<S>() ==> comparable(after.log(),word_bytes(args@))
            &&& built_in::<S>() ==> forall|files:Files| #[trigger] same_contents(after.log(),files,false) ==>
                visited(after.log(),word_bytes(args@),r matches Ok(ControlFlow::Continue(_)),files)
            &&& built_in::<S>() ==> (r matches Ok(ControlFlow::Continue(value)) ==> forall|files:Files|
                #[trigger] same_contents(after.log(),files,true) ==>
                    rewritten_agrees(after.log(),depth as nat,
                        match value { Some(prepared) => word_bytes(prepared.args@), None => word_bytes(args@) },files))
        }
    },
{
    let root_words = Ghost(word_bytes(args@));
    let walker = Walker {
        native:replay::Walker { syntax, remaining:bytes, files:Owners::default(), editor:edit },
        inputs:input, start:Ghost((storage,bytes,edit)), reader:RegularInput::new(storage),
        receipts:Receipts::new(root_words), rejection:Ghost(None),
    };
    let frame = Frame { args:Args::Borrowed(args),source:None,at:Ghost(Seq::empty()),input:Ghost(None) };
    let ghost initial = walker;
    let ghost original = frame;
    let output = replay::session(walker,frame,depth,actual);
    proof {
        let after = actual@.0;
        let ghost output = output;
        let keep = output matches Ok(ControlFlow::Continue(Some(_)));
        assert forall|reg:Registration| #[trigger] observations::registrations(after.log()).contains(reg) implies
            delivered(after.native.files.0@,actual@.1,keep,reg) by {
            registered_delivery(after,actual@.1,keep,reg);
        }
        if output matches Ok(ControlFlow::Break(_)) {
            let log = after.log();
            let i = log.len()-1;
            assert(log[i] is Word);
            assert(after.receipts.steps@[i].0 matches Action::Edit(_,Ok(replay::Edit::Stop),None,..));
        }
        if built_in::<S>() {
            witness(after.log(),word_bytes(args@));
            assert forall|files:Files| #[trigger] same_contents(after.log(),files,false) implies
                visited(after.log(),word_bytes(args@),output matches Ok(ControlFlow::Continue(_)),files) by {
                native_visits(&original,depth as nat,initial,after,output,files);
            }
        }
        if !observations::edited(after.log()) {
            visit_effects::<K,F,S>(after.receipts.steps@,after.log(),Start {io:storage,left:bytes,editor:edit,syntax,root:word_bytes(args@)},after.point());
            assert(after.log().skip(0) =~= after.log());
        }
        if let Ok(ControlFlow::Continue(value)) = output {
            let argv = match value { Some(prepared) => word_bytes(prepared.args@), None => word_bytes(args@) };
            if built_in::<S>() {
                encoded_stages::<K,F,S>(after.receipts.steps@,after.log(),after.origin(),after.point());
                assert forall|files:Files| #[trigger] same_contents(after.log(),files,true)
                    implies rewritten_agrees(after.log(),depth as nat,argv,files) by {
                    native_rewrite(&original,depth as nat,initial,after,output,files);
                }
            }
        }
    }
    output
}

type Transfer<C> = (C,Command,Seq<child_exec::Effect>);

pub(crate) open spec fn inherited_owner<F:OpenFile,C:CallerHooks>(owner:F,origin:ForkOrigin,child:&C) -> bool {
    &&& owner.slot() >= 3 && origin.2.contains_key(owner.slot())
    &&& origin.2[owner.slot()].description == owner.description()
    &&& launch_channel::installed_owner(owner,child)
}

// The command submits the complete prepared owner sequence. An optional scratch lease has
// its own fresh slot in the next hook. Neither hook can erase the other.
pub(crate) proof fn prepared_install<F:OpenFile,C:CallerHooks>(
    args:Vec<Vec<u8>>,owners:Owners<F>,tool:&Tool,
    capture:u8,identity:int,admission:Admission,origin:ForkOrigin,lease:Option<Lease>,state:Transfer<C>,
)
    requires submitted(tool,owners.0@.map_values(|f:F| Lease::view_of(f)),word_bytes(args@),capture,identity,admission,origin,lease),
        launch_channel::installed(state,origin),
    ensures ({
        let all = owners.0@.map_values(|f:F| Lease::view_of(f));
        let image = child_exec::installed_image(&state.0);
        &&& state.1.fork_fields() == origin.1
        &&& origin.0 == (admission.handle,admission.pid) && image.5.0 == admission.pid
        &&& state.1.identity@ == identity && state.1.pgroup() == Some(admission.group.configured())
        &&& origin.1.2 == (tool.vendor_bytes(),seq![tool.argv0_bytes()] + word_bytes(args@))
        &&& state.0.trace().last() matches child_exec::Effect::Exec(program,argv,_,Ok(_))
            && (program,argv) == origin.1.2
        &&& if launch_channel::shell_fallback(&state.0) {
            child_exec::family::<C::Task>() is Gnu && image.0 == b"/bin/sh"@
        } else { word_bytes(image.1) == origin.1.2.1 }
        &&& state.1.lease_hook(if lease is Some {2} else {1}) == if all.len() == 0 { None } else { Some(all) }
        &&& lease matches Some(file) ==> state.1.lease_hook(1) matches Some(extra) && {
            &&& extra.len() == 1 && staged::duplicate_of(&file,&extra[0])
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
    launch_channel::installed_inputs(state,origin);
    let all = owners.0@.map_values(|f:F| Lease::view_of(f));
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
        launch_channel::installed_capture(state,origin,trailing,j);
        assert(native_parent::preserved_later(hooks,state.2,hooks.len()-1-trailing,all[j].slot()));
    }
    assert forall|i:int| 0 <= i < owners.0@.len() implies
        inherited_owner(#[trigger] owners.0@[i],origin,&state.0) by {
        assert(all[i] == Lease::view_of(owners.0@[i]));
        assert(launch_channel::installed_owner(all[i],&state.0));
        Lease::preserves_owner(owners.0@[i]);
        assert(crate::public_producer::tool_captures(all)[0][i] == all[i]);
    }
}

// The public Some result fixes the words and owners of this launch.
// A vendor supplies a fresh lookup and bytes. Compare the same occurrence
// with the descriptor and individual transfers, before any decoding.
spec fn same_object<N:PathIo>(files:RegularInput<N>,sample:Option<(FileIdentity,Seq<u8>)>) -> bool {
    sample matches Some((id,bytes)) && files.identifies(id) && files.stable(bytes)
}

proof fn stable_sample<N:PathIo>(files:RegularInput<N>,path:Seq<u8>,before:usize,after:usize,
    data:Seq<u8>,sample:Option<(FileIdentity,Seq<u8>)>)
    requires files.stream_bound(), same_object(files,sample),
        read_budget::read_result(files.events(),path,before,after,Ok(data)),
    ensures files.events()[2] matches FileEvent::Stat(_,Ok(entry)) && entry.regular &&
        sample==Some((entry.version.sampled_identity(),data)),
{
    files.stable_result(path,before,after,Ok(data),sample->Some_0.1);
}

spec fn reopens<K:PathIo,F,S:Vocabulary>(steps:Steps<K,F,S>,log:History,reads:ChildReads,edited:bool) -> bool {
    forall|i:int| 0<=i<log.len() ==> match #[trigger] log[i] {
        Reply::Read(addr,path,Some(_)) => uses_original(log,addr,edited) ==> {
            same_object(steps[i].0->Read_0,reads(addr,path))
        },
        _ => true,
    }
}

spec fn sampled<K:PathIo,F,S:Vocabulary>(steps:Steps<K,F,S>,log:History,reads:ChildReads,edited:bool) -> bool {
    forall|i:int| 0<=i<log.len() ==> match #[trigger] log[i] {
        Reply::Read(addr,path,Some(input)) => uses_original(log,addr,edited) ==> {
            let files=steps[i].0->Read_0;
            steps[i].0 is Read && (files.events()[2] matches FileEvent::Stat(_,Ok(entry)) && entry.regular &&
                reads(addr,path)==Some((entry.version.sampled_identity(),input.contents)))
        },
        _ => true,
    }
}

proof fn reopened<K:PathIo,F:FnMut(S::Word<'_>)->EditResult,S:Syntax>(
    steps:Steps<K,F,S>,log:History,start:Start<K,F,S>,end:Point<K,F>,reads:ChildReads,edited:bool)
    requires trace::<K,F,S>(steps,log,start,end), !S::relative(), reopens(steps,log,reads,edited),
    ensures same_contents(log,child_bytes(reads),edited), sampled(steps,log,reads,edited),
{
    assert forall|i:int| 0<=i<log.len() implies match #[trigger] log[i] {
        Reply::Read(addr,path,Some(input)) => uses_original(log,addr,edited) ==> {
            let files=steps[i].0->Read_0;
            steps[i].0 is Read && (files.events()[2] matches FileEvent::Stat(_,Ok(entry)) && entry.regular &&
                reads(addr,path)==Some((entry.version.sampled_identity(),input.contents)))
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
                assert(parser_input(files,receipt,before,after));
                assert(receipt[0] is Decode);
                stable_sample(files,path,before,after,input.contents,reads(addr,path));
            }
        }
    }
}

// Derive expansion over the installed child's reads. Shell fallback
// retains the descriptors but changes argv.
proof fn child_rewrites<'a,D:Inputs<K>,K:PathIo,
    F:FnMut(&[u8])->EditResult,C:CallerHooks>(
    original:Seq<Vec<u8>>,frame:&Frame<'a>,depth:nat,bytes:usize,
    initial:Walker<D,K,F,Gnu>,observed:Walker<D,K,F,Gnu>,
    output:Outcome,
    args:Vec<Vec<u8>>,owners:Owners<File>,
    tool:&Tool,capture:u8,identity:int,
    admission:Admission,origin:ForkOrigin,lease:Option<Lease>,state:Transfer<C>,
    reads:ChildReads,contents:spec_fn(FileIdentity)->Seq<u8>,
)
    requires
        root(original,initial,frame,bytes),
        replay::returned(frame,depth,initial,observed,output),
        output==Ok(ControlFlow::Continue(Some(crate::tool::PreparedArgs{args,inputs:owners}))),
        reopens(observed.receipts.steps@,observed.log(),reads,true),
        submitted(tool,owners.0@.map_values(|f:File| Lease::view_of(f)),word_bytes(args@),capture,identity,admission,origin,lease),
        launch_channel::installed(state,origin),
        staged_reopens(observed.log(),child_exec::installed_image(&state.0),reads,|description:int| crate::file_identity::inode(description),contents),
        !launch_channel::shell_fallback(&state.0),
    ensures child_expands(observed.log(),child_exec::installed_image(&state.0),depth,reads),
        sampled(observed.receipts.steps@,observed.log(),reads,true), observed.progress().holds_stages(),
        forall|reg:Registration| #[trigger] observed.progress().registrations().contains(reg) ==> {
            let slot = reg.image.slot;
            let staged = descriptor_table(&observed.reader.storage)[slot];
            &&& origin.2.contains_key(slot) && origin.2[slot].description == staged.description
            &&& crate::exec_runtime::installed_fd(child_exec::installed_image(&state.0).3,slot) == Some(staged.description)
        },
{
    reopened::<K,F,Gnu>(observed.receipts.steps@,observed.log(),observed.origin(),observed.point(),reads,true);
    encoded_stages::<K,F,Gnu>(observed.receipts.steps@,observed.log(),observed.origin(),observed.point());
    let log = observed.log();
    assert(log.skip(0) =~= log);
    assert(replay::gnu_rewrite::<Walker<D,K,F,Gnu>>());
    assert(output == Ok(ControlFlow::Continue(Some(crate::tool::PreparedArgs{args,inputs:owners}))));
    prepared_install(args,owners,tool,capture,identity,admission,origin,lease,state);
    let child = &state.0;
    let image = child_exec::installed_image(child);
    assert(word_bytes(image.1) == seq![tool.argv0_bytes()] + word_bytes(args@));
    assert(image.1.len() == word_bytes(image.1).len());
    assert(word_bytes(image.1.skip(1)) =~= word_bytes(args@)) by {
        assert forall|j:int| 0 <= j < args.len() implies
            #[trigger] word_bytes(image.1.skip(1))[j] == word_bytes(args@)[j] by {
            assert(word_bytes(image.1)[j+1] == word_bytes(args@)[j]);
            assert(image.1.skip(1)[j] == image.1[j+1]);
        }
    }
    installed_rewrite(frame,initial,observed,output,log,depth,owners.0@,child.table(),image,reads,|description:int| crate::file_identity::inode(description),contents);
}

}
