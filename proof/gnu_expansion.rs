//! Compare native response visits with the pinned C-locale GNU expansion.

use super::{Address, Event, Image, Registration, Trace, Words, backs};
use crate::{
    chronology as order,
    exec_runtime::{install_effects, installed_descriptor},
    file_identity::FileIdentity,
    inheritance::{self, DescriptorTable},
    native_invocation::InstalledImage,
    observations::{self as obs, History, Reply, Site},
    quoting::{gnu_represents, tujob_gnu as lexer},
    read_budget::{self as read, FileEvent, RegularFiles},
    replay::{self, prefix},
    response_input::response_open::{self, Namespace, Os, RegularInput},
    staged::OpenFile,
};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

type Bytes = Seq<u8>;
pub(crate) type Files = spec_fn(Address, Bytes) -> Option<Bytes>;

// The vendor can leave an unreadable include literal. A defined reference
// expansion consumes finite depth and may include files a native failure did
// not reach.
pub(crate) open spec fn vendor(files: Files, at: Address, argv: Words, depth: nat, i: int) -> Option<Words>
    decreases depth, 2int, argv.len() - i,
{
    if i < 0 || i >= argv.len() { Some(Seq::empty()) }
    else {
        let head = vendor_group(files,at,argv[i],depth,i);
        match (head, vendor(files, at, argv, depth, i+1)) {
            (Some(a), Some(b)) => Some(a + b),
            _ => None,
        }
    }
}

pub(crate) open spec fn include_word(word:Bytes) -> bool { obs::gnu_include(word) }



pub(crate) open spec fn reported(log:History,installed:bool) -> Words {
    obs::effects(log).filter(|event:Event| event is Word)
        .map_values(|event:Event| callback_word(event->Word_0,installed))
}

pub(crate) open spec fn callback_word(word:super::Observation,installed:bool) -> Bytes {
    if installed { word.replacement.unwrap_or(word.word[0]) } else { word.word[0] }
}

proof fn observed_join(a:History,b:History,installed:Option<nat>)
    ensures reported(a+b,installed is Some)==reported(a,installed is Some)+reported(b,installed is Some),
{
    History::filter_distributes_over_add(a,b,|reply:Reply| reply.effect() is Some);
    assert(obs::effects(a+b)=~=obs::effects(a)+obs::effects(b));
    Trace::filter_distributes_over_add(obs::effects(a),obs::effects(b),|event:Event| event is Word);
    assert(reported(a+b,installed is Some)=~=reported(a,installed is Some)+reported(b,installed is Some));
}

pub(crate) proof fn observed_single(reply:Reply,installed:Option<nat>)
    ensures reported(seq![reply],installed is Some) ==
        if reply is Word { seq![callback_word(reply->Word_2,installed is Some)] } else { Words::empty() },
{
    let empty=History::empty();
    obs::append(empty,reply);
    reveal_with_fuel(Seq::filter,2);
    assert(obs::effects(empty)=~=Trace::empty() && empty.push(reply)=~=seq![reply]);
    assert(reported(seq![reply],installed is Some)=~=
        if reply is Word { seq![callback_word(reply->Word_2,installed is Some)] } else { Words::empty() });
}

proof fn combined(a:Words,left:Words,b:Words,right:Words)
    requires prefix(a,left), prefix(b,right), a == left || b.len() == 0,
    ensures prefix(a+b,left+right),
{
    assert forall|i:int| 0 <= i < (a+b).len() implies #[trigger] (a+b)[i] == (left+right)[i] by {
        if i < a.len() { assert(a[i] == left[i]); }
        else { assert(a == left); }
    }
}

pub(crate) open spec fn vendor_group(files:Files,at:Address,word:Bytes,depth:nat,index:int) -> Option<Words>
    decreases depth, 1int,
{
    let child = at.push((index,0));
    match if include_word(word) { files(child,word.skip(1)) } else { None } {
        None => Some(seq![word]),
        Some(bytes) if depth > 0 => vendor(files,child,lexer::tokens(bytes),(depth-1) as nat,0),
        _ => None,
    }
}


pub(crate) open spec fn visit_fold(log:History,at:Address,argv:Words,complete:bool) -> bool {
    comparison(log,at,Input::Frame(argv),None,complete)
}

pub(crate) open spec fn visit_group(log:History,at:Address,index:int,word:Bytes,complete:bool) -> bool {
    comparison(log,at,Input::Operand(index,word),None,complete)
}

pub(crate) open spec fn visit_agrees(actual:Words,expected:Words,complete:bool) -> bool {
    prefix(actual,expected) && (complete ==> actual==expected)
}

// Splitting argv preserves both a defined expansion and an undefined include.
proof fn vendor_split(files:Files,at:Address,argv:Words,depth:nat,start:int,cut:int)
    requires 0 <= start <= cut <= argv.len(),
    ensures vendor(files,at,argv,depth,start) == match (
        vendor(files,at,argv.take(cut),depth,start),vendor(files,at,argv,depth,cut)
    ) {
        (Some(left),Some(right)) => Some(left+right),
        _ => None,
    },
    decreases cut-start,
{
    reveal(vendor);
    if start < cut {
        assert(argv.take(cut)[start] == argv[start]);
        vendor_split(files,at,argv,depth,start+1,cut);
        if let (Some(head),Some(mid),Some(tail)) = (
            vendor_group(files,at,argv[start],depth,start),
            vendor(files,at,argv.take(cut),depth,start+1),
            vendor(files,at,argv,depth,cut),
        ) {
            assert((head+mid)+tail =~= head+(mid+tail));
        }
    }
}


pub(crate) proof fn start_visit(at:Address,argv:Words)
    ensures visit_fold(History::empty(),at,argv.take(0),true),
{
    assert(argv.take(0)=~=Words::empty());
    empty_frame(at,None);
}

// Compare the words as received by callbacks, before applying any edits.
// A failed or unreached include supplies no constraint on a vendor lookup.
pub(crate) open spec fn uses_original(log:History,at:Address,edited:bool) -> bool {
    !edited || obs::lookup(log,(at,Site::Stage)) is None
}

pub(crate) open spec fn same_contents(log:History,files:Files,edited:bool) -> bool {
    forall|i:int| 0 <= i < log.len() ==> match #[trigger] log[i] {
        Reply::Read(at,path,Some(input)) => uses_original(log,at,edited) ==> files(at,path)==Some(input.contents),
        _ => true,
    }
}

// The universal prefix law has a finite witness even after a failed
// include. Supply only observed inputs, leaving other names literal.
pub(crate) closed spec fn comparable(log:History,argv:Words) -> bool {
    exists|files:Files,d:nat| #[trigger] vendor(files,Address::empty(),argv,d,0) is Some &&
        same_contents(log,files,false)
}

proof fn bound(log:History) -> (n:nat)
    ensures forall|i:int| 0<=i<log.len() ==> (#[trigger] log[i]).key().0.len()<=n,
    decreases log.len(),
{
    if log.len()==0 { 0 } else {
        let d=bound(log.drop_last());
        let n=d+log.last().key().0.len();
        assert forall|i:int| 0<=i<log.len() implies (#[trigger] log[i]).key().0.len()<=n by {
            if i+1<log.len() { assert(log.drop_last()[i]==log[i]); }
        }
        n
    }
}

proof fn finite(files:Files,at:Address,argv:Words,d:nat,i:int)
    requires 0<=i<=argv.len(), forall|a:Address,p:Bytes| a.len()>at.len()+d ==> #[trigger] files(a,p) is None,
    ensures vendor(files,at,argv,d,i) is Some,
    decreases d,argv.len()-i,
{
    if i<argv.len() {
        let child=at.push((i,0));
        if include_word(argv[i]) {
            if let Some(bytes)=files(child,argv[i].skip(1)) {
                finite(files,child,lexer::tokens(bytes),(d-1) as nat,0);
            }
        }
        finite(files,at,argv,d,i+1);
        assert(vendor_group(files,at,argv[i],d,i) is Some);
    }
}

pub(crate) proof fn witness(log:History,argv:Words)
    requires obs::keys(log).no_duplicates(),
    ensures comparable(log,argv),
{
    let files=|at:Address,path:Bytes| match obs::lookup(log,(at,Site::Read)) {
        Some(Reply::Read(_,name,Some(input))) if name==path => Some(input.contents),
        _ => None,
    };
    assert(same_contents(log,files,false)) by {
        assert forall|i:int| 0<=i<log.len() implies (#[trigger] log[i] matches Reply::Read(a,p,Some(r)) ==>
            files(a,p)==Some(r.contents)) by { obs::lookup_observed(log,i); }
    }
    let d=bound(log);
    assert forall|a:Address,p:Bytes| a.len()>d implies #[trigger] files(a,p) is None by {
        let key=(a,Site::Read);
        obs::keys(log).index_of_first_ensures(key);
        if let Some(i)=obs::keys(log).index_of_first(key) { assert(log[i].key()==key); }
    }
    finite(files,Address::empty(),argv,d,0);
}

pub(crate) closed spec fn visited(log:History,argv:Words,complete:bool,files:Files) -> bool {
    forall|d:nat| #[trigger] vendor(files,Address::empty(),argv,d,0) matches Some(expected) ==> {
        let callbacks=reported(log,false);
        prefix(callbacks,expected) && (complete ==> callbacks==expected)
    }
}

pub(crate) proof fn native_visits<I:replay::Session<F,E>,F,E>(
    frame:&F,depth:nat,initial:I,observed:I,output:replay::ReplayResult<I::File,E>,files:Files)
    requires replay::returned(frame,depth,initial,observed,output),
        I::address(frame)==Address::empty(), !I::file_relative(), initial.progress().history.len()==0,
        I::gnu(), same_contents(observed.progress().history,files,false),
    ensures visited(observed.progress().history,I::argv(frame),
        output matches Ok(core::ops::ControlFlow::Continue(_)),files),
{
    reveal(comparison);
    let log=observed.progress().history;
    let argv=I::argv(frame);
    let root=Address::empty();
    assert(log.skip(0) =~= log);

    assert(visit_fold(log,root,argv,observed.progress().fault is None));

    assert forall|d:nat| #[trigger] vendor(files,root,argv,d,0) is Some implies
        visit_agrees(reported(log,false),vendor(files,root,argv,d,0)->Some_0,observed.progress().fault is None) by {
        assert(governing(log,files,None));
        assert(expansion(files,root,Input::Frame(argv),d)==vendor(files,root,argv,d,0));
    }

}

spec fn backing_index<F:OpenFile>(owners:Seq<Arc<F>>, image:Image) -> int {
    choose|i:int| 0 <= i < owners.len() && #[trigger] backs(owners[i],image)
}

proof fn installed_stage<F:OpenFile>(stage:Image,owner:Arc<F>,ready:DescriptorTable,
    installed:InstalledImage)
    requires backs(owner,stage), crate::staged::names_slot(stage.path,owner.slot()),
        inheritance::marked(owner,ready,false),
        install_effects(installed,(ready,installed.4),installed.5),
    ensures installed.3.contains_key(stage.slot), installed.3[stage.slot] == stage.description,
        inheritance::named_description(stage.path,ready) == Some(stage.description),
{
    assert(inheritance::after_exec(owner.slot(),ready) == Some(owner.description()));
    installed_descriptor(installed,(ready,installed.4),installed.5,stage.slot);
}

// A fresh procfs description must name the inherited file. Follow the
// actual Rust reader's individual replies to derive the returned bytes.
fn read_staged<N:Namespace>(input:&mut RegularInput<N>,path:&[u8],remaining:&mut usize,
    Ghost(stage):Ghost<Image>,Ghost(installed):Ghost<InstalledImage>,
    Ghost(contents):Ghost<spec_fn(FileIdentity)->Bytes>)
    -> (r:Result<Vec<u8>,read::ReadError<Os<N>>>)
    requires old(input).events().len()==0, path@==stage.path,
        installed.3.contains_key(stage.slot), installed.3[stage.slot]==stage.description,
        contents(N::inode(stage.description))==stage.bytes,
    ensures read::read_result::<RegularInput<N>>(final(input).events(),stage.path,*old(remaining),*final(remaining),
            match r { Ok(bytes) => Ok(bytes@), Err(e) => Err(e) }),
        ({
            let id=N::inode(installed.3[stage.slot]);
            &&& !path@.contains(0u8) && final(input).available(stage.bytes) ==>
                final(input).budgeted(*old(remaining),*final(remaining),match r {Ok(b)=>Ok(b@),Err(e)=>Err(e)},stage.bytes)
            &&& final(input).identifies(id) && final(input).stable(contents(id)) ==> match r {
                Ok(bytes) => bytes@==stage.bytes && *old(remaining)==*final(remaining)+stage.bytes.len()
                    && (final(input).events()[2] matches FileEvent::Stat(_,Ok((sample,true))) &&
                        sample.sampled_identity()==id),
                Err(_) => *old(remaining)==*final(remaining),
            }
        }),
{
    let ghost budget=*remaining;
    let r=response_open::read_regular(input,path,remaining);
    proof {
        if input.stable(stage.bytes) {
            input.stable_result(path@,budget,*remaining,match &r {Ok(b)=>Ok(b@),Err(e)=>Err(*e)},stage.bytes);
        }
    }
    r
}

// Borrow the staged image when this occurrence's edited spelling names it.
spec fn replay_files(log:History,other:Files) -> Files {
    |at:Address,path:Bytes| {
        match obs::lookup(log,(at,Site::Stage)) {
            Some(Reply::Stage(reg)) if reg.image.path == path => Some(reg.image.bytes),
            _ => other(at,path),
        }
    }
}

pub(crate) type ChildReads = spec_fn(Address,Bytes)->Option<(FileIdentity,Bytes)>;

pub(crate) open spec fn child_bytes(reads:ChildReads) -> Files {
    |at:Address,path:Bytes| match reads(at,path) {
        Some((_,bytes)) => Some(bytes), None => None,
    }
}

pub(crate) closed spec fn child_expands(log:History,installed:InstalledImage,depth:nat,reads:ChildReads) -> bool {
    vendor(child_bytes(reads),Address::empty(),crate::quoting::word_bytes(installed.1.skip(1)),depth,0)
        == Some(reported(log,true))
}

// The kernel resolves reached staged paths in the installed child. These
// projections describe a successful reopen and stable contents of that object.
pub(crate) open spec fn staged_reopens(log:History,installed:InstalledImage,reads:ChildReads,
    object:spec_fn(int)->FileIdentity, contents:spec_fn(FileIdentity)->Bytes) -> bool {
    forall|i:int| 0 <= i < log.len() && (#[trigger] log[i]) is Stage ==> {
        let reg = log[i]->Stage_0;
        &&& installed.3.contains_key(reg.image.slot) ==> {
            let sample = object(installed.3[reg.image.slot]);
            reads(reg.address,reg.image.path) == Some((sample,contents(sample)))
        }
        &&& contents(object(reg.image.description)) == reg.image.bytes
    }
}

// Use the hook's actual captured owners and the actual exec argument tail.
// Each staged occurrence is discharged by the same chronological registration
// that produced its edited field, including nested response images.
pub(crate) proof fn installed_rewrite<F:OpenFile>(
    log:History,depth:nat,owners:Seq<Arc<F>>,ready:DescriptorTable,installed:InstalledImage,
    reads:ChildReads,object:spec_fn(int)->FileIdentity,contents:spec_fn(FileIdentity)->Bytes,
)
    requires
        rewrite_fold(log,Address::empty(),crate::quoting::word_bytes(installed.1.skip(1)),depth),
        same_contents(log,child_bytes(reads),true),
        super::backed(obs::registrations(log),owners),
        obs::encoded_stages(log,|words:Words,bytes:Bytes| gnu_represents(bytes,words)),
        forall|j:int| 0 <= j < owners.len() ==> inheritance::marked(#[trigger] owners[j],ready,false),
        install_effects(installed,(ready,installed.4),installed.5),
        staged_reopens(log,installed,reads,object,contents),
    ensures child_expands(log,installed,depth,reads),
{
    reveal(comparison);
    let actual = child_bytes(reads);
    assert forall|i:int| 0 <= i < log.len() implies effective_read(log,actual,true,#[trigger] log[i]) by {
        if let Reply::Read(at,path,Some(data)) = log[i] {
            let key = (at,Site::Stage);
            match obs::lookup(log,key) {
                Some(Reply::Stage(reg)) => {
                    let j = obs::keys(log).index_of_first(key)->Some_0;
                    obs::keys(log).index_of_first_ensures(key);
                    assert(log[j] == Reply::Stage(reg) && log[j].key() == key);
                    assert(reg.address == at);

                    let staged = |r:Reply| r is Stage;
                    log.lemma_filter_contains(staged,j);
                    let stages = log.filter(staged);
                    let k = choose|k:int| 0 <= k < stages.len() && stages[k] == Reply::Stage(reg);
                    stages.map_values(|r:Reply| r->Stage_0).lemma_index_contains(k);
                    assert(obs::registrations(log).contains(reg));

                    let owner = owners[backing_index(owners,reg.image)];
                    installed_stage(reg.image,owner,ready,installed);
                    assert(reads(at,reg.image.path) == Some((object(reg.image.description),reg.image.bytes)));
                    assert(actual(at,reg.image.path) == Some(reg.image.bytes));
                },
                None => {
                    assert(uses_original(log,at,true));
                    assert(actual(at,path) == Some(data.contents));
                },
                _ => {},
            }
        }
    }

    assert(governing(log,actual,Some(depth)));
    assert(expansion(actual,Address::empty(),Input::Frame(crate::quoting::word_bytes(installed.1.skip(1))),depth)
        == Some(reported(log,true)));
}

// A staged image supplies the bytes at the spelling emitted for this read.
// Other successful reads use the bytes observed at their original spelling.
spec fn effective_read(log:History,files:Files,installed:bool,reply:Reply) -> bool {
    match reply {
        Reply::Read(at,path,Some(data)) => match if installed { obs::lookup(log,(at,Site::Stage)) } else { None } {
            Some(Reply::Stage(reg)) => files(at,reg.image.path) == Some(reg.image.bytes),
            None => files(at,path) == Some(data.contents),
            _ => true,
        },
        _ => true,
    }
}

pub(crate) open spec fn rewrite_fold(log:History,at:Address,actual:Words,depth:nat) -> bool {
    comparison(log,at,Input::Frame(actual),Some(depth),true)
}

pub(crate) open spec fn rewrite_group(log:History,at:Address,index:int,actual:Bytes,depth:nat) -> bool {
    comparison(log,at,Input::Operand(index,actual),Some(depth),true)
}

proof fn slice_lookup(log:History,start:int,end:int,key:obs::Key)
    requires
        0 <= start <= end <= log.len(),
        forall|i:int| 0 <= i < log.len() && (i < start || i >= end) ==>
            #[trigger] log[i].key() != key,
    ensures obs::lookup(log.subrange(start,end),key) == obs::lookup(log,key),
{
    let part = log.subrange(start,end);
    let whole = obs::keys(log);
    let keys = obs::keys(part);
    whole.index_of_first_ensures(key);
    keys.index_of_first_ensures(key);
    match whole.index_of_first(key) {
        Some(i) => {
            assert(log[i].key() == key);
            assert(start <= i < end);
            assert(keys[i-start] == key);
            keys.lemma_index_contains(i-start);
            let j = keys.index_of_first(key)->Some_0;
            assert(whole[start+j] == key);
            assert(j == i-start);
            assert(part[j] == log[i]);
        },
        None => {
            if let Some(j) = keys.index_of_first(key) {
                assert(whole[start+j] == key);
                whole.lemma_index_contains(start+j);
            }
        },
    }
}

pub(crate) proof fn conclude_rewrite(log:History,actual:Words,depth:nat,files:Files)
    requires rewrite_fold(log,Address::empty(),actual,depth), same_contents(log,files,true),
    ensures rewritten_agrees(log,depth,actual,files),
{
    reveal(comparison);
    let effective = replay_files(log,files);
    assert forall|i:int| 0 <= i < log.len() implies effective_read(log,effective,true,#[trigger] log[i]) by {
        if let Reply::Read(at,path,Some(data)) = log[i] {
            if obs::lookup(log,(at,Site::Stage)) is None {
                assert(uses_original(log,at,true));
                assert(files(at,path) == Some(data.contents));
            }
        }
    }

    assert(governing(log,effective,Some(depth)));
    assert(expansion(effective,Address::empty(),Input::Frame(actual),depth) == Some(reported(log,true)));
}

pub(crate) closed spec fn rewritten_agrees(log:History,depth:nat,actual:Words,files:Files) -> bool {
    vendor(replay_files(log,files),Seq::empty(),actual,depth,0) == Some(reported(log,true))
}

pub(crate) proof fn native_rewrite<I:replay::Session<F,E>,F,E>(frame:&F,depth:nat,initial:I,observed:I,
    output:replay::ReplayResult<I::File,E>,files:Files)
    requires
        replay::returned(frame,depth,initial,observed,output),
        obs::encoded_stages(observed.progress().history,I::encoding()),
        output matches Ok(core::ops::ControlFlow::Continue(_)),
        I::address(frame).len() == 0,
        !I::file_relative() && I::replay_mode(frame),
        initial.progress().history.len() == 0,
        I::gnu(),
        forall|word:Bytes| #[trigger] I::ordinary(word) ==> !obs::gnu_include(word),
        I::encoding() == |argv:Words,bytes:Bytes| gnu_represents(bytes,argv),
        obs::gnu_profile(observed.progress().history,I::argv(frame)),
        same_contents(observed.progress().history,files,true),
    ensures {
        let actual = match output {
            Ok(core::ops::ControlFlow::Continue(Some((args,_)))) => crate::quoting::word_bytes(args@),
            _ => I::argv(frame),
        };
        rewritten_agrees(observed.progress().history,depth,actual,files)
    },
{
    let log=observed.progress().history;
    let actual=match output {
        Ok(core::ops::ControlFlow::Continue(Some((args,_)))) => crate::quoting::word_bytes(args@),
        _ => I::argv(frame),
    };
    assert(I::address(frame) =~= Address::empty());
    assert(log.skip(0) =~= log);
    assert(replay::gnu_rewrite::<F,I>());
    conclude_rewrite(log,actual,depth,files);
}

/// The callback sees an original prefix. A successful replay interprets
/// the accepted words at the native depth and must expand completely.
pub(crate) enum Input {
    Frame(Words),
    Operand(int, Bytes),
}

spec fn expansion(files:Files, at:Address, input:Input, depth:nat) -> Option<Words> {
    match input {
        Input::Frame(argv) => vendor(files,at,argv,depth,0),
        Input::Operand(index,word) => vendor_group(files,at,word,depth,index),
    }
}


spec fn governing(log:History, files:Files, installed:Option<nat>) -> bool {
    forall|i:int| 0 <= i < log.len() ==> effective_read(log,files,installed is Some,#[trigger] log[i])
}

spec fn agrees(expected:Option<Words>, actual:Words, installed:bool, complete:bool) -> bool {
    if installed { expected==Some(actual) }
    else { expected matches Some(words) ==> visit_agrees(actual,words,complete) }
}

#[verifier::opaque]
pub(crate) closed spec fn comparison(log:History, at:Address, input:Input, installed:Option<nat>, complete:bool) -> bool {
    forall|files:Files,depth:nat| governing(log,files,installed) && (installed is Some ==> depth==installed->Some_0) ==>
        agrees(#[trigger] expansion(files,at,input,depth),reported(log,installed is Some),installed is Some,complete)
}

proof fn restrict(log:History,start:int,end:int,files:Files,installed:Option<nat>)
    requires governing(log,files,installed), 0<=start<=end<=log.len(),
        installed is Some ==> forall|i:int,j:int| start<=i<end && 0<=j<log.len()
            && (j<start || j>=end) && (#[trigger] log[i]) is Read ==>
            #[trigger] log[j].key() != (log[i]->Read_0,Site::Stage),
    ensures governing(log.subrange(start,end),files,installed),
{

    let part=log.subrange(start,end);
    assert forall|i:int| 0<=i<part.len() implies effective_read(part,files,installed is Some,#[trigger] part[i]) by {
        assert(part[i]==log[start+i]);
        if installed is Some && part[i] is Read {
            slice_lookup(log,start,end,(part[i]->Read_0,Site::Stage));
        }
    }
}

pub(crate) proof fn empty_frame(at:Address,installed:Option<nat>)
    ensures comparison(History::empty(),at,Input::Frame(Words::empty()),installed,true),
{
    reveal(comparison);
    assert(reported(History::empty(),installed is Some)=~=Words::empty());
}

pub(crate) proof fn quiet(log:History, at:Address, index:int, spelling:Bytes)
    requires log.len()==0 || log.len()==1 && !(log[0] is Word),
    ensures comparison(log,at,Input::Operand(index,spelling),None,false),
{
    reveal(comparison);
    if log.len()==1 {
        assert(log=~=seq![log[0]]);
        observed_single(log[0],None);
    } else {
        assert(log=~=History::empty());
    }
    assert(reported(log,false)=~=Words::empty());
}

pub(crate) proof fn ordinary(group:Reply,reply:Reply,at:Address,index:int,word:Bytes,installed:Option<nat>,complete:bool)
    requires group is Group, reply is Word, reply->Word_2.word.len()==1,
        word == callback_word(reply->Word_2,installed is Some),
        !include_word(word),
    ensures comparison(seq![group,reply],at,Input::Operand(index,word),installed,complete),
{
    reveal(comparison);
    observed_single(group,installed);
    observed_single(reply,installed);
    observed_join(seq![group],seq![reply],installed);
    assert(seq![group,reply]=~=seq![group]+seq![reply]);
    assert(reported(seq![group,reply],installed is Some)=~=seq![word]);
}

pub(crate) proof fn carry(body:History, reply:Reply, first:bool, at:Address, index:int,
    word:Bytes, installed:Option<nat>, completed_before:bool, complete:bool)
    requires comparison(body,at,Input::Operand(index,word),installed,completed_before),
        complete ==> completed_before,
        !(reply is Word), !(reply is Read), installed is Some ==> reply.key().1 != Site::Stage,
    ensures comparison(if first { seq![reply]+body } else { body+seq![reply] },
        at,Input::Operand(index,word),installed,complete),
{
    reveal(comparison);
    let log=if first { seq![reply]+body } else { body+seq![reply] };
    let begin=if first { 1int } else { 0int };
    let end=begin+body.len();
    observed_single(reply,installed);
    observed_join(if first { seq![reply] } else { body },if first { body } else { seq![reply] },installed);
    let input=Input::Operand(index,word);
    assert(log.subrange(begin,end)=~=body);
    assert forall|files:Files,d:nat| governing(log,files,installed) && (installed is Some ==> d==installed->Some_0)
        implies agrees(#[trigger] expansion(files,at,input,d),reported(log,installed is Some),installed is Some,complete) by {
        assert forall|i:int,j:int| installed is Some && begin<=i<end && 0<=j<log.len() && (j<begin || j>=end) && (#[trigger] log[i]) is Read implies
            #[trigger] log[j].key() != (log[i]->Read_0,Site::Stage) by { assert(log[j]==reply); }
        restrict(log,begin,end,files,installed);
        assert(agrees(expansion(files,at,input,d),reported(body,installed is Some),installed is Some,completed_before));
    }
}

pub(crate) proof fn extend(left:History,part:History,at:Address,argv:Words,index:int,installed:Option<nat>,complete:bool)
    requires 0<=index<argv.len(), installed is Some ==> complete,
        comparison(left,at,Input::Frame(argv.take(index)),installed,true),
        comparison(part,at,Input::Operand(index,argv[index]),installed,complete),
        installed is Some ==> obs::fresh(left,obs::group_suffix(at,index))
            && (forall|j:int| 0<=j<part.len() ==> (obs::group_suffix(at,index))(#[trigger] part[j].key())),
    ensures comparison(left+part,at,Input::Frame(if complete { argv.take(index+1) } else { argv }),installed,complete),
{
    reveal(comparison);
    let log=left+part;
    let cut=left.len() as int;
    let region=obs::group_suffix(at,index);
    let words=if complete { argv.take(index+1) } else { argv };
    let input=Input::Frame(words);
    let prefix_input=Input::Frame(argv.take(index));
    let argument=Input::Operand(index,argv[index]);
    assert(words[index]==argv[index] && words.take(index)=~=argv.take(index));
    assert(log.subrange(0,cut)=~=left && log.subrange(cut,log.len() as int)=~=part);
    observed_join(left,part,installed);
    if installed is Some {
        assert forall|i:int,j:int| 0<=i<log.len() && 0<=j<log.len() && (i<cut)!=(j<cut)
            && (#[trigger] log[i]) is Read implies #[trigger] log[j].key()!=(log[i]->Read_0,Site::Stage) by {
            assert(region((log[i]->Read_0,Site::Read)) == region((log[i]->Read_0,Site::Stage)));

            assert forall|k:int| 0<=k<log.len() implies region(#[trigger] log[k].key()) == (k>=cut) by {
                if k<cut { assert(log[k]==left[k]); } else { assert(log[k]==part[k-cut]); }
            }
            assert(log[i].key()==(log[i]->Read_0,Site::Read));
            assert(region(log[i].key()) != region(log[j].key()));
        }
    }
    assert forall|files:Files,d:nat| governing(log,files,installed) && (installed is Some ==> d==installed->Some_0)
        implies agrees(#[trigger] expansion(files,at,input,d),reported(log,installed is Some),installed is Some,complete) by {
        restrict(log,0,cut,files,installed);
        restrict(log,cut,log.len() as int,files,installed);
        vendor_split(files,at,words,d,0,index);
        reveal(vendor);
        let head=expansion(files,at,prefix_input,d);
        let item=expansion(files,at,argument,d);
        let tail=vendor(files,at,words,d,index+1);
        assert(agrees(head,reported(left,installed is Some),installed is Some,true));
        assert(agrees(item,reported(part,installed is Some),installed is Some,complete));
        if complete { assert(tail == Some(Words::empty())); }
        let expected=expansion(files,at,input,d);
        if let Some(all)=expected {
            let a=head->Some_0;
            let b=item->Some_0;
            let c=tail->Some_0;
            assert(all == a+(b+c));
            if installed is None {
                combined(reported(part,false),b,Words::empty(),c);
                combined(a,a,reported(part,false),b+c);
            }
        }
    }
}

pub(crate) proof fn descend(read:Reply,body:History,stage:Option<Reply>,at:Address,index:int,
    installed:Option<nat>,finished:bool,complete:bool)
    requires
        complete ==> finished,
        read matches Reply::Read(child,path,Some(data))
            && child==at.push((index,0)) && path.len()>0
            && data.prepared==data.decoded && lexer::decoded(data.contents,data.decoded),
        installed is Some ==> installed->Some_0 > 0 && complete && obs::fresh(body,
            |key:obs::Key| key.0==at.push((index,0)) && (key.1==Site::Read || key.1==Site::Stage)),
        match stage {
            Some(Reply::Stage(reg)) => reg.address==at.push((index,0))
                && (installed is Some ==> reg.image.path.len()>0 && gnu_represents(reg.image.bytes,reg.image.words)),
            Some(Reply::FailedStage(place)) => place==at.push((index,0)) && installed is None,
            Some(_) => false,
            None => true,
        },
        comparison(body,at.push((index,0)),Input::Frame(descended_words(read,stage,installed)),
            if let Some(d)=installed { Some((d-1) as nat) } else { None }, finished),
    ensures comparison(seq![read]+body+order::optional_reply(stage),at,
        Input::Operand(index,seq![b'@']+descended_path(read,stage,installed)),installed,complete),
{
    reveal(comparison);
    let child = at.push((index,0));
    let stage_key = (child,Site::Stage);
    let suffix = order::optional_reply(stage);
    let log = seq![read]+body+suffix;
    let end = (1+body.len()) as int;
    let words = descended_words(read,stage,installed);
    let path = descended_path(read,stage,installed);
    let input = Input::Operand(index,seq![b'@']+path);
    let body_input = Input::Frame(words);
    let child_mode=if let Some(d)=installed { Some((d-1) as nat) } else { None };
    assert(path.len()>0 && (seq![b'@']+path).skip(1)=~=path && include_word(seq![b'@']+path));
    observed_single(read,installed);
    if let Some(reply) = stage { observed_single(reply,installed); }
    observed_join(seq![read],body,installed);
    observed_join(seq![read]+body,suffix,installed);
    assert(reported(log,installed is Some)=~=reported(body,installed is Some));
    assert(log[0]==read);
    assert((child_mode is Some)==(installed is Some));
    assert(log.subrange(1,end)=~=body && log.subrange(end,log.len() as int)=~=suffix);
    if installed is Some {
        assert forall|j:int| 0<=j<end implies #[trigger] log[j].key()!=stage_key by {
            if j==0 { assert(log[j]==read); }
            else { assert(log[j]==body[j-1]); }
        }
        slice_lookup(log,end,log.len() as int,stage_key);
        if let Some(reply)=stage {
            assert(obs::keys(suffix)=~=seq![stage_key]);
            obs::lookup_observed(suffix,0);
        } else {
            assert(obs::keys(suffix)=~=Seq::<obs::Key>::empty());
            obs::keys(suffix).index_of_first_ensures(stage_key);
        }
        assert(obs::lookup(log,stage_key)==stage);
        assert forall|i:int,j:int| 1<=i<end && 0<=j<log.len() && (j<1 || j>=end) && (#[trigger] log[i]) is Read implies
            #[trigger] log[j].key()!=(log[i]->Read_0,Site::Stage) by {
            assert(log[i]==body[i-1]);
            assert(body[i-1].key()!=(child,Site::Read));
            assert(log[i].key()==(log[i]->Read_0,Site::Read));
            if j==0 { assert(log[j]==read); }
            else { assert(log[j]==suffix[j-end] && log[j].key()==stage_key); }
        }
    }
    let data=read->Read_2->Some_0;
    let bytes=match (installed,stage) { (Some(_),Some(Reply::Stage(reg))) => reg.image.bytes, _ => data.contents };
    if let (Some(_),Some(Reply::Stage(reg))) = (installed,stage) {
        lexer::encoded_tokens(bytes,reg.image.words);
    } else {
        lexer::decoded_tokens(bytes,data.decoded);
    }
    assert(words==lexer::tokens(bytes));
    assert forall|files:Files,d:nat| governing(log,files,installed) && (installed is Some ==> d==installed->Some_0)
        implies agrees(#[trigger] expansion(files,at,input,d),reported(log,installed is Some),installed is Some,complete) by {
        restrict(log,1,end,files,installed);
        assert(files(child,path)==Some(bytes));
        let expected=expansion(files,at,input,d);
        if d>0 {
            assert(expected==expansion(files,child,body_input,(d-1) as nat));
            assert(comparison(body,child,body_input,child_mode,finished));
            assert(governing(body,files,child_mode) && (child_mode is Some ==> (d-1) as nat==child_mode->Some_0));
            assert(agrees(expansion(files,child,body_input,(d-1) as nat),reported(body,child_mode is Some),child_mode is Some,finished));
        } else {
            assert(expected is None);
        }
    }
}

pub(crate) open spec fn descended_path(read:Reply,stage:Option<Reply>,installed:Option<nat>) -> Bytes {
    match (installed,stage) { (Some(_),Some(Reply::Stage(reg))) => reg.image.path, _ => read->Read_1 }
}

pub(crate) open spec fn descended_words(read:Reply,stage:Option<Reply>,installed:Option<nat>) -> Words {
    match (installed,stage) { (Some(_),Some(Reply::Stage(reg))) => reg.image.words, _ => read->Read_2->Some_0.prepared }
}

}
