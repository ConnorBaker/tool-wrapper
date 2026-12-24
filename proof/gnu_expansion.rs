//! Compare native response visits with the pinned C-locale GNU expansion.

use super::{Address, Context, Image, Operand, Words};
use crate::response_walker::{Syntax, Vocabulary, built_in};
use crate::{
    chronology::{self as order, End, Occurrence, Work},
    exec_runtime::installed_fd,
    file_identity::FileIdentity,
    native_direct_output::PathIo,
    native_invocation::InstalledImage,
    observations::{self as obs, History, Reply, Site},
    quoting::{gnu_represents, tujob_gnu as lexer},
    read_budget as read,
    replay::{self, ReplayResult, prefix},
    response_open::RegularInput,
    staged::OpenFile,
};
use core::ops::ControlFlow;
use std::{ffi::OsStr, os::unix::ffi::OsStrExt};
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
    log.filter(|reply:Reply| reply is Word)
        .map_values(|reply:Reply| callback_word(reply->Word_2,installed))
}

pub(crate) open spec fn callback_word(word:super::Observation,installed:bool) -> Bytes {
    if installed { word.replacement.unwrap_or(word.word[0]) } else { word.word[0] }
}

proof fn observed_join(a:History,b:History,installed:bool)
    ensures reported(a+b,installed)==reported(a,installed)+reported(b,installed),
{}

pub(crate) proof fn observed_single(reply:Reply,installed:bool)
    ensures reported(seq![reply],installed) ==
        if reply is Word { seq![callback_word(reply->Word_2,installed)] } else { Words::empty() },
{
    reveal_with_fuel(Seq::filter,2);
    assert(reported(seq![reply],installed)=~=
        if reply is Word { seq![callback_word(reply->Word_2,installed)] } else { Words::empty() });
}

proof fn combined(a:Words,left:Words,b:Words,right:Words)
    requires prefix(a,left), prefix(b,right), a == left || b.len() == 0,
    ensures prefix(a+b,left+right),
{}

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

// Compare the words as received by callbacks, before applying any edits.
// A failed or unreached include supplies no constraint on a vendor lookup.
pub(crate) open spec fn uses_original(log:History,at:Address,edited:bool) -> bool {
    !edited || match obs::lookup(log,(at,Site::Return)) {
        Some(Reply::Stage(_) | Reply::FailedStage(..)) => false,
        _ => true,
    }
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

pub(crate) proof fn native_visits<S:Syntax>(orig:Words,depth:nat,log:History,output:ReplayResult,files:Files)
    requires replay::ordered::<S>(orig,depth,log,output), built_in::<S>(), same_contents(log,files,false),
    ensures visited(log,orig,output matches Ok(ControlFlow::Continue(_)),files),
{
    assert forall|d:nat| #[trigger] vendor(files,Address::empty(),orig,d,0) is Some implies
        visit_agrees(reported(log,false),vendor(files,Address::empty(),orig,d,0)->Some_0,output matches Ok(ControlFlow::Continue(_))) by {
        interpret::<S>(orig,depth,log,output,files,false,d);
    }
}

// A fresh procfs description must name the inherited file. Follow the
// actual Rust reader's individual replies to derive the returned bytes.
fn read_staged<N:PathIo>(input:&mut RegularInput<N>,path:&[u8],remaining:&mut usize,
    Ghost(stage):Ghost<Image>,Ghost(installed):Ghost<InstalledImage>,
    Ghost(contents):Ghost<spec_fn(FileIdentity)->Bytes>)
    -> (r:Result<Vec<u8>,read::ReadError>)
    requires old(input).unused(), path@==stage.path,
        installed.3.contains_key(stage.slot), installed.3[stage.slot]==stage.description,
        contents(crate::file_identity::inode(stage.description))==stage.bytes,
    ensures read::read_result(final(input),stage.path,*old(remaining),*final(remaining),
            match r { Ok(bytes) => Ok(bytes@), Err(e) => Err(e) }),
        ({
            let id=crate::file_identity::inode(installed.3[stage.slot]);
            &&& !path@.contains(0u8) && final(input).available(stage.bytes) ==>
                final(input).budgeted(*old(remaining),*final(remaining),match r {Ok(b)=>Ok(b@),Err(e)=>Err(e)},stage.bytes)
            &&& final(input).identifies(id) && final(input).stable(contents(id)) ==> match r {
                Ok(bytes) => bytes@==stage.bytes && *old(remaining)==*final(remaining)+stage.bytes.len()
                    && (final(input).sample() matches Some(sample) && sample.regular &&
                        sample.version.sampled_identity()==id),
                Err(_) => *old(remaining)==*final(remaining),
            }
        }),
{
    let ghost budget=*remaining;
    let r=read::read_regular(input,OsStr::from_bytes(path),remaining);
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
        if uses_original(log,at,true) { other(at,path) } else {
            match obs::lookup(log,(at,Site::Return)) {
                Some(Reply::Stage(reg)) if reg.image.path == path => Some(reg.image.bytes),
                _ => other(at,path),
            }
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

// Every stage in a successful walk supplies the bytes at the emitted
// spelling. Read the actual child descriptor table at this boundary.
spec fn supplies(log:History,files:Files) -> bool {
    forall|i:int| 0<=i<log.len() ==> (#[trigger] log[i] matches Reply::Stage(reg) ==>
        files(reg.address,reg.image.path)==Some(reg.image.bytes))
}

pub(crate) proof fn installed_rewrite<F:OpenFile,S:Syntax>(
    root:Words,output:ReplayResult,
    log:History,depth:nat,owners:Seq<F>,installed:InstalledImage,
    reads:ChildReads,object:spec_fn(int)->FileIdentity,contents:spec_fn(FileIdentity)->Bytes,
)
    requires
        replay::ordered::<S>(root,depth,log,output), built_in::<S>(), output matches Ok(ControlFlow::Continue(_)),
        argv(root,output)==crate::quoting::word_bytes(installed.1.skip(1)),
        same_contents(log,child_bytes(reads),true),
        super::backed(log,owners),
        forall|j:int| 0 <= j < owners.len() ==>
            installed_fd(installed.3,(#[trigger] owners[j]).slot()) == Some(owners[j].description()),
        staged_reopens(log,installed,reads,object,contents),
    ensures child_expands(log,installed,depth,reads),
{
    assert forall|i:int| 0<=i<log.len() implies (#[trigger] log[i] matches Reply::Stage(reg) ==>
        child_bytes(reads)(reg.address,reg.image.path)==Some(reg.image.bytes)) by {
        if let Reply::Stage(reg)=log[i] {
            log.lemma_index_contains(i);
            let owner=owners[reg.owner];
            assert(installed_fd(installed.3,owner.slot()) == Some(owner.description()));
        }
    }
    interpret::<S>(root,depth,log,output,child_bytes(reads),true,depth);
}

pub(crate) closed spec fn rewritten_agrees(log:History,depth:nat,actual:Words,files:Files) -> bool {
    vendor(replay_files(log,files),Seq::empty(),actual,depth,0) == Some(reported(log,true))
}

pub(crate) open spec fn argv(root:Words,output:ReplayResult) -> Words {
    match output {
        Ok(core::ops::ControlFlow::Continue(Some(prepared))) => crate::quoting::word_bytes(prepared.args@),
        _ => root,
    }
}

pub(crate) proof fn native_rewrite<S:Syntax>(root:Words,depth:nat,log:History,output:ReplayResult,files:Files)
    requires replay::ordered::<S>(root,depth,log,output), built_in::<S>(), output matches Ok(ControlFlow::Continue(_)),
        same_contents(log,files,true),
    ensures rewritten_agrees(log,depth,argv(root,output),files),
{
    let image=replay_files(log,files);
    assert forall|i:int| 0<=i<log.len() implies (#[trigger] log[i] matches Reply::Stage(reg) ==>
        image(reg.address,reg.image.path)==Some(reg.image.bytes)) by { obs::lookup_observed(log,i); }
    assert(same_contents(log,image,true));
    interpret::<S>(root,depth,log,output,image,true,depth);
}

spec fn agrees(expected:Option<Words>,actual:Words,installed:bool,complete:bool) -> bool {
    if installed { expected==Some(actual) }
    else { expected matches Some(words) ==> visit_agrees(actual,words,complete) }
}

// A non-word contributes no callbacks. File selection belongs to each
// occurrence and is settled at its return, even for an unchanged child.
proof fn trim(log:History,event:Reply,first:bool,editing:bool)
    requires log.len()>0, event==if first {log[0]} else {log.last()}, !(event is Word),
    ensures reported(log,editing)==reported(if first {log.skip(1)} else {log.drop_last()},editing),
{
    let body=if first {log.skip(1)} else {log.drop_last()};
    if first {
        assert(log =~= seq![event]+body);
        observed_join(seq![event],body,editing);
    } else {
        assert(log =~= body+seq![event]);
        observed_join(body,seq![event],editing);
    }
    observed_single(event,editing);
}

proof fn extend(left:History,part:History,at:Address,argv:Words,i:int,files:Files,d:nat,editing:bool,complete:bool)
    requires 0<=i<argv.len(), editing ==> complete,
        agrees(vendor(files,at,argv.take(i),d,0),reported(left,editing),editing,true),
        agrees(vendor_group(files,at,argv[i],d,i),reported(part,editing),editing,complete),
    ensures agrees(vendor(files,at,if complete {argv.take(i+1)} else {argv},d,0),reported(left+part,editing),editing,complete),
{
    let words=if complete {argv.take(i+1)} else {argv};
    assert(words[i]==argv[i] && words.take(i)=~=argv.take(i));
    observed_join(left,part,editing);
    vendor_split(files,at,words,d,0,i);
    reveal(vendor);
    let head=vendor(files,at,argv.take(i),d,0);
    let item=vendor_group(files,at,argv[i],d,i);
    let tail=vendor(files,at,words,d,i+1);
    if complete { assert(tail==Some(Words::empty())); }
    if let Some(all)=vendor(files,at,words,d,0) {
        let a=head->Some_0;
        let b=item->Some_0;
        let c=tail->Some_0;
        assert(all==a+(b+c));
        if !editing {
            combined(reported(part,false),b,Words::empty(),c);
            combined(a,a,reported(part,false),b+c);
        }
    }
}

// Interpret one completed or interrupted history. Every subinterval uses
// the same source words, grammar receipts and vendor file observations.
struct Grammar { all:History, editing:bool, files:Files }

impl Grammar {
    spec fn admits(self, r:Reply) -> bool {
        &&& r matches Reply::Read(at,path,Some(data)) ==> uses_original(self.all,at,self.editing) ==>
            (self.files)(at,path)==Some(data.contents)
        &&& r matches Reply::Reuse(at) ==> uses_original(self.all,at,self.editing)
        &&& obs::gnu_reply(r)
        &&& self.editing ==> match r {
            Reply::Word(_,_,word) => !include_word(callback_word(word,true)),
            Reply::Stage(reg) => (self.files)(reg.address,reg.image.path)==Some(reg.image.bytes) && reg.image.path.len()>0 && gnu_represents(reg.image.bytes,reg.image.words),
            _ => true,
        }
    }
    spec fn accepts(self,log:History) -> bool {
        forall|i:int| 0<=i<log.len() ==> self.admits(#[trigger] log[i])
    }
}

proof fn grammar(g:Grammar, ordinary:spec_fn(Bytes)->bool)
    requires same_contents(g.all,g.files,g.editing), g.editing ==> supplies(g.all,g.files), obs::gnu_profile(g.all), obs::keys(g.all).no_duplicates(),
        g.editing ==> obs::encoded_stages(g.all,|words:Words,bytes:Bytes| gnu_represents(bytes,words)),
        g.editing ==> obs::admissible(g.all,ordinary),
        g.editing ==> forall|w:Bytes| #[trigger] ordinary(w) ==> !include_word(w),
    ensures g.accepts(g.all),
{
    let log=g.all;
    assert forall|i:int| 0<=i<log.len() implies g.admits(#[trigger] log[i]) by {
        obs::lookup_observed(log,i);
        assert(obs::gnu_reply(log[i]));
        if g.editing && obs::replacement(log[i]) {
            assert(obs::admitted_word(log,i,ordinary));
            let part=log.take(i+1);
            assert(part.last()==log[i] && part[i-1]==log[i-1]);
            assert(obs::gnu_reply(log[i-1]));
            let prefix=log[i-1]->Group_2->Some_0.1;
            let value=log[i]->Word_2.replacement->Some_0;
            assert(prefix+value =~= value);
        }
    }
}

// Peel off the last group or field in a nonempty interval.
proof fn parts(log:History,h:Occurrence,w:Work,end:End) -> (p:(int,End))
    requires order::segment(log,h,w,end), log.len()>0,
    ensures 0<=p.0<log.len(), order::segment(log.take(p.0),h,w,p.1),
        order::item(log.skip(p.0),h,w,p.1,end),
{
    reveal(order::segment);
    reveal(order::split);
    let p=choose|p:(int,End)| 0<=p.0<log.len() && ((#[trigger] log[p.0]) is Group || log[p.0] is Field)
        && order::split(log,h,w,end,p.0,p.1);
    p
}

spec fn words_after(orig:Words,end:End,editing:bool) -> Words {
    match end {
        End::At(i,words,_) => (if editing {words} else {orig}).take(i),
        _ => orig,
    }
}

#[verifier::spinoff_prover]
proof fn frame(g:Grammar,h:Occurrence,log:History,end:End,d:nat)
    requires g.editing ==> d==h.depth, g.accepts(log), !h.relative,
        order::segment(log,h,Work::Frame,end), g.editing ==> end is At,
    ensures agrees(vendor(g.files,h.context.at,words_after(h.context.words,end,g.editing),d,0),reported(log,g.editing),g.editing,end is At),
        match end {
            End::At(i,words,_) => 0<=i<=h.context.words.len() && words.len()==h.context.words.len() && words.skip(i)==h.context.words.skip(i),
            _ => end is Cut,
        },
    decreases log.len(), 3int,
{
    let orig=h.context.words;
    let at=h.context.at;
    if log.len()==0 {
        reveal(order::segment);
        assert(log =~= History::empty());
        assert(orig.take(0)=~=Words::empty());
        assert(reported(log,g.editing)=~=Words::empty());
        return;
    }
    let (cut,prior)=parts(log,h,Work::Frame,end);
    let i=prior->At_0;
    let before=prior->At_1;
    let (left,part)=(log.take(cut),log.skip(cut));
    assert(prior is At && log =~= left+part);
    frame(g,h,left,prior,d);
    assert(before[i]==before.skip(i)[0] && orig[i]==orig.skip(i)[0]);
    let choice=part[0]->Group_2;
    let word=orig[i];
    assert(g.admits(part[0]));
    let all=if g.editing {end->At_1} else {orig};
    if end is At {
        let revised=end->At_1;
        assert(end->At_0==i+1 && revised.take(i) =~= before.take(i));
        assert(revised.skip(i+1) =~= before.skip(i+1));
        assert(before.skip(i+1) =~= before.skip(i).skip(1));
        assert(orig.skip(i+1) =~= orig.skip(i).skip(1));
    }
    if part.len()==1 {
        assert(part =~= seq![part[0]]);
        observed_single(part[0],false);
    } else if choice->Some_0.2 is Word {
        assert(g.admits(part[1]));
        assert(part =~= seq![part[0],part[1]]);
        assert(all[i] =~= callback_word(part[1]->Word_2,g.editing));
        observed_single(part[0],g.editing);
        observed_single(part[1],g.editing);
        observed_join(seq![part[0]],seq![part[1]],g.editing);
        assert(part =~= seq![part[0]]+seq![part[1]]);
        assert(reported(part,g.editing)=~=seq![all[i]]);
    } else {
        assert(word =~= seq![b'@']+word.skip(1));
        let raw=word.skip(1);
        let fields=part.skip(1);
        let start=Work::Fields(i,Operand { context:h.context, bytes:raw, sep:None },prior->At_2);
        let done=if end is Cut { End::Cut } else {
            let edit=choose|edit:Option<Bytes>| order::segment(fields,h,start,End::Done(edit,end->At_2))
                && end== #[trigger] order::group_result(before,i+1,seq![b'@'],edit,end->At_2);
            End::Done(edit,end->At_2)
        };
        assert(g.accepts(fields));
        trim(part,part[0],true,g.editing);
        operand(g,h,fields,i,word,done,prior->At_2,d);
        assert(all[i] == spelling(g,word,done));
        assert(part =~= seq![part[0]]+fields);
    }
    extend(left,part,at,all,i,g.files,d,g.editing,end is At);
    assert(words_after(orig,end,g.editing)==if end is At {all.take(i+1)} else {all});
}

// A GNU operand has one field, no separators and no relative rebasing.
spec fn spelling(g:Grammar,word:Bytes,end:End) -> Bytes {
    match end {
        End::Done(Some(path),_) | End::Scan(_,Some(path),_) => if g.editing {seq![b'@']+path} else {word},
        _ => word,
    }
}

#[verifier::spinoff_prover]
proof fn operand(g:Grammar,h:Occurrence,log:History,i:int,word:Bytes,end:End,missed:bool,d:nat)
    requires g.editing ==> d==h.depth, g.accepts(log), !h.relative, include_word(word), obs::original(h.context,i)==Some(word),
        order::segment(log,h,Work::Fields(i,Operand { context:h.context, bytes:word.skip(1), sep:None },missed),end), g.editing ==> !(end is Cut),
    ensures
        (end is Done || end is Cut || end is Scan),
        end matches End::Scan(cursor,edit,_) ==> if cursor==0 {log.len()==0 && edit is None} else {cursor==word.len()-1},
        (end is Scan && end->Scan_0==0) || agrees(vendor_group(g.files,h.context.at,spelling(g,word,end),d,i),reported(log,g.editing),g.editing,!(end is Cut)),
    decreases log.len(), 2int,
{
    if log.len()==0 {
        reveal(order::segment);
        assert(reported(log,g.editing)=~=Words::empty());
        return;
    }
    let raw=word.skip(1);
    let (cut,prior)=parts(log,h,Work::Fields(i,Operand { context:h.context, bytes:raw, sep:None },missed),end);
    let cursor=prior->Scan_0;
    let left=log.take(cut);
    let part=log.skip(cut);
    let scan=part[0];
    assert(prior is Scan && g.admits(scan));
    if cut>0 {
        assert(cursor==raw.len()) by {
            reveal(order::field_tail);
            let (j,_)=parts(left,h,Work::Fields(i,Operand { context:h.context, bytes:raw, sep:None },missed),prior);
            assert(g.admits(left.skip(j)[0]));
        }
        assert(log =~= left+seq![scan]);
        assert(log.last()==scan && log.drop_last() =~= left);
        trim(log,scan,false,g.editing);
        operand(g,h,left,i,word,prior,missed,d);
        assert(end is Cut || spelling(g,word,prior)==spelling(g,word,end));
        return;
    }
    assert(prior == End::Scan(0,None,missed)) by { reveal(order::segment); }
    if log.len()==1 && end is Cut {
        assert(log =~= seq![scan]);
        observed_single(scan,false);
    } else {
        let field=scan->Field_3->Ok_0->Some_0;
        assert(part==log && field.filename(raw) =~= raw);
        let tail=log.skip(1);
        let value=spelling(g,word,end);
        let at=h.context.at;
        reveal(order::field_tail);
        assert(order::field_tail(tail,h,i,Operand { context:h.context, bytes:raw, sep:None },field,None,missed,end));
        trim(log,scan,true,g.editing);
        if tail.len()>0 && tail.last() is Encode && tail.last()->Encode_0==at.push((i,0)) {
            let encode=tail.last();
            assert(g.admits(encode));
            let child=tail.drop_last();
            let path=encode->Encode_1;
            let choice=Ok(Some(path));
            assert(order::child_visit(child,h.context.at.push((i,0)),h.depth,h.relative,raw,choice));
            assert(g.accepts(child));
            trim(tail,encode,false,g.editing);
            nested(g,h,child,i,word,choice,d);
            reveal(crate::byte_edits::splice);
            assert(crate::byte_edits::splice(raw.len(),raw,0,raw.len() as int,path) =~= path);
            assert(tail =~= child + seq![encode]);
        } else {
            let decision=if order::child_visit(tail,h.context.at.push((i,0)),h.depth,h.relative,raw,Err(())) && end is Cut {Err(())} else {Ok(None)};
            assert(g.accepts(tail));
            nested(g,h,tail,i,word,decision,d);
            assert(value==word && word =~= seq![b'@']+raw);
        }
    }
}

#[verifier::spinoff_prover]
proof fn nested(g:Grammar,h:Occurrence,log:History,i:int,word:Bytes,choice:order::Child,d:nat)
    requires g.editing ==> d==h.depth, g.accepts(log), !h.relative, include_word(word),
        order::child_visit(log,h.context.at.push((i,0)),h.depth,h.relative,word.skip(1),choice), g.editing ==> choice is Ok,
    ensures agrees(vendor_group(g.files,h.context.at,if g.editing {seq![b'@']+choice->Ok_0.unwrap_or(word.skip(1))} else {word},d,i),
            reported(log,g.editing),g.editing,choice is Ok),
    decreases log.len(), 1int,
{
    reveal_with_fuel(order::child_visit,2);
    reveal(order::complete);
    let at=h.context.at.push((i,0));
    assert(word =~= seq![b'@']+word.skip(1));
    if log.len()==0 || log[0]->Read_2 is None {
        if log.len()>0 { assert(log =~= seq![log[0]]); observed_single(log[0],false); }
        assert(reported(log,g.editing)=~=Words::empty());
        return;
    }
    let read=log[0];
    let input=read->Read_2->Some_0;
    let returned=log.len()>1 && log.last().key()==(at,Site::Return);
    let stage=if returned {Some(log.last())} else {None};
    let body=log.subrange(1,log.len() as int-(if returned {1int} else {0int}));
    let here=Occurrence{context:Context{at, source:Some(input.source), words:input.prepared},depth:(h.depth-1) as nat,..h};
    let suffix=order::optional_reply(stage);
    assert(log =~= seq![read]+body+suffix);
    assert(g.admits(read) && g.accepts(body));
    observed_single(read,g.editing);
    if returned {
        assert(g.admits(log.last()));
        observed_single(log.last(),g.editing);
    }
    observed_join(seq![read],body,g.editing);
    observed_join(seq![read]+body,suffix,g.editing);
    assert(reported(log,g.editing) =~= reported(body,g.editing));
    let words=input.prepared;
    let work=Work::Frame;
    // A failed stage can follow a completed child. A stop inside that
    // child instead leaves a prefix of its original expansion.
    let end=if returned && log.last() is Stage {End::At(words.len() as int,log.last()->Stage_0.image.words,false)}
        else if returned && log.last() is FailedStage {End::At(words.len() as int,log.last()->FailedStage_2,false)}
        else if g.editing {End::At(words.len() as int,words,false)}
        else if order::complete(body,here) {
            let revised=choose|v:Words| #[trigger] v.len()==words.len() && order::segment(body,here,work,End::At(words.len() as int,v,false));
            End::At(words.len() as int,revised,false)
        } else {End::Cut};
    frame(g,here,body,end,(d-1) as nat);
    let path=if g.editing {choice->Ok_0.unwrap_or(word.skip(1))} else {word.skip(1)};
    let bytes=if g.editing && log.last() is Stage && returned {
        let image=log.last()->Stage_0.image;
        lexer::encoded_tokens(image.bytes,image.words);
        image.bytes
    } else {
        assert(uses_original(g.all,at,g.editing));
        lexer::decoded_tokens(input.contents,words);
        input.contents
    };
    assert((g.files)(at,path)==Some(bytes));
    assert(words_after(words,end,g.editing) =~= lexer::tokens(bytes));
    assert((seq![b'@']+path).skip(1)=~=path && include_word(seq![b'@']+path));
    assert(choice is Ok ==> end is At);
}

proof fn interpret<S:Syntax>(root:Words,depth:nat,log:History,output:ReplayResult,files:Files,editing:bool,d:nat)
    requires replay::ordered::<S>(root,depth,log,output), built_in::<S>(),
        same_contents(log,files,editing),
        editing ==> (output matches Ok(ControlFlow::Continue(_))) && supplies(log,files) && d==depth,
    ensures agrees(vendor(files,Address::empty(),if editing {argv(root,output)} else {root},d,0),
        reported(log,editing),editing,output matches Ok(ControlFlow::Continue(_))),
{
    let orig=root;
    let h=Occurrence { context:Context{at:Address::empty(),source:None,words:root},depth,relative:false };
    let g=Grammar{all:log,editing,files};
    grammar(g,|w:Bytes| S::ordinary(w));
    if output matches Ok(ControlFlow::Continue(_)) {
        let words=argv(root,output);
        frame(g,h,log,End::At(orig.len() as int,words,false),d);
        assert(words.take(orig.len() as int) =~= words && orig.take(orig.len() as int) =~= orig);
    } else if order::segment(log,h,Work::Frame,End::Cut) {
        frame(g,h,log,End::Cut,d);
    } else {
        reveal(order::complete);
        let revised=choose|v:Words| #[trigger] v.len()==orig.len() && order::segment(log,h,Work::Frame,End::At(orig.len() as int,v,false));
        frame(g,h,log,End::At(orig.len() as int,revised,false),d);
        assert(orig.take(orig.len() as int) =~= orig);
    }
}

}
