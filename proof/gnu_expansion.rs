//! Compare native response visits with the pinned C-locale GNU expansion.

use super::{Address, Event, Image, Registration, Trace, Words, backs};
use crate::{
    chronology::{self as order, ArgEnd, ListEnd},
    exec_runtime::{install_effects, installed_descriptor},
    file_identity::FileIdentity,
    inheritance::{self, DescriptorTable},
    native_invocation::InstalledImage,
    observations::{self as obs, History, Reply, Site},
    quoting::{gnu_represents, tujob_gnu as lexer},
    read_budget::{self as read, FileEvent, RegularFiles},
    render,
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
spec fn vendor(files: Files, at: Address, argv: Words, depth: nat, i: int) -> Option<Words>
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

spec fn include_word(word:Bytes) -> bool { obs::gnu_include(word) }

spec fn admitted(log:History,argv:Words,files:Files) -> bool {
    &&& obs::keys(log).no_duplicates()
    &&& obs::gnu_profile(log,argv)
    &&& same_contents(log,files,false)
}

proof fn observed_reply(log:History,argv:Words,files:Files,reply:Reply)
    requires log.contains(reply), admitted(log,argv,files),
    ensures obs::gnu_reply(log,argv,reply),
        reply matches Reply::Read(at,path,Some(data)) ==> files(at,path)==Some(data.contents),
{
    let i=choose|i:int| 0<=i<log.len() && log[i]==reply;
    assert(obs::gnu_reply(log,argv,log[i]));
}

spec fn used(log:History) -> Words {
    log.filter(|e:Reply| e is Word).map_values(|e:Reply| e->Word_2.word[0])
}

proof fn joined(left:History,right:History)
    ensures used(left+right) == used(left)+used(right),
{
    History::filter_distributes_over_add(left,right,|e:Reply| e is Word);
    assert(used(left+right) =~= used(left)+used(right));
}

proof fn singleton(reply:Reply)
    ensures used(seq![reply]) == if reply is Word { seq![reply->Word_2.word[0]] } else { Seq::empty() },
{
    reveal_with_fuel(Seq::filter,2);
    assert(seq![reply].drop_last() =~= Seq::<Reply>::empty());
    assert(used(seq![reply]) =~= if reply is Word { seq![reply->Word_2.word[0]] } else { Seq::empty() });
}

spec fn inside(fragment:History,log:History) -> bool {
    forall|reply:Reply| #[trigger] fragment.contains(reply) ==> log.contains(reply)
}

proof fn slice_inside(fragment:History,log:History,start:int,end:int)
    requires inside(fragment,log), 0 <= start <= end <= fragment.len(),
    ensures inside(fragment.subrange(start,end),log),
{
    let slice = fragment.subrange(start,end);
    assert forall|reply:Reply| #[trigger] slice.contains(reply) implies log.contains(reply) by {
        let i = choose|i:int| 0 <= i < slice.len() && slice[i] == reply;
        assert(fragment[i+start] == reply);
        fragment.lemma_index_contains(i+start);
    }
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

spec fn vendor_group(files:Files,at:Address,word:Bytes,depth:nat,index:int) -> Option<Words>
    decreases depth, 1int,
{
    let child = at.push((index,0));
    match if include_word(word) { files(child,word.skip(1)) } else { None } {
        None => Some(seq![word]),
        Some(bytes) if depth > 0 => vendor(files,child,lexer::tokens(bytes),(depth-1) as nat,0),
        _ => None,
    }
}

proof fn split_inside(log:History,left:History,right:History)
    requires inside(left+right,log),
    ensures inside(left,log), inside(right,log),
{
    let part = left+right;
    assert(left =~= part.take(left.len() as int));
    assert(right =~= part.skip(left.len() as int));
    slice_inside(part,log,0,left.len() as int);
    slice_inside(part,log,left.len() as int,part.len() as int);
}

proof fn quiet(reply:Option<Reply>)
    requires reply matches Some(observed) ==> !(observed is Word),
    ensures used(order::optional_reply(reply)) == Words::empty(),
        edited_words(order::optional_reply(reply)) == Words::empty(),
{
    if let Some(observed) = reply { singleton(observed); edits_single(observed); }
    else { assert(used(History::empty()) =~= Words::empty()); }
    assert(edited_words(History::empty()) =~= Words::empty());
}

proof fn reply_profile(log:History,root:Words,reply:Reply)
    requires obs::gnu_profile(log,root), log.contains(reply),
    ensures obs::gnu_reply(log,root,reply),
{
    let i=choose|i:int| 0<=i<log.len() && log[i]==reply;
    assert(obs::gnu_reply(log,root,log[i]));
}

#[verifier::spinoff_prover]
#[verifier::rlimit(12)]
proof fn gnu_field(log:History,root:Words,fields:order::Fields,at:Address,argv:Words,
    depth:nat,replaying:bool,index:int,complete:bool) -> (field: Option<(order::Field,bool)>)
    requires obs::gnu_profile(log,root), inside(order::fields_trace(fields),log),
        obs::source(log,root,at) == Some(argv), 0 <= index < argv.len(), include_word(argv[index]),
        order::fields_valid(fields,at,depth,true,replaying,index,argv[index].skip(1),0,
            if complete { ListEnd::Done } else { ListEnd::Cut }),
    ensures
        field is None ==> !complete && used(order::fields_trace(fields)) == Words::empty(),
        field matches Some((field,ended)) ==> {
            &&& complete ==> ended && fields.items =~= seq![field]
            &&& complete ==> (fields.tail matches order::FieldTail::Scan(Reply::Field(address,i,cursor,Ok(None)))
                && address==at && i==index && cursor==argv[index].len()-1)
            &&& inside(order::field_trace(field),log)
            &&& order::field_valid(field,at,depth,true,replaying,index,argv[index].skip(1),0,ended)
            &&& field.scan matches Reply::Field(address,i,cursor,Ok(Some(span))) && address==at && i==index && cursor==0
                && span.span.start==0 && span.span.end==argv[index].len()-1 && span.decoded is None
            &&& used(order::fields_trace(fields)) == used(order::child_trace(field.child))
            &&& edited_words(order::fields_trace(fields)) == edited_words(order::child_trace(field.child))
        },
{
    reveal(order::fields_valid);
    let operand = argv[index].skip(1);
    let part = order::fields_trace(fields);
    let (item, ended) = if fields.items.len()>0 {
        order::field_items_trace_first(fields.items);
        (Some(fields.items[0]), true)
    } else if let order::FieldTail::Cut(item) = fields.tail {
        (Some(item), false)
    } else { (None, false) };
    match item {
        None => {
            assert(order::field_items_trace(fields.items) =~= History::empty());
            if let order::FieldTail::Scan(scan) = fields.tail {
                assert(part =~= seq![scan]);
                part.lemma_index_contains(0);
                reply_profile(log,root,scan);
                singleton(scan);
            } else { assert(part =~= History::empty()); }
            None
        }
        Some(item) => {
            let one = order::field_trace(item);
            let rest = part.skip(one.len() as int);
            assert(part =~= one+rest);
            split_inside(log,one,rest);
            let scan = item.scan;
            one.lemma_index_contains(0);
            reply_profile(log,root,scan);
            let span = scan->Field_3->Ok_0->Some_0;
            assert(span.next==operand.len());
            if fields.items.len()>1 {
                let next = fields.items[1];
                assert(order::field_valid(next,at,depth,true,replaying,index,operand,span.next as int,true));
            }
            if ended {
                assert(fields.items.skip(1) =~= Seq::<order::Field>::empty());
                match fields.tail {
                    order::FieldTail::Scan(stop) => {
                        assert(rest =~= seq![stop]);
                        singleton(stop);
                        edits_single(stop);
                    }
                    order::FieldTail::Cut(other) => {
                        assert(order::field_valid(other,at,depth,true,replaying,index,operand,span.next as int,false));
                    }
                    order::FieldTail::Pending => {},
                }
            }
            if rest.len()==0 { assert(used(rest) =~= Words::empty()); assert(edited_words(rest) =~= Words::empty()); }
            let interval = order::child_trace(item.child);
            let encoded = order::optional_reply(item.encoded);
            assert(one =~= seq![scan]+(interval+encoded));
            singleton(scan);
            quiet(item.encoded);
            joined(interval,encoded);
            joined(seq![scan],interval+encoded);
            joined(one,rest);
            edits_single(scan);
            edits_join(interval,encoded);
            edits_join(seq![scan],interval+encoded);
            edits_join(one,rest);
            Some((item,ended))
        },
    }
}

#[verifier::spinoff_prover]
proof fn compare_frame(log:History,tree:order::Frame,root:Words,files:Files,at:Address,argv:Words,
    depth:nat,vendor_depth:nat,replaying:bool,index:int,complete:bool)
    requires admitted(log,root,files), inside(order::frame_trace(tree),log), obs::source(log,root,at)==Some(argv),
        order::frame_valid(tree,at,argv.len(),depth,true,replaying,index,
            if complete { ArgEnd::At(argv.len() as int) } else { ArgEnd::Cut }),
        vendor(files,at,argv,vendor_depth,index) is Some,
    ensures {
        let expected=vendor(files,at,argv,vendor_depth,index)->Some_0;
        prefix(used(order::frame_trace(tree)),expected) && (complete ==> used(order::frame_trace(tree))==expected)
    },
    decreases depth,1int,tree.groups.len(),
{
    let part=order::frame_trace(tree);
    let end=if complete { ArgEnd::At(argv.len() as int) } else { ArgEnd::Cut };
    let head=vendor_group(files,at,argv[index],vendor_depth,index);
    let tail=vendor(files,at,argv,vendor_depth,index+1);
    let expected=vendor(files,at,argv,vendor_depth,index);
    reveal(vendor);
    if tree.groups.len()>0 {
        let group=tree.groups[0];
        let remainder=order::Frame { groups:tree.groups.skip(1),cut:tree.cut };
        let left=order::group_trace(group);
        let right=order::frame_trace(remainder);
        order::frame_tail(tree,at,argv.len(),depth,true,replaying,index,end);
        assert(part =~= left+right) by {
            reveal(order::frame_trace);
            order::groups_trace_first(tree.groups);
        }
        split_inside(log,left,right);
        compare_group(log,group,root,files,at,argv,depth,vendor_depth,replaying,index,true);
        compare_frame(log,remainder,root,files,at,argv,depth,vendor_depth,replaying,index+1,complete);
        joined(left,right);
        combined(used(left),head->Some_0,used(right),tail->Some_0);
    } else if let Some(group)=tree.cut {
        reveal(order::frame_valid);
        assert(part =~= order::group_trace(group)) by { reveal(order::frame_trace); }
        compare_group(log,group,root,files,at,argv,depth,vendor_depth,replaying,index,false);
        combined(used(part),head->Some_0,Words::empty(),tail->Some_0);
    } else {
        reveal(order::frame_valid);
        assert(part =~= History::empty()) by { reveal(order::frame_trace); }
        assert(used(part) =~= Words::empty());
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(15)]
proof fn compare_group(log:History,group:order::Group,root:Words,files:Files,at:Address,argv:Words,
    depth:nat,vendor_depth:nat,replaying:bool,index:int,complete:bool)
    requires admitted(log,root,files), inside(order::group_trace(group),log), obs::source(log,root,at)==Some(argv),
        order::group_valid(group,at,argv.len(),depth,true,replaying,index,complete),
        vendor_group(files,at,argv[index],vendor_depth,index) is Some,
    ensures {
        &&& !(group is Rejected) ==> order::group_next(group)==index+1
        &&& {
            let expected=vendor_group(files,at,argv[index],vendor_depth,index)->Some_0;
            prefix(used(order::group_trace(group)),expected) && (complete ==> used(order::group_trace(group))==expected)
        }
    },
    decreases depth,0int,0int,
{
    reveal(order::child_valid);
    let part=order::group_trace(group);
    let entry=order::group_entry(group);
    let word=argv[index];
    part.lemma_index_contains(0);
    observed_reply(log,root,files,entry);
    singleton(entry);
    match group {
        order::Group::Rejected(_) => {},
        order::Group::Word(_,value) => {
            let rest=order::optional_reply(value);
            joined(seq![entry],rest);
            split_inside(log,seq![entry],rest);
            if let Some(reply)=value {
                rest.lemma_index_contains(0);
                observed_reply(log,root,files,reply);
                singleton(reply);
            } else { quiet(value); }
        },
        order::Group::Paths(_,fields) => {
            let rest=order::fields_trace(fields);
            joined(seq![entry],rest);
            split_inside(log,seq![entry],rest);
            if let Some((field,ended))=gnu_field(log,root,fields,at,argv,depth,replaying,index,complete) {
                let operand=word.skip(1);
                let span=field.scan->Field_3->Ok_0->Some_0;
                assert(span.filename(operand) =~= operand);
                let child=at.push((index,0));
                let interval=order::child_trace(field.child);
                let one=order::field_trace(field);
                let suffix=interval+order::optional_reply(field.encoded);
                assert(one =~= seq![field.scan]+suffix);
                split_inside(log,seq![field.scan],suffix);
                split_inside(log,interval,order::optional_reply(field.encoded));
                match field.child {
                    order::Child::Unentered => { assert(used(interval) =~= Words::empty()); },
                    order::Child::Refused(read) => { singleton(read); },
                    order::Child::Loaded(read,subtree,stage) => {
                        let read_pos=at.push((index,0));
                        let input=read->Read_2->Some_0;
                        let walk=order::frame_trace(*subtree);
                        let finish=ended || field.encoded is Some || stage is Some;
                        let ending=order::optional_reply(stage);
                        assert(interval =~= seq![read]+(walk+ending));
                        split_inside(log,seq![read],walk+ending);
                        split_inside(log,walk,ending);
                        interval.lemma_index_contains(0);
                        observed_reply(log,root,files,read);
                        assert(read_pos.drop_last() =~= at);
                        obs::lookup_observed(log,choose|i:int| 0<=i<log.len() && log[i]==read);
                        assert(obs::source(log,root,read_pos)==Some(input.prepared));
                        lexer::decoded_tokens(input.contents,input.decoded);
                        assert(input.prepared==lexer::tokens(input.contents));
                        assert(vendor_depth>0);
                        compare_frame(log,*subtree,root,files,child,input.prepared,(depth-1) as nat,
                            (vendor_depth-1) as nat,replaying,0,finish);
                        singleton(read);
                        quiet(stage);
                        joined(walk,ending);
                        joined(seq![read],walk+ending);
                    },
                }
            }
        },
    }
}

spec fn visitor_words(trace:Trace) -> Words {
    trace.filter(|e:Event| e is Word).map_values(|e:Event| e->Word_0.word[0])
}

proof fn same_visits(log:History)
    ensures used(log) == visitor_words(obs::effects(log)),
    decreases log.len(),
{
    if log.len() == 0 {
        reveal_with_fuel(Seq::filter,2);
        assert(used(log) =~= Words::empty());
        assert(obs::effects(log) =~= Trace::empty());
        assert(visitor_words(obs::effects(log)) =~= Words::empty());
    } else {
        let before = log.drop_last();
        let last = log.last();
        assert(before.push(last) =~= log);
        same_visits(before);
        obs::append(before,last);
        joined(before,seq![last]);
        singleton(last);
        assert(before+seq![last] =~= log);
        if let Some(event) = last.effect() {
            let trace = obs::effects(before);
            trace.lemma_filter_push(event,|e:Event| e is Word);
            assert(visitor_words(trace.push(event)) =~= if event is Word {
                visitor_words(trace).push(event->Word_0.word[0])
            } else { visitor_words(trace) });
        }
    }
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
        let callbacks=visitor_words(obs::effects(log));
        prefix(callbacks,expected) && (complete ==> callbacks==expected)
    }
}

pub(crate) proof fn native_visits<I:replay::Session<F,E>,F,E>(
    frame:&F,depth:nat,initial:I,observed:I,tree:order::Frame,output:replay::ReplayResult<I::File,E>,files:Files)
    requires replay::returned(frame,depth,initial,observed,tree,output),
        I::address(frame)==Address::empty(), !I::file_relative(), initial.progress().history.len()==0,
        obs::gnu_profile(observed.progress().history,I::argv(frame)),
        same_contents(observed.progress().history,files,false),
    ensures visited(observed.progress().history,I::argv(frame),
        output matches Ok(core::ops::ControlFlow::Continue(_)),files),
{
    let log=observed.progress().history;
    let argv=I::argv(frame);
    let root=Address::empty();
    assert(log.skip(0) =~= log);
    assert(order::frame_trace(tree) =~= log);
    same_visits(log);
    assert forall|d:nat| #[trigger] vendor(files,root,argv,d,0) is Some implies {
        let expected=vendor(files,root,argv,d,0)->Some_0;
        let callbacks=visitor_words(obs::effects(log));
        prefix(callbacks,expected) && (observed.progress().fault is None ==> callbacks==expected)
    } by {
        compare_frame(log,tree,argv,files,root,argv,depth,d,I::replay_mode(frame),0,observed.progress().fault is None);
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

proof fn same_expansion(left:Files,right:Files,at:Address,argv:Words,depth:nat,i:int)
    requires forall|at:Address,path:Bytes| #[trigger] left(at,path) == right(at,path),
    ensures vendor(left,at,argv,depth,i) == vendor(right,at,argv,depth,i),
    decreases depth, argv.len() - i,
{
    reveal_with_fuel(vendor,2);
    reveal_with_fuel(vendor_group,2);
    if 0 <= i < argv.len() {
        let word = argv[i];
        let child = at.push((i,0));
        if include_word(word) {
            let path = word.skip(1);
            assert(left(child,path) == right(child,path));
            if depth > 0 {
                if let Some(bytes) = left(child,path) {
                    same_expansion(left,right,child,lexer::tokens(bytes),(depth-1) as nat,0);
                }
            }
        }
        assert(vendor_group(left,at,word,depth,i) == vendor_group(right,at,word,depth,i));
        same_expansion(left,right,at,argv,depth,i+1);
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
        == Some(edited_words(log))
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
pub(crate) proof fn installed_rewrite<I:replay::Session<F,E>,F,E>(
    frame:&F,depth:nat,initial:I,observed:I,tree:order::Frame,output:replay::ReplayResult<I::File,E>,
    args:Vec<Vec<u8>>,owners:crate::staged::Owners<Arc<I::File>>,
    ready:DescriptorTable,installed:InstalledImage,
    reads:ChildReads,object:spec_fn(int)->FileIdentity,contents:spec_fn(FileIdentity)->Bytes,
)
    requires
        replay::returned(frame,depth,initial,observed,tree,output),
        obs::encoded_stages(observed.progress().history,I::encoding()),
        output == Ok(core::ops::ControlFlow::Continue(Some((args,owners)))),
        initial.progress().history.len() == 0,
        rewritten_agrees(observed.progress().history,depth,
            crate::quoting::word_bytes(args@),child_bytes(reads)),
        installed.1.len() > 0 &&
            crate::quoting::word_bytes(installed.1.skip(1)) == crate::quoting::word_bytes(args@),
        forall|j:int| 0 <= j < owners.0@.len() ==> inheritance::marked(#[trigger] owners.0@[j],ready,false),
        install_effects(installed,(ready,installed.4),installed.5),
        staged_reopens(observed.progress().history,installed,reads,object,contents),
    ensures child_expands(observed.progress().history,installed,depth,reads),
{
    let log = observed.progress().history;
    let actual = child_bytes(reads);
    let borrowed = replay_files(log,actual);
    assert forall|at:Address,path:Bytes| #[trigger] borrowed(at,path) == actual(at,path) by {
        if let Some(Reply::Stage(reg)) = obs::lookup(log,(at,Site::Stage)) {
            if reg.image.path == path {
                let i = obs::keys(log).index_of_first((at,Site::Stage))->Some_0;
                obs::keys(log).index_of_first_ensures((at,Site::Stage));
                assert(log[i] == Reply::Stage(reg) && log[i].key() == (at,Site::Stage));
                let staged = |r:Reply| r is Stage;
                log.lemma_filter_contains(staged,i);
                let stages = log.filter(staged);
                let j = choose|j:int| 0 <= j < stages.len() && stages[j] == Reply::Stage(reg);
                let registrations = stages.map_values(|r:Reply| r->Stage_0);
                registrations.lemma_index_contains(j);
                assert(obs::registrations(log).contains(reg));
                let k = backing_index(owners.0@,reg.image);
                let owner = owners.0@[k];
                installed_stage(reg.image,owner,ready,installed);
                assert(actual(at,path) == Some(reg.image.bytes));
            }
        }
    }
    same_expansion(borrowed,actual,Address::empty(),crate::quoting::word_bytes(args@),depth,0);
}

spec fn edited_reply(log:History,argv:Words,other:Files,reply:Reply) -> bool {
    &&& obs::gnu_reply(log,argv,reply)
    &&& match reply {
        Reply::Word(_,_,word) => word.replacement matches Some(bytes) ==> !include_word(bytes) && !bytes.contains(0),
        Reply::Read(at,path,Some(data)) => obs::lookup(log,(at,Site::Stage)) is None ==> other(at,path)==Some(data.contents),
        _ => true,
    }
}

spec fn edited_profile(log:History,argv:Words,other:Files) -> bool {
    &&& obs::keys(log).no_duplicates()
    &&& obs::gnu_profile(log,argv)
    &&& obs::encoded_stages(log,|argv:Words,bytes:Bytes| gnu_represents(bytes,argv))
    &&& forall|reply:Reply| #[trigger] log.contains(reply) ==> edited_reply(log,argv,other,reply)
}

spec fn edited_words(log:History) -> Words {
    log.filter(|e:Reply| e is Word)
        .map_values(|e:Reply| e->Word_2.replacement.unwrap_or(e->Word_2.word[0]))
}

proof fn edits_join(left:History,right:History)
    ensures edited_words(left+right) == edited_words(left)+edited_words(right),
{
    History::filter_distributes_over_add(left,right,|e:Reply| e is Word);
    assert(edited_words(left+right) =~= edited_words(left)+edited_words(right));
}

proof fn edits_single(reply:Reply)
    ensures edited_words(seq![reply]) == if reply is Word { seq![reply->Word_2.replacement.unwrap_or(reply->Word_2.word[0])] } else { Words::empty() },
{
    reveal_with_fuel(Seq::filter,2);
    assert(seq![reply].drop_last() =~= History::empty());
    assert(edited_words(seq![reply]) =~= if reply is Word { seq![reply->Word_2.replacement.unwrap_or(reply->Word_2.word[0])] } else { Words::empty() });
}

spec fn isolated(log:History,part:History,scope:obs::Region) -> bool {
    forall|reply:Reply| #[trigger] log.contains(reply) && scope(reply.key()) ==> part.contains(reply)
}

proof fn isolated_groups(log:History,item:order::Group,tail:order::Frame,at:Address,width:nat,depth:nat,index:int)
    requires
        order::group_valid(item,at,width,depth,true,true,index,true),
        order::frame_valid(tail,at,width,depth,true,true,index+1,ArgEnd::At(width as int)),
        tail.cut is None,
        isolated(log,order::group_trace(item)+order::groups_trace(tail.groups),obs::group_suffix(at,index)),
    ensures isolated(log,order::group_trace(item),order::only_group(at,index)),
        isolated(log,order::groups_trace(tail.groups),obs::group_suffix(at,index+1)),
{
    reveal(order::frame_trace);
    let left=order::group_trace(item);
    let right=order::groups_trace(tail.groups);
    assert(order::frame_trace(tail) =~= right);
    let remainder_scope=obs::group_suffix(at,index+1);
    let head_scope=order::only_group(at,index);
    assert forall|r:Reply| #[trigger] log.contains(r) && remainder_scope(r.key()) implies right.contains(r) by {
        assert((left+right).contains(r));
        if left.contains(r) { order::group_reply(item,at,width,depth,true,true,index,true,r); }
    }
    assert forall|r:Reply| #[trigger] log.contains(r) && head_scope(r.key()) implies left.contains(r) by {
        assert((left+right).contains(r));
        if right.contains(r) {
            order::frame_reply(tail,at,width,depth,true,true,index+1,ArgEnd::At(width as int),r);
        }
    }
    assert(isolated(log,right,remainder_scope));
    assert(isolated(log,left,head_scope));
}

spec fn projected(tree:order::Frame,original:Words,actual:Words) -> bool {
    &&& actual.len()==original.len()
    &&& forall|i:int| 0 <= i < tree.groups.len() ==> {
        let group=render::group(#[trigger] tree.groups[i]);
        let end=group.end-1;
        actual[end]==group.replacement.unwrap_or(original[end])
    }
}

proof fn projected_frame(tree:order::Frame,at:Address,depth:nat,argv:Words)
    requires render::frame(tree,argv).lawful, render::frame(tree,argv).next==argv.len(),
        order::frame_valid(tree,at,argv.len(),depth,true,true,0,ArgEnd::At(argv.len() as int)),
    ensures projected(tree,argv,render::frame(tree,argv).words),
{
    reveal(order::frame_valid);
    render::frame_tail(tree,argv,argv.len() as int);
    assert forall|i:int| 0 <= i < tree.groups.len() implies {
        let group=render::group(#[trigger] tree.groups[i]);
        let end=group.end-1;
        render::frame(tree,argv).words[end]==group.replacement.unwrap_or(argv[end])
    } by {
        assert(order::group_valid(tree.groups[i],at,argv.len(),depth,true,true,
            order::group_index(tree.groups,0,i),true));
        render::selected_frame_word(tree,argv,i);
    }
}

proof fn projected_tail(tree:order::Frame,tail:order::Frame,argv:Words,actual:Words)
    requires projected(tree,argv,actual), tree.groups.len()>0, tail.groups==tree.groups.skip(1),
    ensures projected(tail,argv,actual),
{
    assert forall|i:int| 0 <= i < tail.groups.len() implies {
        let group=render::group(#[trigger] tail.groups[i]);
        let end=group.end-1;
        actual[end]==group.replacement.unwrap_or(argv[end])
    } by { assert(tail.groups[i]==tree.groups[i+1]); }
}

proof fn completed_empty(tree:order::Frame,at:Address,width:nat,depth:nat,index:int)
    requires tree.groups.len()==0, tree.cut is None,
        order::frame_valid(tree,at,width,depth,true,true,index,ArgEnd::At(width as int)),
    ensures index==width, edited_words(order::groups_trace(tree.groups))==Words::empty(),
{
    reveal(order::frame_valid);
    assert(order::groups_trace(tree.groups) =~= History::empty());
    assert(edited_words(History::empty()) =~= Words::empty());
}

proof fn gnu_next(log:History,item:order::Group,root:Words,files:Files,at:Address,argv:Words,depth:nat,index:int)
    requires edited_profile(log,root,files), obs::source(log,root,at)==Some(argv),
        order::group_valid(item,at,argv.len(),depth,true,true,index,true),
        inside(order::group_trace(item),log),
    ensures 0 <= index < argv.len(), order::group_next(item)==index+1, render::group(item).end==index+1,
{
    let left=order::group_trace(item);
    left.lemma_index_contains(0);
    assert(edited_reply(log,root,files,order::group_entry(item)));
}

#[verifier::spinoff_prover]
#[verifier::rlimit(55)]
proof fn edited_frame(
    log:History,tree:order::Frame,root:Words,files:Files,at:Address,argv:Words,
    depth:nat,index:int,actual:Words,rendered:bool,
)
    requires
        edited_profile(log,root,files), obs::source(log,root,at)==Some(argv),
        0 <= index <= argv.len(), tree.cut is None,
        order::frame_valid(tree,
            at,argv.len(),depth,true,true,index,ArgEnd::At(argv.len() as int)),
        inside(order::groups_trace(tree.groups),log),
        isolated(log,order::groups_trace(tree.groups),obs::group_suffix(at,index)),
        if rendered { projected(tree,argv,actual) }
        else { actual==argv && !obs::edited(order::groups_trace(tree.groups)) },
    ensures vendor(replay_files(log,files),at,actual,depth,index)
        == Some(edited_words(order::groups_trace(tree.groups))),
    decreases depth,tree.groups.len(),1int,
{
    hide(order::group_valid);
    hide(order::groups_trace);
    hide(order::group_trace);
    hide(edited_profile);
    hide(render::group);
    let part=order::groups_trace(tree.groups);
    reveal(vendor);
    if tree.groups.len()==0 {
        completed_empty(tree,at,argv.len(),depth,index);
    } else {
        let item=tree.groups[0];
        let left=order::group_trace(item);
        let tail=order::Frame { groups:tree.groups.skip(1),cut:None };
        let right=order::groups_trace(tail.groups);
        order::frame_tail(tree,at,argv.len(),depth,true,true,index,ArgEnd::At(argv.len() as int));
        order::groups_trace_first(tree.groups);
        assert(part =~= left+right);
        split_inside(log,left,right);
        gnu_next(log,item,root,files,at,argv,depth,index);
        assert(order::frame_valid(tail,at,argv.len(),depth,true,true,index+1,ArgEnd::At(argv.len() as int)));
        isolated_groups(log,item,tail,at,argv.len(),depth,index);
        if !rendered { obs::edited_join(left,right); }
        if rendered { projected_tail(tree,tail,argv,actual); }
        edited_frame(log,tail,root,files,at,argv,depth,index+1,actual,rendered);
        if rendered {
            assert(render::group(item).end==index+1);
            assert(actual[index]==render::group(item).replacement.unwrap_or(argv[index]));
        }
        edited_group(log,item,root,files,at,argv,depth,index,actual[index],rendered);
        edits_join(left,right);
        let head=vendor_group(replay_files(log,files),at,actual[index],depth,index);
        let next=vendor(replay_files(log,files),at,actual,depth,index+1);
        assert(head==Some(edited_words(left)) && next==Some(edited_words(right)));
        assert(vendor(replay_files(log,files),at,actual,depth,index)==Some(edited_words(left)+edited_words(right)));
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn edited_group(
    log:History,item:order::Group,root:Words,files:Files,at:Address,argv:Words,depth:nat,index:int,actual:Bytes,rendered:bool,
)
    requires
        edited_profile(log,root,files), obs::source(log,root,at)==Some(argv),
        order::group_valid(item,at,argv.len(),depth,true,true,index,true),
        inside(order::group_trace(item),log),
        isolated(log,order::group_trace(item),order::only_group(at,index)),
        if rendered { actual==render::group(item).replacement.unwrap_or(argv[index]) }
        else { actual==argv[index] && !obs::edited(order::group_trace(item)) },
    ensures vendor_group(replay_files(log,files),at,actual,depth,index)==Some(edited_words(order::group_trace(item))),
    decreases depth,0int,0int,
{
    reveal(order::child_valid);
    reveal(order::frame_valid);
    reveal(order::frame_trace);
    let header=order::group_entry(item);
    let part=order::group_trace(item);
    part.lemma_index_contains(0);
    assert(edited_reply(log,root,files,header));
    edits_single(header);
    match item {
        order::Group::Word(_,Some(word)) => {
            part.lemma_index_contains(1);
            assert(edited_reply(log,root,files,word));
            edits_single(word);
            edits_join(seq![header],seq![word]);
            if !rendered { assert(!obs::replacement(word)); }
            assert(actual==word->Word_2.replacement.unwrap_or(argv[index]));
        },
        order::Group::Paths(_,fields) => {
            let fields_part=order::fields_trace(fields);
            split_inside(log,seq![header],fields_part);
            edits_join(seq![header],fields_part);
            let selected=gnu_field(log,root,fields,at,argv,depth,true,index,true);
            let (field,_)=selected->Some_0;
            let operand=argv[index].skip(1);
            let bounds=field.scan->Field_3->Ok_0->Some_0;
            assert(bounds.filename(operand) =~= operand);
            let child=at.push((index,0));
            let interval=order::child_trace(field.child);
            assert(order::child_valid(field.child,child,depth,true,true,operand,true));
            let (read,subtree,stage)=match field.child {
                order::Child::Loaded(read,subtree,stage) => (read,subtree,stage),
                _ => { assert(false); arbitrary() },
            };
            assert(read matches Reply::Read(address,path,Some(_)) && address==child && path==operand);
            let data=read->Read_2->Some_0;
            let nested=order::frame_trace(*subtree);
            let suffix=order::optional_reply(stage);
            let ending=order::optional_reply(field.encoded)+seq![fields.tail->Scan_0];
            assert(field.child==order::Child::Loaded(read,subtree,stage));
            assert(interval == seq![read]+nested+suffix);
            assert(interval =~= seq![read]+(nested+suffix));
            assert(order::frame_valid(*subtree,child,data.prepared.len(),(depth-1) as nat,true,true,0,
                ArgEnd::At(data.prepared.len() as int)));
            assert(order::field_items_trace(fields.items) == order::field_trace(field)) by {
                let empty = Seq::<order::Field>::empty();
                order::field_items_trace_push(empty,field);
                assert(order::field_items_trace(empty) =~= History::empty());
                assert(empty.push(field) =~= fields.items);
            }
            assert(fields_part =~= seq![field.scan]+(interval+ending));
            part.lemma_index_contains(2);
            assert(part[2]==read);
            assert(part.contains(read));
            assert(edited_reply(log,root,files,read));
            assert(child.drop_last() =~= at);
            obs::lookup_observed(log,choose|i:int| 0<=i<log.len() && log[i]==read);
            assert(obs::source(log,root,child)==Some(data.prepared));
            split_inside(log,seq![field.scan],interval+ending);
            split_inside(log,interval,ending);
            split_inside(log,seq![read],nested+suffix);
            split_inside(log,nested,suffix);
            let region=obs::group_suffix(child,0);
            assert forall|r:Reply| #[trigger] log.contains(r) && region(r.key()) implies nested.contains(r) by {
                assert((order::only_group(at,index))(r.key()));
                assert(part.contains(r));
            }
            render::append_field(order::empty_fields(),operand,field);
            assert(render::file_edits(fields,operand)==render::FieldEdits::initial().apply(operand,field)) by {
                reveal(render::file_edits);
            }
            let path=if let Some(Reply::Stage(reg))=stage { reg.image.path } else { operand };
            obs::edited_join(seq![read],nested+suffix);
            obs::edited_join(nested,suffix);
            let captured=if let Some(Reply::Stage(reg))=stage {
                let reply=Reply::Stage(reg);
                part.lemma_index_contains(3+nested.len() as int);
                assert(part[3+nested.len() as int]==reply);
                assert(part.contains(reply));
                if !rendered {
                    obs::edited_join(interval,ending);
                    obs::edited_join(seq![field.scan],interval+ending);
                    obs::edited_join(seq![header],fields_part);
                    assert(!obs::edited(nested));
                }
                let i=choose|i:int| 0<=i<log.len() && log[i]==reply;
                obs::lookup_observed(log,i);
                assert(obs::edited(nested));
                assert(obs::edited(interval));
                assert(field.encoded is Some);
                part.lemma_index_contains(4+nested.len() as int);
                assert(part[4+nested.len() as int]==field.encoded->Some_0);
                assert(edited_reply(log,root,files,field.encoded->Some_0));
                assert(operand.take(0) =~= Bytes::empty());
                assert(operand.skip(operand.len() as int) =~= Bytes::empty());
                reveal(crate::byte_edits::splice);
                assert(actual =~= seq![b'@']+path);
                assert(reg.image.path.len()>0);
                lexer::encoded_tokens(reg.image.bytes,reg.image.words);
                reveal(replay::changed_child);
                assert(reg.image.words==render::frame(*subtree,data.prepared).words);
                render::frame_tail(*subtree,data.prepared,data.prepared.len() as int);
                reg.image.bytes
            } else {
                assert forall|r:Reply| #[trigger] log.contains(r) implies r.key()!=(child,Site::Stage) by {
                    if r.key()==(child,Site::Stage) {
                        assert((order::only_group(at,index))(r.key()));
                        assert(part.contains(r));
                        assert(nested.contains(r));
                        order::frame_reply(*subtree,child,data.prepared.len(),(depth-1) as nat,true,true,0,
                            ArgEnd::At(data.prepared.len() as int),r);
                    }
                }
                obs::keys(log).index_of_first_ensures((child,Site::Stage));
                if let Some(i)=obs::keys(log).index_of_first((child,Site::Stage)) { log.lemma_index_contains(i); }
                assert(obs::lookup(log,(child,Site::Stage)) is None);
                lexer::decoded_tokens(data.contents,data.decoded);
                assert(actual =~= seq![b'@']+path);
                data.contents
            };
            assert(path.len()>0 && include_word(actual) && actual.skip(1) =~= path);
            assert(replay_files(log,files)(child,path)==Some(captured));
            assert(subtree.cut is None);
            assert(subtree.groups.skip(0) =~= subtree.groups);
            assert(order::groups_trace(subtree.groups) =~= nested);
            assert(order::groups_trace(subtree.groups.skip(0)) =~= nested);
            let args=if stage is Some {
                projected_frame(*subtree,child,(depth-1) as nat,data.prepared);
                render::frame(*subtree,data.prepared).words
            } else { data.prepared };
            edited_frame(log,*subtree,root,files,child,data.prepared,(depth-1) as nat,0,args,stage is Some);
            quiet(stage);
            edits_single(read);
            edits_join(nested,suffix);
            edits_join(seq![read],nested+suffix);
            assert(vendor_group(replay_files(log,files),at,actual,depth,index)==
                vendor(replay_files(log,files),child,lexer::tokens(captured),(depth-1) as nat,0));
        },
        _ => {},
    }
}

proof fn compare_rewritten<I:replay::Session<F,E>,F,E>(
    frame:&F,depth:nat,initial:I,observed:I,tree:order::Frame,output:replay::ReplayResult<I::File,E>,files:Files,
)
    requires replay::returned(frame,depth,initial,observed,tree,output), I::address(frame).len()==0,
        output matches Ok(core::ops::ControlFlow::Continue(_)), !I::file_relative(), I::replay_mode(frame),
        initial.progress().history.len()==0, edited_profile(observed.progress().history,I::argv(frame),files),
    ensures {
        let log=observed.progress().history;
        let actual=match output {
            Ok(core::ops::ControlFlow::Continue(Some((args,_)))) => crate::quoting::word_bytes(args@),
            _ => I::argv(frame),
        };
        vendor(replay_files(log,files),I::address(frame),actual,depth,0)==Some(edited_words(log))
    },
{
    reveal(order::frame_valid);
    reveal(order::frame_trace);
    let log=observed.progress().history;
    let argv=I::argv(frame);
    let root=I::address(frame);
    let rendered=output matches Ok(core::ops::ControlFlow::Continue(Some(_)));
    assert(log.skip(0) =~= log);
    assert(tree.cut is None);
    assert(tree.groups.skip(0) =~= tree.groups);
    assert(order::groups_trace(tree.groups) =~= log);
    assert(order::groups_trace(tree.groups.skip(0)) =~= log);
    let actual=if rendered {
        projected_frame(tree,root,depth,argv);
        render::frame(tree,argv).words
    } else { argv };
    edited_frame(log,tree,argv,files,root,argv,depth,0,actual,rendered);
}

pub(crate) closed spec fn rewritten_agrees(log:History,depth:nat,actual:Words,files:Files) -> bool {
    vendor(replay_files(log,files),Seq::empty(),actual,depth,0) == Some(edited_words(log))
}

pub(crate) proof fn native_rewrite<I:replay::Session<F,E>,F,E>(frame:&F,depth:nat,initial:I,observed:I,
    tree:order::Frame,output:replay::ReplayResult<I::File,E>,files:Files)
    requires
        replay::returned(frame,depth,initial,observed,tree,output),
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
    let log = observed.progress().history;
    let original = I::argv(frame);
    assert forall|reply:Reply| #[trigger] log.contains(reply) implies edited_reply(log,original,files,reply) by {
        let i = choose|i:int| 0 <= i < log.len() && log[i] == reply;
        assert(obs::gnu_reply(log,original,reply));
        if let Reply::Word(_,_,word)=reply {
            if let Some(value)=word.replacement {
                assert(obs::admitted_word(log,i,|word:Bytes| I::ordinary(word)));
                assert(obs::gnu_reply(log,original,log[i-1]));
                assert(log[i-1]->Group_2->Some_0.1 + value =~= value);
                assert(!value.contains(0) && I::ordinary(value));
            }
        }
    }
    assert(I::address(frame) =~= Address::empty());
    compare_rewritten(frame,depth,initial,observed,tree,output,files);
}

}
