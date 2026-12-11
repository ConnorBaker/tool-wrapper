//! Compare native response visits with the pinned C-locale GNU expansion.

use super::{Address, Event, Image, Registration, Trace, Words, backs};
use crate::{
    bounds::IncludeField,
    chronology::{self as order, ArgEnd, ListEnd},
    exec_runtime::{install_effects, installed_descriptor},
    file_identity::{FileIdentity, Version},
    inheritance::{self, DescriptorTable},
    native_invocation::InstalledImage,
    observations::{self as obs, History, Reply, Shape, Site},
    quoting::{gnu_represents, tujob_gnu as lexer},
    read_budget::{self as read, FileEvent, ReadState, RegularFiles},
    render,
    replay::{self, prefix},
    response_input::response_open::{self, Namespace, Os, RegularInput},
    staged::OpenFile,
};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

type Bytes = Seq<u8>;
type Files = spec_fn(Address, Bytes) -> Option<Bytes>;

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

spec fn source(log:History,root:Address,argv:Words,at:Address) -> Option<Words> {
    if at == root { Some(argv) }
    else { match obs::child_input(log,at) { Some(input) => Some(input.prepared), None => None } }
}

spec fn spelling(log:History,root:Address,argv:Words,at:Address,index:int) -> Option<Bytes> {
    match source(log,root,argv,at) {
        Some(args) if 0 <= index < args.len() => Some(args[index]),
        _ => None,
    }
}

// Only replies that actually occurred are constrained. In particular a future
// include has no native contents to compare, and a failed open may be literal.
spec fn matches_reply(log:History,root:Address,argv:Words,files:Files,reply:Reply) -> bool {
    match reply {
        Reply::Group(at,i,Some((next,_,shape))) => {
            spelling(log,root,argv,at,i) matches Some(word) && next == i+1
                && if include_word(word) { shape == Shape::Fields(word.skip(1),None) } else { shape is Word }
        },
        Reply::Word(at,i,word) => spelling(log,root,argv,at,i) matches Some(raw) && !include_word(raw) && word.word == seq![raw],
        Reply::Field(at,i,cursor,Ok(reply)) => spelling(log,root,argv,at,i) matches Some(raw) && include_word(raw) && {
            let len = raw.len()-1;
            match reply {
                Some(field) => 0 <= cursor < len && field.span.start == cursor && field.span.end == len
                    && field.next == len && field.decoded is None,
                None => cursor == len,
            }
        },
        Reply::Read(at,path,Some(data)) => files(at,path) == Some(data.contents)
            && lexer::decoded(data.contents,data.decoded) && data.decoded == data.prepared,
        _ => true,
    }
}

spec fn matching(log:History,root:Address,argv:Words,files:Files) -> bool {
    forall|reply:Reply| #[trigger] log.contains(reply) ==> matches_reply(log,root,argv,files,reply)
}

spec fn admitted(log:History,root:Address,argv:Words,files:Files) -> bool {
    obs::keys(log).no_duplicates() && matching(log,root,argv,files)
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

proof fn frame(log:History,part:History,root:Address,original:Words,files:Files,at:Address,argv:Words,
    depth:nat,vendor_depth:nat,replaying:bool,index:int,complete:bool)
    requires admitted(log,root,original,files), inside(part,log), prefix(root,at), source(log,root,original,at) == Some(argv),
        order::groups(part,at,argv.len(),depth,true,replaying,index,if complete { ArgEnd::At(argv.len() as int) } else { ArgEnd::Cut }),
        vendor(files,at,argv,vendor_depth,index) is Some,
    ensures {
        let expected = vendor(files,at,argv,vendor_depth,index)->Some_0;
        prefix(used(part),expected) && (complete ==> used(part) == expected)
    },
    decreases part.len(), 3int,
{
    if part.len() == 0 {
        assert(used(part) =~= Seq::<Bytes>::empty());
    } else {
        let entry = part[0];
        part.lemma_index_contains(0);
        let word = argv[index];
        let expected_head = vendor_group(files,at,word,vendor_depth,index);
        let expected_tail = vendor(files,at,argv,vendor_depth,index+1);
        reveal(vendor);
        assert(vendor(files,at,argv,vendor_depth,index) == match (expected_head,expected_tail) {
            (Some(head),Some(tail)) => Some(head+tail), _ => None,
        });
        singleton(entry);
        if entry->Group_2 is None {
            assert(part =~= seq![entry]);
            assert(used(part) =~= Words::empty());
        } else {
            let shape = entry->Group_2->Some_0.2;
            assert(matches_reply(log,root,original,files,entry));
            let whole = part.skip(1);
            slice_inside(part,log,1,part.len() as int);
            if !complete && order::group(whole,at,depth,true,replaying,index,shape,false) {
                group(log,whole,root,original,files,at,argv,depth,vendor_depth,replaying,index,shape,false);
                assert(part =~= seq![entry]+whole);
                joined(seq![entry],whole);
                combined(used(whole),expected_head->Some_0,Words::empty(),expected_tail->Some_0);
            } else {
                let cut = order::boundary(part,(at,Site::Group(index+1)));
                let head = part.subrange(1,cut);
                let tail = part.skip(cut);
                assert(order::group_ending(part,at,argv.len(),depth,true,replaying,index,index+1,shape,
                    if complete { ArgEnd::At(argv.len() as int) } else { ArgEnd::Cut },cut));
                slice_inside(part,log,1,cut);
                slice_inside(part,log,cut,part.len() as int);
                group(log,head,root,original,files,at,argv,depth,vendor_depth,replaying,index,shape,true);
                frame(log,tail,root,original,files,at,argv,depth,vendor_depth,replaying,index+1,complete);
                assert(part =~= seq![entry]+(head+tail));
                joined(seq![entry],head+tail);
                joined(head,tail);
                combined(used(head),expected_head->Some_0,used(tail),expected_tail->Some_0);
            }
        }
    }
}

proof fn group(log:History,part:History,root:Address,original:Words,files:Files,at:Address,argv:Words,
    depth:nat,vendor_depth:nat,replaying:bool,index:int,shape:Shape,complete:bool)
    requires admitted(log,root,original,files), inside(part,log), prefix(root,at), source(log,root,original,at) == Some(argv),
        0 <= index < argv.len(),
        if include_word(argv[index]) { shape == Shape::Fields(argv[index].skip(1),None) } else { shape is Word },
        order::group(part,at,depth,true,replaying,index,shape,complete), vendor_group(files,at,argv[index],vendor_depth,index) is Some,
    ensures {
        let expected = vendor_group(files,at,argv[index],vendor_depth,index)->Some_0;
        prefix(used(part),expected) && (complete ==> used(part) == expected)
    },
    decreases part.len(), 2int,
{
    if shape is Word {
        if part.len() == 0 { assert(used(part) =~= Words::empty()); }
        else {
            part.lemma_index_contains(0);
            let reply = part[0];
            assert(matches_reply(log,root,original,files,reply));
            assert(part =~= seq![reply]);
            singleton(reply);
        }
    } else {
        file_list(log,part,root,original,files,at,argv,depth,vendor_depth,replaying,index,complete);
    }
}

proof fn file_list(log:History,part:History,root:Address,original:Words,files:Files,at:Address,argv:Words,
    depth:nat,vendor_depth:nat,replaying:bool,index:int,complete:bool)
    requires admitted(log,root,original,files), inside(part,log), prefix(root,at), source(log,root,original,at) == Some(argv),
        0 <= index < argv.len(), include_word(argv[index]),
        order::fields(part,at,depth,true,replaying,index,argv[index].skip(1),0,if complete { ListEnd::Done } else { ListEnd::Cut }),
        vendor_group(files,at,argv[index],vendor_depth,index) is Some,
    ensures {
        let expected = vendor_group(files,at,argv[index],vendor_depth,index)->Some_0;
        prefix(used(part),expected) && (complete ==> used(part) == expected)
    },
    decreases part.len(), 1int,
{
    let word = argv[index];
    let len = (word.len()-1) as nat;
    if part.len() == 0 { assert(used(part) =~= Words::empty()); }
    else {
        let scan = part[0];
        part.lemma_index_contains(0);
        assert(matches_reply(log,root,original,files,scan));
        singleton(scan);
        match scan->Field_3 {
            Err(_) => { assert(part =~= seq![scan]); },
            Ok(Some(field)) => {
                assert(field.span.start == 0 && field.next == len);
                let whole = part.skip(1);
                slice_inside(part,log,1,part.len() as int);
                if !complete && order::field_body(whole,at,depth,true,replaying,index,field,word.skip(1),false) {
                    included(log,whole,root,original,files,at,argv,depth,vendor_depth,replaying,index,field,false);
                    assert(part =~= seq![scan]+whole);
                    joined(seq![scan],whole);
                } else {
                    let cut = order::boundary(part,(at,Site::Field(index,len as int)));
                    let head = part.subrange(1,cut);
                    let tail = part.skip(cut);
                    assert(order::field_ending(part,at,depth,true,replaying,index,word.skip(1),field,
                        if complete { ListEnd::Done } else { ListEnd::Cut },cut));
                    slice_inside(part,log,1,cut);
                    slice_inside(part,log,cut,part.len() as int);
                    included(log,head,root,original,files,at,argv,depth,vendor_depth,replaying,index,field,true);
                    if tail.len() > 0 {
                        tail.lemma_index_contains(0);
                        assert(matches_reply(log,root,original,files,tail[0]));
                        assert(order::fields(tail,at,depth,true,replaying,index,word.skip(1),len as int,if complete { ListEnd::Done } else { ListEnd::Cut }));
                        assert(tail.len() == 1);
                        assert(tail =~= seq![tail[0]]);
                        singleton(tail[0]);
                    } else { assert(used(tail) =~= Words::empty()); }
                    assert(part =~= seq![scan]+(head+tail));
                    joined(seq![scan],head+tail);
                    joined(head,tail);
                }
            },
            _ => { assert(false); },
        }
    }
}

proof fn included(log:History,part:History,root:Address,original:Words,files:Files,at:Address,argv:Words,
    depth:nat,vendor_depth:nat,replaying:bool,index:int,field:crate::bounds::IncludeField,complete:bool)
    requires admitted(log,root,original,files), inside(part,log), prefix(root,at), source(log,root,original,at) == Some(argv),
        0 <= index < argv.len(), include_word(argv[index]),
        field.span.start == 0 && field.span.end == argv[index].len()-1 && field.decoded is None,
        order::field_body(part,at,depth,true,replaying,index,field,argv[index].skip(1),complete), vendor_group(files,at,argv[index],vendor_depth,index) is Some,
    ensures {
        let expected = vendor_group(files,at,argv[index],vendor_depth,index)->Some_0;
        prefix(used(part),expected) && (complete ==> used(part) == expected)
    },
    decreases part.len(), 0int,
{
    let child = at.push((index,0));
    let last = if part.len() > 0 { part.last() } else { arbitrary() };
    let encoded = (last matches Reply::Encode(address,group,start,_,_) && address == at && group == index && start == 0) && part.len() > 0;
    let body = if encoded { part.drop_last() } else { part };
    if encoded {
        assert(part =~= body+seq![last]);
        joined(body,seq![last]);
        singleton(last);
    }
    slice_inside(part,log,0,body.len() as int);
    if body.len() == 0 { assert(used(body) =~= Words::empty()); }
    else {
        let read = body[0];
        body.lemma_index_contains(0);
        singleton(read);
        match read->Read_2 {
            None => { assert(body =~= seq![read]); },
            Some(input) => {
                assert(read matches Reply::Read(address,_,Some(_)) && address == child && depth > 0);
                assert(child != root);
                assert(prefix(root,child));
                assert(child.drop_last() =~= at);
                obs::lookup_observed(log,choose|i:int| 0 <= i < log.len() && log[i] == read);
                assert(source(log,root,original,child) == Some(input.prepared));
                assert(matches_reply(log,root,original,files,read));
                assert(child.last() == (index,0));
                assert(field.filename(argv[index].skip(1)) =~= argv[index].skip(1));
                assert(read->Read_1 == argv[index].skip(1) && files(child,argv[index].skip(1)) == Some(input.contents));
                lexer::decoded_tokens(input.contents,input.decoded);
                assert(input.prepared == lexer::tokens(input.contents));
                let rest = body.skip(1);
                let staged = rest.len() > 0 && order::end_stage(rest.last(),child);
                let arms = if staged { rest.drop_last() } else { rest };
                if staged {
                    assert(rest =~= arms + seq![rest.last()]);
                    joined(arms,seq![rest.last()]);
                    singleton(rest.last());
                }
                assert(body =~= seq![read]+rest);
                joined(seq![read],rest);
                assert((complete || encoded || staged) ==> order::groups(arms,child,input.prepared.len(),(depth-1) as nat,true,replaying,0,ArgEnd::At(input.prepared.len() as int)));
                assert(!(complete || encoded || staged) ==> order::groups(arms,child,input.prepared.len(),(depth-1) as nat,true,replaying,0,ArgEnd::Cut));
                slice_inside(body,log,1,1+arms.len() as int);
                assert(arms =~= body.subrange(1,1+arms.len() as int));
                assert(vendor_depth > 0);
                assert(vendor_group(files,at,argv[index],vendor_depth,index) == vendor(files,child,input.prepared,(vendor_depth-1) as nat,0));
                frame(log,arms,root,original,files,child,input.prepared,(depth-1) as nat,(vendor_depth-1) as nat,replaying,0,complete || encoded || staged);
            },
        }
    }
}

proof fn compare(log:History,root:Address,argv:Words,depth:nat,vendor_depth:nat,replaying:bool,files:Files,complete:bool)
    requires admitted(log,root,argv,files),
        order::groups(log,root,argv.len(),depth,true,replaying,0,if complete { ArgEnd::At(argv.len() as int) } else { ArgEnd::Cut }),
        vendor(files,root,argv,vendor_depth,0) is Some,
    ensures {
        let expected = vendor(files,root,argv,vendor_depth,0)->Some_0;
        prefix(used(log),expected) && (complete ==> used(log) == expected)
    },
{
    frame(log,log,root,argv,files,root,argv,depth,vendor_depth,replaying,0,complete);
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

// The finite reference need not use the library's recursion limit. A native
// limit failure or callback break still gives the vendor word prefix.
proof fn compare_returning<I:replay::Session<F,E>,F,E>(frame:&F,depth:nat,vendor_depth:nat,initial:I,observed:I,files:Files,
    output:replay::ReplayResult<I::File,E>)
    requires !I::file_relative(), replay::returned(frame,depth,initial,observed,output), initial.progress().history.len() == 0,
        matching(observed.progress().history,I::address(frame),I::argv(frame),files),
        vendor(files,I::address(frame),I::argv(frame),vendor_depth,0) is Some,
    ensures {
        let expected = vendor(files,I::address(frame),I::argv(frame),vendor_depth,0)->Some_0;
        let callbacks = visitor_words(observed.progress().visits());
        prefix(callbacks,expected) && (observed.progress().fault is None ==> callbacks == expected)
    },
{
    let progress = observed.progress();
    let log = progress.history;
    assert(log.skip(0) =~= log);
    compare(log,I::address(frame),I::argv(frame),depth,vendor_depth,I::replay_mode(frame),files,progress.fault is None);
    same_visits(log);
}

// Compose the actual public output and descriptor identity with the independent C lexer.
proof fn staged_arguments<I:replay::Session<F,E>,F,E>(frame:&F,depth:nat,initial:I,observed:I,output:replay::ReplayResult<I::File,E>,index:int)
    -> (i:int)
    requires
        replay::returned(frame,depth,initial,observed,output),
        output matches Ok(core::ops::ControlFlow::Continue(Some(_))),
        initial.progress().history.len() == 0,
        0 <= index < observed.progress().history.len(),
        observed.progress().history[index] is Stage,
        I::encoding() == |argv:Words,bytes:Bytes| gnu_represents(bytes,argv),
    ensures {
        let log = observed.progress().history;
        let tag = log[index]->Stage_0;
        let child = obs::child_input(log.take(index),tag.address)->Some_0;
        let owners = match output {
            Ok(core::ops::ControlFlow::Continue(Some((_,files)))) => files.0@,
            _ => Seq::empty(),
        };
        0 <= i < owners.len() && backs(owners[i],tag.image)
            && crate::staged::names_slot(tag.image.path,owners[i].slot())
            && lexer::tokens(owners[i].bytes()) == render::arguments(log.take(index),tag.address,child.prepared).words
    },
{
    let log = observed.progress().history;
    let item = log[index];
    let tag = item->Stage_0;
    assert(render::stage_image(log,index,I::encoding()));
    log.lemma_index_contains(index);
    let has_stage = |r:Reply| r is Stage;
    log.lemma_filter_contains(has_stage,index);
    let stages = log.filter(has_stage);
    let k = choose|k:int| 0 <= k < stages.len() && stages[k] == item;
    let registered = stages.map_values(|r:Reply| r->Stage_0);
    assert(registered[k] == tag);
    registered.lemma_index_contains(k);
    assert(obs::registrations(log).contains(tag));
    let owners = match output {
            Ok(core::ops::ControlFlow::Continue(Some((_,files)))) => files.0@,
            _ => Seq::empty(),
        };
    let i = choose|i:int| 0 <= i < owners.len() && #[trigger] backs(owners[i],tag.image);
    let source = obs::child_input(log.take(index),tag.address)->Some_0;
    assert(render::arguments(log.take(index),tag.address,source.prepared).words == tag.image.words);
    assert(crate::staged::names_slot(tag.image.path,owners[i].slot()));
    lexer::encoded_tokens(owners[i].bytes(),tag.image.words);
    i
}

proof fn installed_stage<F:OpenFile,G:OpenFile>(stage:Image,owner:Arc<F>,
    capture:Arc<G>,ready:DescriptorTable,
    installed:InstalledImage)
    requires backs(owner,stage), crate::staged::names_slot(stage.path,owner.slot()),
        capture.slot() == owner.slot(), capture.description() == owner.description(),
        inheritance::marked(capture,ready,false),
        install_effects(installed,(ready,installed.4),installed.5),
    ensures installed.3.contains_key(stage.slot), installed.3[stage.slot] == stage.description,
        inheritance::named_description(stage.path,ready) == Some(stage.description),
{
    assert(inheritance::after_exec(owner.slot(),ready) == Some(owner.description()));
    installed_descriptor(installed,(ready,installed.4),installed.5,stage.slot);
}

// A successful procfs open uses a fresh open file description of the file
// named by the inherited slot. The newly opened slot is used for stat and read.
proof fn reopened_stage<I:RegularFiles<Metadata=Version>>(stage:Image,installed:InstalledImage,
    events:Seq<FileEvent<Version,I::Error>>,before:usize,after:usize,returned:Bytes,
    object:spec_fn(int)->FileIdentity, contents:spec_fn(FileIdentity)->Bytes)
    requires installed.3.contains_key(stage.slot), installed.3[stage.slot] == stage.description,
        read::read_result::<I>(events,stage.path,before,after,Ok(returned)),
        // Successful Linux procfs resolution in the child, with the retained
        // slot left live and the staged file contents stable.
        events[2] matches FileEvent::Stat(_,Ok((sample,true))) &&
            sample.sampled_identity() == object(installed.3[stage.slot]) &&
            returned == contents(sample.sampled_identity()),
        contents(object(stage.description)) == stage.bytes,
    ensures returned == stage.bytes,
        events[1] matches FileEvent::Open(path,Ok(fd)) && path == stage.path &&
            (events[3] matches FileEvent::Closed(target,ReadState::Observed(_,bytes))
                && target == fd && bytes == stage.bytes),
{
    let t = crate::trace::start(events,Ok::<_,I::Error>(returned));
    let open = crate::trace::tail(t);
    let stat = crate::trace::tail(open);
    let closed = crate::trace::tail(stat);
    assert(crate::trace::event(open) == events[1]);
    assert(crate::trace::event(stat) == events[2]);
    assert(crate::trace::event(closed) == events[3]);
}

// The live regular response loader provides the successful same-slot
// open/stat/read/close trace used by the procfs object join.
fn read_staged<N:Namespace>(input:&mut RegularInput<N>,path:&[u8],remaining:&mut usize,
    Ghost(stage):Ghost<Image>,Ghost(installed):Ghost<InstalledImage>,
    Ghost(object):Ghost<spec_fn(int)->FileIdentity>,Ghost(contents):Ghost<spec_fn(FileIdentity)->Bytes>)
    -> (r:Result<Vec<u8>,Os<N>>)
    requires old(input).events().len() == 0, path@ == stage.path,
        installed.3.contains_key(stage.slot), installed.3[stage.slot] == stage.description,
        contents(object(stage.description)) == stage.bytes,
    ensures read::read_result::<RegularInput<N>>(final(input).events(),stage.path,*old(remaining),*final(remaining),
            match r { Ok(bytes) => Ok(bytes@), Err(e) => Err(e) }),
        match (r,final(input).events()[2]) {
            (Ok(bytes),FileEvent::Stat(_,Ok((stat,true)))) =>
                stat.sampled_identity() == object(installed.3[stage.slot]) &&
                    bytes@ == contents(stat.sampled_identity()) ==> bytes@ == stage.bytes,
            _ => true,
        },
{
    let ghost budget = *remaining;
    let r = response_open::read_regular(input,path,remaining);
    proof {
        if let Ok(bytes) = &r {
            let events = input.events();
            if events[2] matches FileEvent::Stat(_,Ok((stat,true))) &&
                stat.sampled_identity() == object(installed.3[stage.slot]) && bytes@ == contents(stat.sampled_identity()) {
                reopened_stage::<RegularInput<N>>(stage,installed,events,budget,*remaining,bytes@,object,contents);
            }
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

pub(crate) open spec fn captures_slot<G:OpenFile>(captured:Seq<Arc<G>>,slot:u32,description:int) -> bool {
    exists|j:int| 0 <= j < captured.len() && (#[trigger] captured[j]).slot() == slot &&
        captured[j].description() == description
}

pub(crate) open spec fn captured_owners<F:OpenFile,G:OpenFile>(owners:Seq<Arc<F>>,captured:Seq<Arc<G>>) -> bool {
    forall|i:int| 0 <= i < owners.len() ==>
        captures_slot(captured,(#[trigger] owners[i]).slot(),owners[i].description())
}

pub(crate) proof fn captures_prepared<F:OpenFile>(prior:Seq<Arc<F>>,owners:Seq<Arc<F>>,captured:Seq<Arc<F>>)
    requires captured == prior + owners,
    ensures captured_owners(owners,captured),
{
    assert forall|i:int| 0 <= i < owners.len() implies
        captures_slot(captured,(#[trigger] owners[i]).slot(),owners[i].description()) by {
        assert(captured[prior.len() + i] == owners[i]);
    }
}

// Use the hook's actual captured owners and the actual exec argument tail.
// Each staged occurrence is discharged by the same chronological registration
// that produced its edited field, including nested response images.
pub(crate) proof fn installed_rewrite<I:replay::Session<F,E>,F,E,G:OpenFile>(
    frame:&F,depth:nat,initial:I,observed:I,output:replay::ReplayResult<I::File,E>,
    args:Vec<Vec<u8>>,owners:crate::staged::Owners<Arc<I::File>>,captured:Seq<Arc<G>>,
    ready:DescriptorTable,installed:InstalledImage,
    reads:ChildReads,object:spec_fn(int)->FileIdentity,contents:spec_fn(FileIdentity)->Bytes,
)
    requires
        replay::returned(frame,depth,initial,observed,output),
        output == Ok(core::ops::ControlFlow::Continue(Some((args,owners)))),
        initial.progress().history.len() == 0,
        I::encoding() == |argv:Words,bytes:Bytes| gnu_represents(bytes,argv),
        rewritten_agrees(observed.progress().history,I::argv(frame),depth,
            crate::quoting::word_bytes(args@),child_bytes(reads)),
        installed.1.len() > 0 &&
            crate::quoting::word_bytes(installed.1.skip(1)) == crate::quoting::word_bytes(args@),
        captured_owners(owners.0@,captured),
        forall|j:int| 0 <= j < captured.len() ==> inheritance::marked(#[trigger] captured[j],ready,false),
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
                let k = staged_arguments(frame,depth,initial,observed,output,i);
                let owner = owners.0@[k];
                let j = choose|j:int| 0 <= j < captured.len() && (#[trigger] captured[j]).slot() == owner.slot()
                    && captured[j].description() == owner.description();
                installed_stage(reg.image,owner,captured[j],ready,installed);
                assert(actual(at,path) == Some(reg.image.bytes));
            }
        }
    }
    same_expansion(borrowed,actual,Address::empty(),crate::quoting::word_bytes(args@),depth,0);
}

spec fn edited_reply(log:History,root:Address,argv:Words,other:Files,reply:Reply) -> bool {
    match reply {
        Reply::Group(at,i,Some((_,prefix,shape))) =>
            prefix == (if shape is Word { Bytes::empty() } else { seq![b'@'] })
                && matches_reply(log,root,argv,other,reply),
        Reply::Word(_,_,word) =>
            (word.replacement matches Some(bytes) ==> !include_word(bytes) && !bytes.contains(0))
                && matches_reply(log,root,argv,other,reply),
        Reply::Read(at,path,Some(data)) => obs::lookup(log,(at,Site::Stage)) is None ==>
            other(at,path) == Some(data.contents)
                && lexer::decoded(data.contents,data.decoded) && data.decoded == data.prepared,
        Reply::Encode(_,_,_,path,answer) => answer == Some(path),
        _ => matches_reply(log,root,argv,other,reply),
    }
}

spec fn edited_profile(log:History,root:Address,argv:Words,other:Files) -> bool {
    &&& obs::keys(log).no_duplicates()
    &&& render::staged_since(Seq::empty(),log,|argv:Words,bytes:Bytes| gnu_represents(bytes,argv))
    &&& forall|reply:Reply| #[trigger] log.contains(reply) ==> edited_reply(log,root,argv,other,reply)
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

proof fn within(log:History,start:int,end:int,reply:Reply,at:int)
    requires 0 <= start <= end <= log.len(), 0 <= at < end-start, log.subrange(start,end)[at] == reply,
    ensures log.contains(reply), log[start+at] == reply,
{
    log.lemma_index_contains(start+at);
}

proof fn fresh_upto(log:History,old:int,new:int,region:obs::Region)
    requires 0 <= old <= new <= log.len(), obs::fresh(log.take(old),region), obs::fresh(log.subrange(old,new),region),
    ensures obs::fresh(log.take(new),region),
{
    assert forall|i:int| 0 <= i < new implies !region(#[trigger] log.take(new)[i].key()) by {
        if i < old { assert(log.take(new)[i] == log.take(old)[i]); }
        else { assert(log.take(new)[i] == log.subrange(old,new)[i-old]); }
    }
}

proof fn fresh_after(log:History,old:int,new:int,region:obs::Region)
    requires 0 <= new <= old <= log.len(), obs::fresh(log.skip(old),region), obs::fresh(log.subrange(new,old),region),
    ensures obs::fresh(log.skip(new),region),
{
    assert forall|i:int| 0 <= i < log.len()-new implies !region(#[trigger] log.skip(new)[i].key()) by {
        if i+new < old { assert(log.skip(new)[i] == log.subrange(new,old)[i]); }
        else { assert(log.skip(new)[i] == log.skip(old)[(i+new)-old]); }
    }
}

spec fn selected_args(log:History,at:Address,argv:Words,rendered:bool) -> Words {
    if rendered { render::arguments(log,at,argv).words } else { argv }
}

#[verifier::rlimit(50)]
proof fn edited_frame(log:History,start:int,end:int,root:Address,original:Words,files:Files,
    at:Address,argv:Words,depth:nat,index:int,rendered:bool)
    requires
        0 <= start <= end <= log.len(),
        edited_profile(log,root,original,files),
        source(log,root,original,at) == Some(argv),
        prefix(root,at),
        0 <= index <= argv.len(),
        order::groups(log.subrange(start,end),at,argv.len(),depth,true,true,index,ArgEnd::At(argv.len() as int)),
        obs::fresh(log.take(start),obs::group_suffix(at,index)),
        obs::fresh(log.skip(end),obs::group_suffix(at,index)),
        rendered ==> render::complete(log,at,argv),
        !rendered ==> !obs::edited(log.subrange(start,end)),
    ensures vendor(replay_files(log,files),at,selected_args(log,at,argv,rendered),depth,index)
        == Some(edited_words(log.subrange(start,end))),
    decreases end-start, 2int,
{
    let part = log.subrange(start,end);
    let actual = selected_args(log,at,argv,rendered);
    if part.len() == 0 {
        assert(index == argv.len());
        if rendered {
            render::arguments_length(log,at,argv);
        }
        assert(actual.len() == argv.len());
        reveal(vendor);
        assert(edited_words(part) =~= Words::empty());
    } else {
        let entry = part[0];
        within(log,start,end,entry,0);
        assert(edited_reply(log,root,original,files,entry));
        let (next,_,shape) = entry->Group_2->Some_0;
        assert(next == index+1);
        let cut = order::boundary(part,(at,Site::Group(next)));
        let body = part.subrange(1,cut);
        let tail = part.skip(cut);
        let split = start + cut;
        assert(order::group_ending(part,at,argv.len(),depth,true,true,index,next,shape,ArgEnd::At(argv.len() as int),cut));
        assert(tail =~= log.subrange(split,end));
        assert(body =~= log.subrange(start+1,split));
        assert(part =~= seq![entry]+(body+tail));
        order::group_scope(body,at,depth,true,true,index,shape,true);
        order::frame_scope(tail,at,argv.len(),depth,true,true,next,ArgEnd::At(argv.len() as int));
        assert(obs::fresh(log.subrange(start,split),obs::group_suffix(at,next))) by {
            assert forall|i:int| 0 <= i < split-start implies !(obs::group_suffix(at,next))(#[trigger] log.subrange(start,split)[i].key()) by {
                if i == 0 { assert(log.subrange(start,split)[i] == entry); }
                else { assert(log.subrange(start,split)[i] == body[i-1]); }
            }
        }
        assert(obs::fresh(log.take(start),obs::group_suffix(at,next)));
        fresh_upto(log,start,split,obs::group_suffix(at,next));
        assert(obs::fresh(log.skip(end),obs::group_suffix(at,next)));
        obs::edited_join(body,tail);
        obs::edited_join(seq![entry],body+tail);
        if rendered {
            render::selected_word(log,at,argv,entry);
        }
        assert(actual.len() == argv.len());
        assert(next <= actual.len());
        edited_frame(log,split,end,root,original,files,at,argv,depth,next,rendered);
        if shape is Word {
            assert(body.len() == 1);
            let word = body[0];
            within(log,start+1,split,word,0);
            assert(edited_reply(log,root,original,files,word));
            obs::lookup_observed(log,start+1);
            let expected = word->Word_2.replacement.unwrap_or(argv[index]);
            assert(rendered ==> actual[index] == expected);
            assert(!rendered ==> actual[index] == expected);
            assert(!include_word(expected));
            assert(body =~= seq![word]);
            edits_single(word);
            reveal(vendor_group);
            assert(vendor_group(replay_files(log,files),at,actual[index],depth,index) == Some(edited_words(body)));
        } else {
            let lane = obs::field_suffix(at,index,0);
            assert(obs::fresh(log.take(start),lane));
            assert(obs::fresh(log.subrange(start,start+1),lane));
            fresh_upto(log,start,start+1,lane);
            assert(obs::fresh(log.skip(end),lane));
            assert(obs::fresh(tail,lane));
            fresh_after(log,end,split,lane);
            edited_include(log,start+1,split,root,original,files,at,argv,depth,index,entry,rendered);
        }
        edits_single(entry);
        edits_join(seq![entry],body+tail);
        edits_join(body,tail);
        reveal(vendor);
    }
}

spec fn include_body(at:Address,index:int,field:IncludeField,read:Reply,
    arms:History,staged:Option<Registration>) -> History {
    let visited = seq![Reply::Field(at,index,0,Ok(Some(field))),read] + arms;
    match staged {
        Some(reg) => visited.push(Reply::Stage(reg))
            .push(Reply::Encode(at,index,0,reg.image.path,Some(reg.image.path))),
        None => visited,
    }
}

proof fn rendered_include(log:History,start:int,end:int,at:Address,index:int,operand:Bytes,
    field:IncludeField,read:Reply,arms:History,staged:Option<Registration>)
    requires 0 <= start <= end <= log.len(),
        field.span.start == 0 && field.span.end == operand.len(),
        read matches Reply::Read(addr,path,Some(_)) && addr == at.push((index,0)) && path == operand,
        staged matches Some(reg) ==> reg.address == at.push((index,0)),
        obs::grows(History::empty(),arms,obs::group_suffix(at.push((index,0)),0)),
        log.subrange(start,end) == include_body(at,index,field,read,arms,staged)
            .push(Reply::Field(at,index,operand.len() as int,Ok(None))),
        obs::fresh(log.take(start),obs::field_suffix(at,index,0)),
        obs::fresh(log.skip(end),obs::field_suffix(at,index,0)),
    ensures {
        let fields = render::fields(log,at,index,operand);
        &&& fields.text == match staged { Some(reg) => reg.image.path, None => operand }
        &&& fields.changed == (staged is Some)
        &&& fields.spliced == (staged is Some)
        &&& edited_words(log.subrange(start,end)) == edited_words(arms)
    },
{
    let scan = Reply::Field(at,index,0,Ok(Some(field)));
    let stop = Reply::Field(at,index,operand.len() as int,Ok(None));
    let base = seq![scan,read];
    let through = base+arms;
    let child = at.push((index,0));
    let lane = obs::group_suffix(child,0);
    render::append(History::empty(),at,index,operand,scan);
    render::append(seq![scan],at,index,operand,read);
    assert(base =~= seq![scan].push(read));
    assert(obs::grows(base,through,lane)) by {
        assert forall|i:int| base.len() <= i < through.len() implies lane(#[trigger] through[i].key()) by {
            assert(through[i] == arms[i-base.len()]);
        }
    }
    render::elsewhere(base,through,at,index,operand,child);
    edits_single(scan);
    edits_single(read);
    edits_single(stop);
    edits_join(seq![scan],seq![read]);
    assert(base =~= seq![scan]+seq![read]);
    edits_join(base,arms);
    if let Some(reg) = staged {
        let path = reg.image.path;
        let stage = Reply::Stage(reg);
        let encode = Reply::Encode(at,index,0,path,Some(path));
        render::append(through,at,index,operand,stage);
        render::append(through.push(stage),at,index,operand,encode);
        assert(operand.take(0) =~= Bytes::empty());
        assert(operand.skip(operand.len() as int) =~= Bytes::empty());
        reveal(crate::byte_edits::splice);
        edits_single(stage);
        edits_single(encode);
        assert(through.push(stage) =~= through+seq![stage]);
        assert(through.push(stage).push(encode) =~= (through+seq![stage])+seq![encode]);
        edits_join(through,seq![stage]);
        edits_join(through+seq![stage],seq![encode]);
    }
    let body = include_body(at,index,field,read,arms,staged);
    render::append(body,at,index,operand,stop);
    render::fields_from_slice(log,start,end,at,index,operand);
    assert(body.push(stop) =~= body+seq![stop]);
    edits_join(body,seq![stop]);
}

#[verifier::rlimit(35)]
proof fn edited_include(log:History,start:int,end:int,root:Address,original:Words,files:Files,
    at:Address,argv:Words,depth:nat,index:int,entry:Reply,rendered:bool)
    requires
        0 <= start <= end <= log.len(),
        edited_profile(log,root,original,files),
        source(log,root,original,at) == Some(argv), prefix(root,at),
        0 <= index < argv.len(), include_word(argv[index]),
        entry == Reply::Group(at,index,Some((index+1,seq![b'@'],Shape::Fields(argv[index].skip(1),None)))),
        log.contains(entry),
        order::fields(log.subrange(start,end),at,depth,true,true,index,argv[index].skip(1),0,ListEnd::Done),
        obs::fresh(log.take(start),obs::field_suffix(at,index,0)),
        obs::fresh(log.skip(end),obs::field_suffix(at,index,0)),
        rendered ==> render::complete(log,at,argv),
        !rendered ==> !obs::edited(log.subrange(start,end)),
    ensures vendor_group(replay_files(log,files),at,selected_args(log,at,argv,rendered)[index],depth,index)
        == Some(edited_words(log.subrange(start,end))),
    decreases end-start, 1int,
{
    let group = log.subrange(start,end);
    let operand = argv[index].skip(1);
    let length = operand.len() as int;
    let scan = group[0];
    within(log,start,end,scan,0);
    assert(edited_reply(log,root,original,files,scan));
    let field = scan->Field_3->Ok_0->Some_0;
    let cut = order::boundary(group,(at,Site::Field(index,length)));
    assert(scan == Reply::Field(at,index,0,Ok(Some(field))));
    assert(field.span.start == 0 && field.next == length && field.span.end == length && field.decoded is None);
    assert(field.filename(operand) =~= operand);
    assert(order::field_ending(group,at,depth,true,true,index,operand,field,ListEnd::Done,cut));
    let stop = group[cut];
    assert(group.skip(cut).len() != 0);
    within(log,start,end,stop,cut);
    assert(edited_reply(log,root,original,files,stop));
    assert(stop == Reply::Field(at,index,length,Ok(None)));
    assert(group.len() == cut+1);
    let portion = group.subrange(1,cut);
    let child = at.push((index,0));
    assert(order::field_body(portion,at,depth,true,true,index,field,operand,true));
    assert(portion.len() > 0);
    let encoded = portion.last() matches Reply::Encode(a,q,r,_,_) && a == at && q == index && r == 0 && portion.len() > 0;
    let body = if encoded { portion.drop_last() } else { portion };
    assert(order::child(body,child,depth,true,true,operand,true));
    assert(body.len() > 0 && depth > 0);
    let read = body[0];
    let data = read->Read_2->Some_0;
    assert(portion[0] == read && read == Reply::Read(child,operand,Some(data)));
    let rest = body.skip(1);
    assert(body =~= seq![read]+rest);
    obs::edited_join(seq![read],rest);
    let stage = rest.len() > 0 && order::end_stage(rest.last(),child);
    assert(stage == encoded);
    let arms = if stage { rest.drop_last() } else { rest };
    let child_start = start+2;
    let child_end = child_start+arms.len() as int;
    assert(arms =~= log.subrange(child_start,child_end));
    assert(order::groups(arms,child,data.prepared.len(),(depth-1) as nat,true,true,0,ArgEnd::At(data.prepared.len() as int)));
    order::frame_scope(arms,child,data.prepared.len(),(depth-1) as nat,true,true,0,ArgEnd::At(data.prepared.len() as int));
    within(log,start,end,read,1);
    obs::lookup_observed(log,start+1);
    assert(source(log,root,original,child) == Some(data.prepared));
    assert(edited_reply(log,root,original,files,read));
    assert(prefix(root,child));
    let lane = obs::group_suffix(child,0);
    assert(obs::fresh(log.take(start),lane));
    assert(obs::fresh(log.subrange(start,child_start),lane)) by {
        assert(log.subrange(start,child_start) =~= seq![scan,read]);
    }
    fresh_upto(log,start,child_start,lane);
    assert(obs::fresh(log.skip(end),lane));
    let payload = if stage { body.last()->Stage_0.image } else { arbitrary() };
    let out_path = if stage { payload.path } else { operand };
    if stage {
        let item = body.last();
        assert(item is Stage && item->Stage_0.address == child);
        assert(log[child_end] == item);
        log.lemma_index_contains(child_end);
        obs::lookup_observed(log,child_end);
        assert(edited_reply(log,root,original,files,portion.last())) by {
            assert(log[child_end+1] == portion.last());
            log.lemma_index_contains(child_end+1);
        }
        assert(portion.last() == Reply::Encode(at,index,0,payload.path,Some(payload.path)));
        assert(render::stage_image(log,child_end,|argv:Words,bytes:Bytes| gnu_represents(bytes,argv)));
        let before = log.take(child_end);
        assert(obs::keys(before) =~= obs::keys(log).take(child_end));
        assert(obs::keys(before).no_duplicates()) by {
            assert forall|i:int,j:int| 0 <= i < j < before.len() implies
                #[trigger] obs::keys(before)[i] != #[trigger] obs::keys(before)[j] by {
                assert(obs::keys(before)[i] == obs::keys(log)[i]);
                assert(obs::keys(before)[j] == obs::keys(log)[j]);
            }
        }
        assert(before[start+1] == read);
        obs::lookup_observed(before,start+1);
        obs::lookup_prefix(before,log,(child,Site::Read));
        assert(obs::child_input(log.take(child_end),child) == Some(data));
        assert(payload.path.len() > 0);
        lexer::encoded_tokens(payload.bytes,payload.words);
    } else {
        assert(!obs::edited(arms));
    }
    assert(obs::fresh(log.subrange(child_end,end),lane)) by {
        if stage { assert(log.subrange(child_end,end) =~= seq![body.last(),portion.last(),stop]); }
        else { assert(log.subrange(child_end,end) =~= seq![stop]); }
    }
    fresh_after(log,end,child_end,lane);
    if stage {
        assert(obs::grows(log.take(child_end),log,|key:obs::Key| !lane(key))) by {
            assert forall|i:int| child_end <= i < log.len() implies !lane(#[trigger] log[i].key()) by {
                assert(log.skip(child_end)[i-child_end] == log[i]);
            }
        }
        render::arguments_outside(log.take(child_end),log,child,data.prepared,|key:obs::Key| !lane(key));
        assert(selected_args(log,child,data.prepared,true) == payload.words);
    } else {
        assert(portion =~= seq![read]+arms);
        assert(group =~= seq![scan,read]+arms+seq![stop]);
        no_stage_outside(log,start,end,at,index,arms,scan,read,stop);
        lexer::decoded_tokens(data.contents,data.decoded);
    }
    edited_frame(log,child_start,child_end,root,original,files,child,data.prepared,(depth-1) as nat,0,stage);
    let staged = if stage { Some(body.last()->Stage_0) } else { None };
    let base = seq![scan,read] + arms;
    if stage {
        assert(rest =~= arms.push(body.last()));
        assert(portion =~= body.push(portion.last()));
        assert(group =~= base.push(body.last()).push(portion.last()).push(stop));
    }
    assert(group =~= include_body(at,index,field,read,arms,staged).push(stop));
    rendered_include(log,start,end,at,index,operand,field,read,arms,staged);
    if rendered {
        render::selected_word(log,at,argv,entry);
        assert(selected_args(log,at,argv,rendered)[index] =~= seq![b'@']+out_path);
    } else {
        assert(!stage) by {
            if stage {
                assert(obs::edited(body));
                assert(group =~= seq![scan]+(body+seq![portion.last(),stop]));
                obs::edited_join(body,seq![portion.last(),stop]);
                obs::edited_join(seq![scan],body+seq![portion.last(),stop]);
            }
        }
        assert(argv[index] =~= seq![b'@']+out_path);
    }
    assert(out_path.len() > 0);
    let captured = if stage { payload.bytes } else { data.contents };
    let word = selected_args(log,at,argv,rendered)[index];
    assert(include_word(word));
    assert(word.skip(1) =~= out_path);
    assert(replay_files(log,files)(child,out_path) == Some(captured));
    assert(lexer::tokens(captured) == selected_args(log,child,data.prepared,stage));
    assert(vendor_group(replay_files(log,files),at,selected_args(log,at,argv,rendered)[index],depth,index)
        == vendor(replay_files(log,files),child,selected_args(log,child,data.prepared,stage),(depth-1) as nat,0));
}

proof fn no_stage_outside(log:History,start:int,end:int,at:Address,
    index:int,arms:History,scan:Reply,read:Reply,stop:Reply)
    requires
        0 <= start <= end <= log.len(),
        log.subrange(start,end) == seq![scan,read]+arms+seq![stop],
        scan is Field, read is Read, stop is Field,
        obs::fresh(log.take(start),obs::field_suffix(at,index,0)),
        obs::fresh(log.skip(end),obs::field_suffix(at,index,0)),
        obs::grows(Seq::empty(),arms,obs::group_suffix(at.push((index,0)),0)),
    ensures obs::lookup(log,(at.push((index,0)),Site::Stage)) is None,
{
    let key = (at.push((index,0)),Site::Stage);
    assert((obs::field_suffix(at,index,0))(key));
    let keys = obs::keys(log);
    keys.index_of_first_ensures(key);
    if let Some(i) = keys.index_of_first(key) {
        assert(log[i].key() == key);
        let lane = obs::field_suffix(at,index,0);
        if i < start { assert(lane(log.take(start)[i].key())); }
        else if i >= end { assert(lane(log.skip(end)[i-end].key())); }
        else {
            let items = log.subrange(start,end);
            let beginning = seq![scan,read];
            let body = beginning+arms;
            assert(items == body+seq![stop]);
            assert(items.len() == 3+arms.len());
            assert(log[i] == items[i-start]);
            if i == start { assert(items[i-start] == scan); }
            else if i == start+1 { assert(items[i-start] == read); }
            else if i == end-1 { assert(items[i-start] == stop); }
            else {
                assert(2 <= i-start < body.len());
                assert(items[i-start] == body[i-start]);
                assert(body[i-start] == arms[i-start-2]);
                assert((obs::group_suffix(at.push((index,0)),0))(arms[i-start-2].key()));
            }
        }
    }
}

// Replay sees the edited argv, opening unchanged files through the caller's
// environment and staged files through the exact retained object.
proof fn compare_rewritten<I:replay::Session<F,E>,F,E>(
    frame:&F,depth:nat,initial:I,observed:I,output:replay::ReplayResult<I::File,E>,files:Files,
)
    requires
        replay::returned(frame,depth,initial,observed,output),
        output matches Ok(core::ops::ControlFlow::Continue(_)),
        !I::file_relative() && I::replay_mode(frame),
        initial.progress().history.len() == 0,
        I::encoding() == |argv:Words,bytes:Bytes| gnu_represents(bytes,argv),
        forall|reply:Reply| #[trigger] observed.progress().history.contains(reply) ==>
            edited_reply(observed.progress().history,I::address(frame),I::argv(frame),files,reply),
    ensures {
        let log = observed.progress().history;
        let actual = match output {
            Ok(core::ops::ControlFlow::Continue(Some((args,_)))) => crate::quoting::word_bytes(args@),
            _ => I::argv(frame),
        };
        vendor(replay_files(log,files),I::address(frame),actual,depth,0) == Some(edited_words(log))
    },
{
    let log = observed.progress().history;
    let root = I::address(frame);
    let original = I::argv(frame);
    let rendered = output matches Ok(core::ops::ControlFlow::Continue(Some(_)));
    assert(log.subrange(0,log.len() as int) =~= log);
    assert(log.take(0) =~= History::empty());
    assert(log.skip(log.len() as int) =~= History::empty());
    edited_frame(log,0,log.len() as int,root,original,files,root,original,depth,0,rendered);
}

// The environment supplies bytes only for occurrences that still open their
// original files after replay. A staged occurrence uses its registered image.
pub(crate) closed spec fn unchanged_files(log:History,files:spec_fn(Address,Bytes)->Option<Bytes>) -> bool {
    forall|i:int| 0 <= i < log.len() ==> match #[trigger] log[i] {
        Reply::Read(at,path,Some(input)) => obs::lookup(log,(at,Site::Stage)) is None ==> files(at,path) == Some(input.contents),
        _ => true,
    }
}

pub(crate) closed spec fn rewritten_agrees(log:History,original:Words,depth:nat,actual:Words,
    files:spec_fn(Address,Bytes)->Option<Bytes>) -> bool {
    vendor(replay_files(log,files),Seq::empty(),actual,depth,0) == Some(edited_words(log))
}

pub(crate) proof fn native_rewrite<I:replay::Session<F,E>,F,E>(frame:&F,depth:nat,initial:I,observed:I,
    output:replay::ReplayResult<I::File,E>,files:spec_fn(Address,Bytes)->Option<Bytes>)
    requires
        replay::returned(frame,depth,initial,observed,output),
        output matches Ok(core::ops::ControlFlow::Continue(_)),
        I::address(frame).len() == 0,
        !I::file_relative() && I::replay_mode(frame),
        initial.progress().history.len() == 0,
        I::gnu(),
        forall|word:Bytes| #[trigger] I::ordinary(word) ==> !obs::gnu_include(word),
        I::encoding() == |argv:Words,bytes:Bytes| gnu_represents(bytes,argv),
        obs::gnu_profile(observed.progress().history,I::argv(frame)),
        unchanged_files(observed.progress().history,files),
    ensures {
        let actual = match output {
            Ok(core::ops::ControlFlow::Continue(Some((args,_)))) => crate::quoting::word_bytes(args@),
            _ => I::argv(frame),
        };
        rewritten_agrees(observed.progress().history,I::argv(frame),depth,actual,files)
    },
{
    let log = observed.progress().history;
    let at = I::address(frame);
    let original = I::argv(frame);
    assert(at =~= Address::empty());
    assert forall|reply:Reply| #[trigger] log.contains(reply) implies edited_reply(log,at,original,files,reply) by {
        let i = choose|i:int| 0 <= i < log.len() && log[i] == reply;
        assert(obs::gnu_reply(log,original,reply));
        match reply {
            Reply::Group(addr,k,Some(_)) | Reply::Word(addr,k,_) | Reply::Field(addr,k,_,Ok(_)) => {
                assert(obs::original(log,original,addr,k) == spelling(log,at,original,addr,k)) by {
                    if addr.len() == 0 { assert(addr =~= at); }
                }
                if let Reply::Group(_,_,Some((_,prefix,Shape::Word))) = reply {
                    assert(prefix =~= Bytes::empty());
                }
                if let Reply::Word(_,_,word) = reply {
                    if let Some(value) = word.replacement {
                        assert(obs::admitted_word(log[i],|word:Bytes| I::ordinary(word)));
                        assert(!value.contains(0) && I::ordinary(value));
                        assert(!include_word(value));
                    }
                }
                assert(matches_reply(log,at,original,files,reply));
                assert(edited_reply(log,at,original,files,reply));
            },
            Reply::Read(addr,path,Some(input)) => {
                if obs::lookup(log,(addr,Site::Stage)) is None {
                    assert(files(addr,path) == Some(input.contents));
                }
                assert(edited_reply(log,at,original,files,reply));
            },
            _ => { assert(edited_reply(log,at,original,files,reply)); },
        }
    }
    compare_rewritten(frame,depth,initial,observed,output,files);
}

}
