//! Compare native response visits with the pinned C-locale GNU expansion.

use super::{Address, Event, Trace, Words, backs};
use crate::{
    chronology::{self as order, ArgEnd, ListEnd},
    observations::{self as obs, History, Reply, Shape, Site},
    quoting::{gnu_represents, tujob_gnu as lexer},
    render,
    replay::{self, prefix},
    staged::OpenFile,
};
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

spec fn include_word(word:Bytes) -> bool { word.len() > 1 && word[0] == b'@' }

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
                Some(field) => cursor == 0 && field.span.start == 0 && field.span.end == len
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

}
