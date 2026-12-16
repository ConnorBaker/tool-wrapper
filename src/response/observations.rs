//! Record one chronological reply for each observation of the recursive traversal.

use super::{bounds::IncludeField, load, model::*};
use crate::staged::OpenFile;
use std::sync::Arc;
use vstd::prelude::*;

verus! {

pub(super) enum Site {
    Group(int), Word(int), Field(int,int), Read, Encode(int,int), Stage,
}

pub(super) enum Shape {
    Word,
    Fields(Seq<u8>,Option<u8>),
}

pub(super) enum Reply {
    Group(Address,int,Option<(int,Seq<u8>,Shape)>),
    Word(Address,int,Observation),
    Field(Address,int,int,Result<Option<IncludeField>,()>),
    Read(Address,Seq<u8>,Option<load::Input>),
    Encode(Address,int,int,Seq<u8>,Option<Seq<u8>>),
    Stage(Registration),
    FailedStage(Address),
}

pub(super) type History = Seq<Reply>;
pub(super) type Key = (Address,Site);
pub(super) type Region = spec_fn(Key) -> bool;

impl Reply {
    pub(super) open spec fn key(self) -> Key {
        match self {
            Self::Group(at,i,_) => (at,Site::Group(i)),
            Self::Word(at,i,_) => (at,Site::Word(i)),
            Self::Field(at,i,c,_) => (at,Site::Field(i,c)),
            Self::Read(at,_,_) => (at,Site::Read),
            Self::Encode(at,i,start,_,_) => (at,Site::Encode(i,start)),
            Self::Stage(r) => (r.address,Site::Stage),
            Self::FailedStage(at) => (at,Site::Stage),
        }
    }

    pub(super) open spec fn effect(self) -> Option<Event> {
        match self {
            Self::Word(_,_,word) => Some(Event::Word(word)),
            Self::Field(at,i,c,_) => Some(Event::NextField(at,i,c)),
            Self::Read(at,path,_) => Some(Event::Read(at,path)),
            _ => None,
        }
    }
}

pub(super) open spec fn replacement(reply:Reply) -> bool {
    reply matches Reply::Word(_,_,word) && word.replacement is Some
}

pub(super) open spec fn edited(log:History) -> bool {
    exists|i:int| 0 <= i < log.len() && replacement(#[trigger] log[i])
}

pub(super) proof fn edited_reply(reply:Reply)
    ensures edited(seq![reply]) == replacement(reply),
{
    let one = seq![reply];
    if replacement(reply) {
        assert(one[0] == reply);
    } else if edited(one) {
        let i = choose|i:int| 0 <= i < one.len() && replacement(#[trigger] one[i]);
        assert(i == 0);
    }
}

pub(super) proof fn edited_suffix(log:History,start:int)
    requires 0 <= start <= log.len(), edited(log.skip(start)),
    ensures edited(log),
{
    edited_join(log.take(start),log.skip(start));
    assert(log.take(start)+log.skip(start) =~= log);
}

pub(super) proof fn edited_join(left:History,right:History)
    ensures edited(left+right) == (edited(left) || edited(right)),
{
    if edited(left) {
        let i = choose|i:int| 0 <= i < left.len() && replacement(#[trigger] left[i]);
        assert((left+right)[i] == left[i]);
    } else if edited(right) {
        let i = choose|i:int| 0 <= i < right.len() && replacement(#[trigger] right[i]);
        assert((left+right)[left.len()+i] == right[i]);
    } else if edited(left+right) {
        let i = choose|i:int| 0 <= i < (left+right).len() && replacement(#[trigger] (left+right)[i]);
        if i < left.len() { assert((left+right)[i] == left[i]); }
        else { assert((left+right)[i] == right[i-left.len()]); }
    }
}

pub(super) open spec fn owned_stage<F:OpenFile>(at:Address,depth:nat,path:Seq<u8>,words:Words,owner:Arc<F>) -> Registration {
    Registration { address: at, depth, image: Image {
        path, words, slot: owner.slot(), description: owner.description(), bytes: owner.bytes(),
    } }
}

pub(super) open spec fn effects(log: History) -> Trace {
    log.filter(|r:Reply| r.effect() is Some).map_values(|r:Reply| r.effect()->Some_0)
}

pub(super) open spec fn registrations(log: History) -> Registrations {
    log.filter(|r:Reply| r is Stage).map_values(|r:Reply| r->Stage_0).to_set()
}

pub(super) open spec fn encoded_stages(log: History, encodes: spec_fn(Words, Seq<u8>) -> bool) -> bool {
    forall|i:int| 0 <= i < log.len() ==> ((#[trigger] log[i]) matches Reply::Stage(reg) ==> {
        let image = reg.image;
        &&& image.slot >= 3
        &&& crate::staged::names_slot(image.path, image.slot)
        &&& encodes(image.words, image.bytes)
    })
}

pub(super) proof fn append(log:History,reply:Reply)
    ensures effects(log.push(reply)) == match reply.effect() {
        Some(e) => effects(log).push(e), None => effects(log),
    }, registrations(log.push(reply)) == match reply {
        Reply::Stage(r) => registrations(log).insert(r), _ => registrations(log),
    },
{
    log.lemma_filter_push(reply,|r:Reply| r.effect() is Some);
    assert(effects(log.push(reply)) =~= match reply.effect() {
        Some(e) => effects(log).push(e), None => effects(log),
    });
    log.lemma_filter_push(reply,|r:Reply| r is Stage);
    if let Reply::Stage(r) = reply {
        let old = log.filter(|r:Reply| r is Stage).map_values(|r:Reply| r->Stage_0);
        let now = log.push(reply).filter(|r:Reply| r is Stage).map_values(|r:Reply| r->Stage_0);
        assert(now =~= old.push(r));
        broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
        assert(now.to_set() =~= old.to_set().insert(r));
    }
}

pub(super) open spec fn keys(log:History) -> Seq<Key> {
    log.map_values(|r:Reply| r.key())
}

// The argv at an occurrence comes from the caller or that occurrence's read.
pub(super) open spec fn source(log:History,root:Words,at:Address) -> Option<Words> {
    if at.len() == 0 { Some(root) } else {
        match child_input(log,at) { Some(read) => Some(read.prepared), None => None }
    }
}

pub(super) open spec fn original(log:History,root:Words,at:Address,index:int) -> Option<Seq<u8>> {
    match source(log,root,at) {
        Some(words) if 0 <= index < words.len() => Some(words[index]),
        _ => None,
    }
}

pub(super) open spec fn origin(log:History,at:Address) -> Option<Seq<u8>> {
    if at.len() == 0 { None } else { match child_input(log,at) { Some(input) => Some(input.source), None => None } }
}

pub(super) proof fn preserve_source(before:History,after:History,root:Words,at:Address)
    requires super::replay::prefix(before,after), source(before,root,at) is Some,
    ensures source(after,root,at) == source(before,root,at), origin(after,at) == origin(before,at),
{
    if at.len() > 0 { lookup_prefix(before,after,(at,Site::Read)); }
}

pub(super) open spec fn gnu_include(word:Seq<u8>) -> bool { word.len() > 1 && word[0] == b'@' }

// A depth rejection names the field just requested. There was no read.
pub(super) open spec fn pending_include(log:History,root:Words,path:Seq<u8>) -> bool {
    log.len() > 0 && (log.last() matches Reply::Field(at,group,_,Ok(Some(field))) &&
        (original(log,root,at,group) matches Some(raw) && gnu_include(raw) && field.filename(raw.skip(1)) == path))
}

pub(super) open spec fn gnu_reply(log:History,root:Words,reply:Reply) -> bool {
    match reply {
        Reply::Group(at,i,Some((next,prefix,shape))) =>
            original(log,root,at,i) matches Some(raw) && next == i+1 &&
            if gnu_include(raw) { prefix == seq![b'@'] && shape == Shape::Fields(raw.skip(1),None) }
            else { prefix.len() == 0 && shape is Word },
        Reply::Word(at,i,word) => original(log,root,at,i) matches Some(raw) && !gnu_include(raw) && word.word == seq![raw],
        Reply::Field(at,i,cursor,Ok(answer)) =>
            original(log,root,at,i) matches Some(raw) && gnu_include(raw) && {
                let len = raw.len()-1;
                match answer {
                    Some(field) => 0 <= cursor < len && field.span.start == cursor && field.span.end == len
                        && field.next == len && field.decoded is None,
                    None => cursor == len,
                }
            },
        Reply::Read(_,_,Some(read)) => crate::quoting::tujob_gnu::decoded(read.contents,read.decoded) && read.decoded == read.prepared,
        Reply::Encode(_,_,_,path,answer) => answer == Some(path),
        _ => true,
    }
}

pub(super) open spec fn gnu_profile(log:History,root:Words) -> bool {
    forall|i:int| 0 <= i < log.len() ==> gnu_reply(log,root,#[trigger] log[i])
}

pub(super) proof fn checked_append(log:History,root:Words,reply:Reply)
    requires gnu_profile(log,root), gnu_reply(log.push(reply),root,reply),
    ensures gnu_profile(log.push(reply),root),
{
    let updated = log.push(reply);
    assert(super::replay::prefix(log,updated));
    assert forall|i:int| 0 <= i < updated.len() implies gnu_reply(updated,root,#[trigger] updated[i]) by {
        if i < log.len() {
            assert(updated[i] == log[i]);
            assert(gnu_reply(log,root,log[i]));
            match log[i] {
                Reply::Group(at,_,Some(_)) | Reply::Word(at,_,_) | Reply::Field(at,_,_,Ok(_)) =>
                    preserve_source(log,updated,root,at),
                _ => (),
            }
        }
    }
}

// The committed spelling is the group's prefix plus the callback reply.
// Require the matching Group even when the replacement itself is empty.
pub(super) open spec fn admitted_word(log:History,i:int,ordinary:spec_fn(Seq<u8>)->bool) -> bool {
    replacement(log[i]) ==> (super::replay::replacement(log.take(i+1)) matches Some((_,word))
        && !word.contains(0) && ordinary(word))
}

pub(super) open spec fn admissible(log:History,base:int,ordinary:spec_fn(Seq<u8>)->bool) -> bool {
    forall|i:int| 0 <= i && base <= i < log.len() ==> #[trigger] admitted_word(log,i,ordinary)
}

pub(super) proof fn join_admissible(before:History,after:History,base:int,ordinary:spec_fn(Seq<u8>)->bool)
    requires super::replay::prefix(before,after), admissible(before,base,ordinary), admissible(after,before.len() as int,ordinary),
    ensures admissible(after,base,ordinary),
{
    assert forall|i:int| 0 <= i && base <= i < after.len() implies #[trigger] admitted_word(after,i,ordinary) by {
        if i < before.len() {
            assert(admitted_word(before,i,ordinary));
            assert(before.take(i+1) =~= after.take(i+1));
        }
    }
}

pub(super) open spec fn lookup(log:History, key:Key) -> Option<Reply> {
    match keys(log).index_of_first(key) { Some(i) => Some(log[i]), None => None }
}

pub(super) proof fn lookup_observed(log:History,i:int)
    requires 0 <= i < log.len(), keys(log).no_duplicates(),
    ensures lookup(log,log[i].key()) == Some(log[i]),
{
    let all = keys(log);
    let key = log[i].key();
    all.lemma_index_contains(i);
    all.index_of_first_ensures(key);
}

pub(super) proof fn lookup_prefix(before:History,after:History,key:Key)
    requires super::replay::prefix(before,after), lookup(before,key) is Some,
    ensures lookup(after,key) == lookup(before,key),
{
    let a = keys(before);
    let b = keys(after);
    a.index_of_first_ensures(key);
    let i = a.index_of_first(key)->Some_0;
    assert(b[i] == a[i]);
    b.lemma_index_contains(i);
    b.index_of_first_ensures(key);
    let j = b.index_of_first(key)->Some_0;
    assert(j <= i);
    assert(a[j] == b[j]);
    assert(i == j);
}

pub(super) open spec fn subtree(at:Address) -> Region {
    |key:Key| super::replay::prefix(at,key.0)
}

pub(super) open spec fn group_number(site:Site) -> Option<int> {
    match site {
        Site::Group(i) | Site::Word(i) | Site::Field(i,_) | Site::Encode(i,_) => Some(i),
        _ => None,
    }
}

pub(super) open spec fn group_suffix(at:Address,first:int) -> Region {
    |key:Key| (subtree(at))(key) && if key.0.len() > at.len() {
        key.0[at.len() as int].0 >= first
    } else { group_number(key.1) matches Some(i) && i >= first }
}

pub(super) open spec fn field_suffix(at:Address,group:int,first:int) -> Region {
    |key:Key| (subtree(at))(key) && if key.0.len() > at.len() {
        let (i,start) = key.0[at.len() as int];
        i == group && start >= first
    } else {
        match key.1 {
            Site::Field(i,cursor) | Site::Encode(i,cursor) => i == group && cursor >= first,
            _ => false,
        }
    }
}

pub(super) open spec fn fresh(log:History,region:Region) -> bool {
    forall|i:int| 0 <= i < log.len() ==> !region(#[trigger] log[i].key())
}

pub(super) open spec fn grows(before:History,after:History,region:Region) -> bool {
    &&& super::replay::prefix(before,after)
    &&& forall|i:int| before.len() <= i < after.len() ==> region(#[trigger] after[i].key())
}

pub(super) proof fn append_unique(log:History,reply:Reply)
    requires keys(log).no_duplicates(), fresh(log, |key:Key| key == reply.key()),
    ensures keys(log.push(reply)).no_duplicates(),
{
    let next = keys(log.push(reply));
    assert(next =~= keys(log).push(reply.key()));
    assert forall|i:int,j:int| 0 <= i < j < next.len() implies #[trigger] next[i] != #[trigger] next[j] by {
        if j == log.len() { assert(next[i] == log[i].key()); }
    }
}

pub(super) proof fn recorded(a:History,b:History,key:Key,region:Region)
    requires b == a.push(b.last()), b.last().key() == key, region(key), keys(a).no_duplicates(),
        fresh(a,|candidate:Key| candidate == key),
    ensures grows(a,b,region), keys(b).no_duplicates(),
{
    append_unique(a,b.last());
}

pub(super) proof fn widen(a:History,b:History,region:Region,larger:Region)
    requires grows(a,b,region), forall|key:Key| #[trigger] region(key) ==> larger(key),
    ensures grows(a,b,larger),
{}

pub(super) proof fn fresh_subset(log:History,region:Region,smaller:Region)
    requires fresh(log,region), forall|key:Key| #[trigger] smaller(key) ==> region(key),
    ensures fresh(log,smaller),
{}

pub(super) proof fn combine(a:History,b:History,c:History,r:Region)
    requires grows(a,b,r), grows(b,c,r),
    ensures grows(a,c,r),
{
    assert forall|i:int| 0 <= i < a.len() implies #[trigger] c[i] == a[i] by { assert(b[i] == a[i]); }
    assert forall|i:int| a.len() <= i < c.len() implies r(#[trigger] c[i].key()) by {
        if i < b.len() { assert(c[i] == b[i]); }
    }
}

pub(super) proof fn preserve_fresh(a:History,b:History,changed:Region,untouched:Region)
    requires grows(a,b,changed), fresh(a,untouched),
        forall|key:Key| #[trigger] changed(key) ==> !untouched(key),
    ensures fresh(b,untouched),
{
    assert forall|i:int| 0 <= i < b.len() implies !untouched(#[trigger] b[i].key()) by {
        if i < a.len() { assert(b[i] == a[i]); }
    }
}

// Replies at a settled occurrence survive unrelated later effects, including absence.
pub(super) proof fn settles(a:History,b:History,region:Region,key:Key)
    requires grows(a,b,region), !region(key),
    ensures lookup(a,key) == lookup(b,key),
{
    if lookup(a,key) is Some {
        lookup_prefix(a,b,key);
    } else if lookup(b,key) is Some {
        let index = keys(b).index_of_first(key)->Some_0;
        keys(b).index_of_first_ensures(key);
        assert(b[index].key() == key);
        if index < a.len() {
            assert(a[index] == b[index]);
            keys(a).lemma_index_contains(index);
            keys(a).index_of_first_ensures(key);
        } else { assert(region(b[index].key())); }
        assert(false);
    }
}

pub(super) open spec fn child_input(log:History,at:Address) -> Option<load::Input> {
    match lookup(log,(at,Site::Read)) { Some(Reply::Read(_,_,input)) => input, _ => None }
}


}
