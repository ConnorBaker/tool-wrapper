//! Project a completed history of native replies into the recursive denotation.

use super::{bounds::IncludeField, load, model::*, paths};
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

pub(super) open spec fn reply_group(log:History,at:Address,i:int) -> Option<Group> {
    match lookup(log,(at,Site::Group(i))) {
        Some(Reply::Group(_,_,Some((end,prefix,shape)))) => {
            let role = match shape {
                Shape::Word => match lookup(log,(at,Site::Word(i))) {
                    Some(Reply::Word(_,_,word)) => Some(Role::Word(word)),
                    _ => None,
                },
                Shape::Fields(input,separator) => Some(Role::Files(paths::List {
                    input, separator,
                    field: |cursor| match lookup(log,(at,Site::Field(i,cursor))) {
                        Some(Reply::Field(_,_,_,r)) => r, _ => Ok(None),
                    },
                    encode: |start, path| match lookup(log,(at,Site::Encode(i,start))) {
                        Some(Reply::Encode(_,_,_,spelling,r)) if spelling == path => r, _ => None,
                    },
                })),
            };
            match role { Some(role) => Some(Group { end, prefix, role }), None => None }
        },
        _ => None,
    }
}

// These are grammar laws on byte values. They never supply future callback or I/O replies.
pub(super) struct Grammar {
    pub base: spec_fn(Seq<u8>) -> Option<Seq<u8>>,
    pub encodes: spec_fn(Address,Words,Seq<u8>) -> bool,
    pub ordinary: spec_fn(Address,Seq<u8>) -> bool,
}

pub(super) open spec fn plan(log:History,root:Address,argv:Words,replay:bool,g:Grammar) -> Plan {
    Plan { address: root, replay, sources: |at:Address| {
        let input = child_input(log,at);
        Source {
            input,
            argv: if at == root { argv } else { match input { Some(data) => data.prepared, None => Seq::empty() } },
            base: match input { Some(data) => (g.base)(data.source), None => None },
            image: match lookup(log,(at,Site::Stage)) {
                Some(Reply::Stage(r)) => r.image,
                _ => Image { path: Seq::empty(), slot: 0, description: 0, bytes: Seq::empty(), words: Seq::empty() },
            },
            encodes: |words,bytes| (g.encodes)(at,words,bytes),
            ordinary: |word| (g.ordinary)(at,word),
            group: |i| reply_group(log,at,i),
        }
    } }
}

pub(super) proof fn encoded_reply(log:History,group:int,field:int,at:Address,i:int,start:int,path:Seq<u8>,
    input:Seq<u8>,sep:Option<u8>,end:int,prefix:Seq<u8>,expected:Option<Seq<u8>>)
    requires keys(log).no_duplicates(), 0 <= group < log.len(), 0 <= field < log.len(),
        log[group] == Reply::Group(at,i,Some((end,prefix,Shape::Fields(input,sep)))),
        log[field] == Reply::Encode(at,i,start,path,expected),
    ensures reply_group(log,at,i) matches Some(g) && g.role matches Role::Files(list)
        && list.describes(input,sep) && (list.encode)(start,path) == expected
        && forall|other:Seq<u8>| other != path ==> #[trigger] (list.encode)(start,other) is None,
{
    lookup_observed(log,group);
    lookup_observed(log,field);
}

pub(super) proof fn loaded_frame(log:History,source:int,root:Address,argv:Words,replay:bool,grammar:Grammar)
    requires keys(log).no_duplicates(), 0 <= source < log.len(),
        log[source] matches Reply::Read(at,_,Some(_)) && at != root,
    ensures {
        let at = log[source]->Read_0;
        let input = log[source]->Read_2->Some_0;
        let p = plan(log,root,argv,replay,grammar);
        let frame = (p.sources)(at);
        &&& frame.input == Some(input)
        &&& frame.argv == input.prepared
        &&& frame.base == (grammar.base)(input.source)
    },
{
    lookup_observed(log,source);
}

pub(super) proof fn registered_image(log:History,index:int,root:Address,argv:Words,replay:bool,grammar:Grammar)
    requires keys(log).no_duplicates(), 0 <= index < log.len(), log[index] is Stage,
    ensures {
        let registration = log[index]->Stage_0;
        let root_plan = plan(log,root,argv,replay,grammar);
        let child = Plan { address: registration.address, ..root_plan };
        child.registration(registration.depth) == registration
    },
{
    lookup_observed(log,index);
}

}
