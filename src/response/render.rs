//! Denotation of argument edits and staged images from the occurrence history.

use super::{
    bounds::IncludeField,
    model::{Address, Words},
    observations::{self as obs, History, Key, Region, Reply, Shape, Site},
    paths::PathEdit,
};
use crate::byte_edits::splice;
use vstd::prelude::*;

verus! {

pub(super) struct Fields {
    pub text: Seq<u8>,
    pub spliced: bool,
    pub changed: bool,
    pub missed: bool,
    pub field: Option<IncludeField>,
    pub stage: Option<Seq<u8>>,
    pub cursor: int,
    pub complete: bool,
    pub opened: bool,
    pub lawful: bool,
}

impl Fields {
    pub(super) open spec fn initial(input:Seq<u8>) -> Self {
        Self { text: input, spliced: false, changed: false, missed: false, field: None, stage: None,
            cursor: 0, complete: false, opened: false, lawful: true }
    }

    pub(super) open spec fn describes(self,text:Seq<u8>,spliced:bool,changed:bool,missed:bool) -> bool {
        self.text == text && self.spliced == spliced && self.changed == changed && self.missed == missed
    }

    pub(super) open spec fn edit(self) -> PathEdit<Seq<u8>> {
        if self.changed { PathEdit::Stage(self.text) }
        else if self.spliced { PathEdit::Rebase(self.text) }
        else { PathEdit::Keep }
    }

    pub(super) open spec fn transition(self,at:Address,group:int,original:nat,reply:Reply) -> Self {
        match reply {
            Reply::Field(address,i,cursor,Ok(field)) if address == at && i == group && cursor >= 0 =>
                Self { field, stage: None, opened: false, complete: field is None,
                    lawful: self.lawful && !self.complete && cursor == self.cursor && (self.field is None || self.opened)
                        && (field matches Some(f) ==> f.valid(cursor,original)),
                    cursor: match field { Some(value) => value.next as int, None => cursor }, ..self },
            Reply::Read(address,_,answer) if self.field matches Some(field) && address == at.push((group,field.span.start as int)) =>
                Self { opened: answer is Some, lawful: self.lawful && !self.opened, ..self },
            Reply::Stage(item) if self.field matches Some(field) && item.address == at.push((group,field.span.start as int)) =>
                Self { stage: Some(item.image.path), ..self },
            Reply::Encode(address,i,start,path,answer) if self.field is Some && address == at && i == group && self.field->Some_0.span.start == start => {
                let staged = self.stage == Some(path);
                match answer {
                    Some(bytes) => Self { changed: self.changed || staged, spliced: true,
                        text: splice(original,self.text,start,self.field->Some_0.span.end as int,bytes), ..self },
                    None => Self { missed: self.missed || !staged, ..self },
                }
            },
            _ => self,
        }
    }
}

pub(super) open spec fn fields(log:History,at:Address,group:int,input:Seq<u8>) -> Fields {
    log.fold_left(Fields::initial(input), |state:Fields,reply:Reply| state.transition(at,group,input.len(),reply))
}

pub(super) proof fn append(log:History,at:Address,group:int,input:Seq<u8>,reply:Reply)
    ensures fields(log.push(reply),at,group,input) == fields(log,at,group,input).transition(at,group,input.len(),reply),
{
    let next = log.push(reply);
    next.lemma_fold_left_split(Fields::initial(input),|state:Fields,r:Reply| state.transition(at,group,input.len(),r),log.len() as int);
    assert(next.take(log.len() as int) =~= log);
    assert(next.skip(log.len() as int) =~= seq![reply]);
}

pub(super) proof fn elsewhere(log:History,completed:History,at:Address,group:int,input:Seq<u8>,source:Address)
    requires super::observations::grows(log,completed,super::observations::group_suffix(source,0)),
        source.len() == at.len()+1, super::replay::prefix(at,source), source[at.len() as int].0 == group,
        fields(log,at,group,input).field matches Some(field) && source == at.push((group,field.span.start as int)),
    ensures fields(completed,at,group,input) == fields(log,at,group,input),
    decreases completed.len() - log.len(),
{
    if completed.len() == log.len() { assert(completed =~= log); }
    else {
        let earlier = completed.drop_last();
        assert(earlier.push(completed.last()) =~= completed);
        assert(super::observations::grows(log,earlier,super::observations::group_suffix(source,0))) by {
            assert forall|i:int| log.len() <= i < earlier.len() implies
                (super::observations::group_suffix(source,0))(#[trigger] earlier[i].key()) by {
                assert(completed[i] == earlier[i]);
            }
        }
        elsewhere(log,earlier,at,group,input,source);
        append(earlier,at,group,input,completed.last());
        let r = completed.last();
        assert((super::observations::group_suffix(source,0))(r.key()));
        assert(r.key().0 != at);
        if r is Stage { assert(r.key().0 != source); }
    }
}

pub(super) proof fn untouched(log:History,at:Address,group:int,input:Seq<u8>)
    requires super::observations::fresh(log,super::observations::field_suffix(at,group,0)),
    ensures fields(log,at,group,input) == Fields::initial(input),
    decreases log.len(),
{
    if log.len() > 0 {
        let before = log.drop_last();
        assert(before.push(log.last()) =~= log);
        assert(super::observations::fresh(before,super::observations::field_suffix(at,group,0))) by {
            assert forall|i:int| 0 <= i < before.len() implies
                !(super::observations::field_suffix(at,group,0))(#[trigger] before[i].key()) by { assert(before[i] == log[i]); }
        }
        untouched(before,at,group,input);
        let reply = log.last();
        append(before,at,group,input,reply);
        // Executable field cursors have type usize, hence the first included
        // cursor is zero. Replies with unrepresentable keys have no meaning.
        assert(!(super::observations::field_suffix(at,group,0))(reply.key()));
    }
}

pub(super) proof fn fields_from_slice(log:History,start:int,end:int,at:Address,index:int,input:Seq<u8>)
    requires 0 <= start <= end <= log.len(),
        obs::fresh(log.take(start),obs::field_suffix(at,index,0)),
        obs::fresh(log.skip(end),obs::field_suffix(at,index,0)),
    ensures fields(log,at,index,input) == fields(log.subrange(start,end),at,index,input),
{
    let before = log.take(start);
    let prefix = log.take(end);
    let lane = obs::field_suffix(at,index,0);
    let other = |key:Key| !lane(key);
    assert(obs::grows(prefix,log,other)) by {
        assert forall|i:int| end <= i < log.len() implies other(#[trigger] log[i].key()) by {
            assert(log.skip(end)[i-end] == log[i]);
        }
    }
    outside(prefix,log,at,index,input,other);
    untouched(before,at,index,input);
    prefix.lemma_fold_left_split(Fields::initial(input),
        |state:Fields,reply:Reply| state.transition(at,index,input.len(),reply),start);
    assert(prefix.take(start) =~= before);
    assert(prefix.skip(start) =~= log.subrange(start,end));
}

pub(super) proof fn outside(log:History,completed:History,at:Address,group:int,input:Seq<u8>,region:Region)
    requires obs::grows(log,completed,region),
        forall|key:Key| #[trigger] region(key) ==> !(obs::field_suffix(at,group,0))(key),
    ensures fields(completed,at,group,input) == fields(log,at,group,input),
    decreases completed.len() - log.len(),
{
    if completed.len() == log.len() { assert(completed =~= log); }
    else {
        let earlier = completed.drop_last();
        assert(earlier.push(completed.last()) =~= completed);
        assert(obs::grows(log,earlier,region)) by {
            assert forall|i:int| log.len() <= i < earlier.len() implies region(#[trigger] earlier[i].key()) by {
                assert(completed[i] == earlier[i]);
            }
        }
        outside(log,earlier,at,group,input,region);
        append(earlier,at,group,input,completed.last());
        let r = completed.last();
        assert(region(r.key()));
        assert(!(obs::field_suffix(at,group,0))(r.key()));
    }
}

pub(super) struct Change {
    pub start: int,
    pub end: int,
    pub complete: bool,
    pub replacement: Option<Seq<u8>>,
    pub changed: bool,
    pub missed: bool,
}

pub(super) open spec fn selection(log:History,at:Address,index:int,end:int,prefix:Seq<u8>,shape:Shape) -> Change {
    let (replacement,changed,missed,complete) = match shape {
        Shape::Word => {
            match obs::lookup(log,(at,Site::Word(index))) {
                Some(Reply::Word(_,_,word)) => (word.replacement, word.replacement is Some, false, true),
                _ => (None,false,false,false),
            }
        },
        Shape::Fields(input,_) => {
            let rendered = fields(log,at,index,input);
            (match rendered.edit() { PathEdit::Keep => None, PathEdit::Rebase(bytes) | PathEdit::Stage(bytes) => Some(bytes) },
                rendered.changed,rendered.missed,rendered.complete && rendered.lawful)
        },
    };
    Change { start: index, end, changed, missed, complete, replacement: match replacement { Some(bytes) => Some(prefix+bytes), None => None } }
}

pub(super) struct Arguments {
    pub next: int,
    pub lawful: bool,
    pub words: Words,
    pub changed: bool,
    pub missed: bool,
}

impl Arguments {
    pub(super) open spec fn initial(words:Words) -> Self { Self { next: 0, lawful: true, words, changed: false, missed: false } }

    pub(super) open spec fn apply(self,head:Change) -> Self {
        Self {
            next: head.end,
            lawful: self.lawful && head.complete && head.start == self.next && head.start < head.end <= self.words.len(),
            words: match head.replacement { Some(bytes) => self.words.update(head.end-1,bytes), None => self.words },
            changed: self.changed || head.changed,
            missed: self.missed || head.missed,
        }
    }
}

pub(super) open spec fn chosen_group(reply: Reply, at: Address) -> bool {
    reply matches Reply::Group(address,index,Some(_)) && address == at && index >= 0
}

pub(super) open spec fn groups(log:History,at:Address) -> History {
    log.filter(|reply:Reply| chosen_group(reply,at))
}

pub(super) proof fn append_group(log:History,reply:Reply,at:Address)
    ensures groups(log.push(reply),at) == if chosen_group(reply,at) {
        groups(log,at).push(reply)
    } else { groups(log,at) },
{
    log.lemma_filter_push(reply,|r:Reply| chosen_group(r,at));
}

pub(super) proof fn other_groups(a:History,b:History,at:Address,region:Region)
    requires obs::grows(a,b,region),
        forall|key:Key| #[trigger] region(key) ==> match key.1 { Site::Group(i) => key.0 != at || i < 0, _ => true },
    ensures groups(b,at) == groups(a,at),
    decreases b.len()-a.len(),
{
    if a.len() == b.len() { assert(a =~= b); }
    else {
        let before = b.drop_last();
        assert(before.push(b.last()) =~= b);
        assert(obs::grows(a,before,region)) by {
            assert forall|i:int| a.len() <= i < before.len() implies region(#[trigger] before[i].key()) by {
                assert(before[i] == b[i]);
            }
        }
        other_groups(a,before,at,region);
        append_group(before,b.last(),at);
        assert(region(b.last().key()));
    }
}

pub(super) open spec fn changes(log:History,at:Address) -> Seq<Change> {
    groups(log,at).map_values(|reply:Reply| {
        let (end,prefix,shape) = reply->Group_2->Some_0;
        selection(log,at,reply->Group_1,end,prefix,shape)
    })
}

pub(super) open spec fn arguments(log:History,at:Address,original:Words) -> Arguments {
    changes(log,at).fold_left(Arguments::initial(original),|before:Arguments,head:Change| before.apply(head))
}

pub(super) proof fn initial_groups(log:History,at:Address,original:Words)
    requires obs::fresh(log,obs::group_suffix(at,0)),
    ensures arguments(log,at,original) == Arguments::initial(original),
{
    let local = groups(log,at);
    if local.len() > 0 {
        log.lemma_filter_pred(|reply:Reply| chosen_group(reply,at),0);
        assert(local.contains(local[0]));
        log.lemma_filter_contains_rev(|reply:Reply| chosen_group(reply,at),local[0]);
        let i = choose|i:int| 0 <= i < log.len() && log[i] == local[0];
        assert((obs::group_suffix(at,0))(log[i].key()));
        assert(false);
    }
}

pub(super) proof fn selection_stable(log:History,after:History,at:Address,index:int,end:int,prefix:Seq<u8>,shape:Shape,future:Region)
    requires obs::grows(log,after,future),
        !future((at,Site::Word(index))),
        forall|key:Key| #[trigger] future(key) ==> !(obs::field_suffix(at,index,0))(key),
    ensures selection(log,at,index,end,prefix,shape) == selection(after,at,index,end,prefix,shape),
{
    match shape {
        Shape::Word => obs::settles(log,after,future,(at,Site::Word(index))),
        Shape::Fields(input,_) => outside(log,after,at,index,input,future),
    }
}

pub(super) proof fn completed_group(log:History,after:History,at:Address,index:int,original:Words,entry:Reply)
    requires entry matches Reply::Group(address,i,Some(_)) && address == at && i == index,
        groups(after,at) == groups(log,at).push(entry),
        obs::fresh(log,obs::group_suffix(at,index)),
        obs::grows(log,after,obs::group_suffix(at,index)),
    ensures {
        let (end,prefix,shape) = entry->Group_2->Some_0;
        arguments(after,at,original) == arguments(log,at,original).apply(selection(after,at,index,end,prefix,shape))
    },
{
    let old = groups(log,at);
    let projected = changes(after,at);
    let final_group = entry->Group_2->Some_0;
    assert forall|n:int| 0 <= n < old.len() implies #[trigger] changes(log,at)[n] == projected[n] by {
        let reply = old[n];
        log.lemma_filter_pred(|reply:Reply| chosen_group(reply,at),n);
        assert(old.contains(reply));
        log.lemma_filter_contains_rev(|entry:Reply| chosen_group(entry,at),reply);
        let prior = choose|q:int| 0 <= q < log.len() && log[q] == reply;
        assert(!(obs::group_suffix(at,index))(log[prior].key()));
        let i = reply->Group_1;
        assert(i < index);
        let (end,prefix,shape) = reply->Group_2->Some_0;
        selection_stable(log,after,at,i,end,prefix,shape,obs::group_suffix(at,index));
    }
    let item = selection(after,at,index,final_group.0,final_group.1,final_group.2);
    assert(projected.take(old.len() as int) =~= changes(log,at));
    assert(projected.skip(old.len() as int) =~= seq![item]);
    projected.lemma_fold_left_split(Arguments::initial(original),|before:Arguments,head:Change| before.apply(head),old.len() as int);
}

pub(super) proof fn arguments_outside(log:History,after:History,at:Address,words:Words,region:Region)
    requires obs::grows(log,after,region),
        forall|key:Key| #[trigger] region(key) ==> !(obs::group_suffix(at,0))(key),
    ensures arguments(log,at,words) == arguments(after,at,words),
{
    assert forall|key:Key| #[trigger] region(key) implies match key.1 {
        Site::Group(i) => key.0 != at || i < 0, _ => true,
    } by {
        if let Site::Group(i) = key.1 {
            if key.0 == at && i >= 0 { assert((obs::group_suffix(at,0))(key)); }
        }
    }
    other_groups(log,after,at,region);
    assert(changes(log,at) =~= changes(after,at)) by {
        assert forall|n:int| 0 <= n < groups(log,at).len() implies #[trigger] changes(log,at)[n] == changes(after,at)[n] by {
            let reply = groups(log,at)[n];
            log.lemma_filter_pred(|reply:Reply| chosen_group(reply,at),n);
            let (end,prefix,shape) = reply->Group_2->Some_0;
            selection_stable(log,after,at,reply->Group_1,end,prefix,shape,region);
        }
    }
}

pub(super) proof fn stable_arguments(log:History,after:History,at:Address,words:Words,region:Region)
    requires obs::grows(log,after,region),
        forall|key:Key| #[trigger] region(key) ==> key.0 == at && (key.1 is Read || key.1 is Stage),
    ensures arguments(log,at,words) == arguments(after,at,words),
{
    assert forall|key:Key| #[trigger] region(key) implies !(obs::group_suffix(at,0))(key) by {};
    arguments_outside(log,after,at,words,region);
}

// Each complete group can change only its final word. Edits at later groups
// preserve selected slots and leave the original bytes beyond the cursor.
proof fn at_slot(changes:Seq<Change>,original:Words,pos:int,selected:Option<int>)
    requires
        0 <= pos < original.len(),
        changes.fold_left(Arguments::initial(original),|a:Arguments,c:Change| a.apply(c)).lawful,
        if let Some(i) = selected { 0 <= i < changes.len() && changes[i].end == pos+1 }
            else { changes.fold_left(Arguments::initial(original),|a:Arguments,c:Change| a.apply(c)).next <= pos },
    ensures {
        let args = changes.fold_left(Arguments::initial(original),|a:Arguments,c:Change| a.apply(c));
        &&& args.words.len() == original.len()
        &&& args.words[pos] == match selected { Some(i) => changes[i].replacement.unwrap_or(original[pos]), None => original[pos] }
        &&& (selected is Some ==> pos < args.next)
    },
    decreases changes.len(),
{
    if changes.len() == 0 {
        assert(changes.fold_left(Arguments::initial(original),|a:Arguments,c:Change| a.apply(c)) == Arguments::initial(original));
    } else {
        let before = changes.drop_last();
        let next = before.fold_left(Arguments::initial(original),|a:Arguments,c:Change| a.apply(c));
        let last = changes.last();
        let index = (changes.len()-1) as int;
        changes.lemma_fold_left_split(Arguments::initial(original),|a:Arguments,c:Change| a.apply(c),index);
        assert(changes.skip(index) =~= seq![last]);
        assert(changes.take(index) =~= before);
        assert(changes.fold_left(Arguments::initial(original),|a:Arguments,c:Change| a.apply(c)) == next.apply(last));
        if selected == Some(index) {
            assert(next.next < last.end);
            at_slot(before,original,pos,None);
        } else {
            if let Some(i) = selected {
                assert(before[i] == changes[i]);
            }
            at_slot(before,original,pos,selected);
            assert(pos != last.end-1);
        }
    }
}

proof fn fold_width(items:Seq<Change>,original:Words)
    requires items.fold_left(Arguments::initial(original),|a:Arguments,c:Change| a.apply(c)).lawful,
    ensures items.fold_left(Arguments::initial(original),|a:Arguments,c:Change| a.apply(c)).words.len() == original.len(),
    decreases items.len(),
{
    if items.len() > 0 {
        items.lemma_fold_left_split(Arguments::initial(original),|a:Arguments,c:Change| a.apply(c),items.len()-1);
        assert(items.take(items.len()-1) =~= items.drop_last());
        assert(items.skip(items.len()-1) =~= seq![items.last()]);
        fold_width(items.drop_last(),original);
    }
}

// A custom Syntax can inspect every remaining word, including lookahead.
pub(super) proof fn unchanged_tail(log:History,at:Address,original:Words,index:int)
    requires arguments(log,at,original).lawful, 0 <= arguments(log,at,original).next <= index < original.len(),
    ensures arguments(log,at,original).words.skip(index) == original.skip(index),
        arguments(log,at,original).words[index] == original[index],
{
    let now = arguments(log,at,original).words;
    arguments_length(log,at,original);
    assert(now.skip(index) =~= original.skip(index)) by {
        assert forall|i:int| 0 <= i < original.len()-index implies
            #[trigger] now.skip(index)[i] == original.skip(index)[i] by {
            at_slot(changes(log,at),original,index+i,None);
        }
    }
    assert(now.skip(index)[0] == original.skip(index)[0]);
}

pub(super) proof fn arguments_length(log:History,at:Address,original:Words)
    requires arguments(log,at,original).lawful,
    ensures arguments(log,at,original).words.len() == original.len(),
{
    fold_width(changes(log,at),original);
}

pub(super) proof fn selected_word(log:History,at:Address,original:Words,reply:Reply)
    requires chosen_group(reply,at), log.contains(reply), arguments(log,at,original).lawful,
        0 < reply->Group_2->Some_0.0 <= original.len(),
    ensures {
        let (end,prefix,shape) = reply->Group_2->Some_0;
        let selected = selection(log,at,reply->Group_1,end,prefix,shape);
        arguments(log,at,original).words[end-1] == selected.replacement.unwrap_or(original[end-1])
        && arguments(log,at,original).words.len() == original.len()
    },
{
    let observed = choose|i:int| 0 <= i < log.len() && log[i] == reply;
    log.lemma_filter_contains(|r:Reply| chosen_group(r,at),observed);
    let index = choose|i:int| 0 <= i < groups(log,at).len() && groups(log,at)[i] == reply;
    let end = reply->Group_2->Some_0.0;
    at_slot(changes(log,at),original,end-1,Some(index));
}

// A published child uses the fully traversed argument array from its own
// regular-file read. The prefix ends before the stage itself or a sibling.
pub(super) open spec fn complete(log:History,at:Address,original:Words) -> bool {
    let argv = arguments(log,at,original);
    argv.lawful && argv.next == original.len() && (!argv.changed || !argv.missed)
}

pub(super) open spec fn stage_image(log:History,i:int,encodes:spec_fn(Words,Seq<u8>)->bool) -> bool {
    let prefix = log.take(i);
    let item = log[i]->Stage_0;
    let image = item.image;
    &&& obs::child_input(prefix,item.address) matches Some(input) && {
        let rendered = arguments(prefix,item.address,input.prepared);
        complete(prefix,item.address,input.prepared) && rendered.changed && rendered.words == image.words
    }
    &&& image.slot >= 3 && crate::staged::names_slot(image.path,image.slot)
    &&& encodes(image.words,image.bytes)
}

pub(super) open spec fn staged_since(before:History,after:History,encodes:spec_fn(Words,Seq<u8>)->bool) -> bool {
    forall|i:int| before.len() <= i < after.len() && after[i] is Stage ==> #[trigger] stage_image(after,i,encodes)
}

pub(super) proof fn stage_prefix(before:History,after:History,i:int,encodes:spec_fn(Words,Seq<u8>)->bool)
    requires super::replay::prefix(before,after), 0 <= i < before.len(),
    ensures stage_image(before,i,encodes) == stage_image(after,i,encodes),
{
    assert(before.take(i) =~= after.take(i));
}

pub(super) proof fn join_stages(a:History,b:History,c:History,encodes:spec_fn(Words,Seq<u8>)->bool)
    requires super::replay::prefix(b,c), staged_since(a,b,encodes), staged_since(b,c,encodes),
    ensures staged_since(a,c,encodes),
{
    assert forall|i:int| a.len() <= i < c.len() && c[i] is Stage implies #[trigger] stage_image(c,i,encodes) by {
        if i < b.len() { stage_prefix(b,c,i,encodes); }
    }
}

pub(super) proof fn no_stage(log:History,after:History,encodes:spec_fn(Words,Seq<u8>)->bool)
    requires after == log.push(after.last()), !(after.last() is Stage),
    ensures staged_since(log,after,encodes),
{}

}
