//! Ordered observations from response traversal, including its last incomplete occurrence.

use super::{
    model::Address,
    observations::{self as obs, History, Key, Reply, Shape},
};
use vstd::prelude::*;

verus! {

pub(super) enum ArgEnd { At(int), Cut }
pub(super) enum ListEnd { At(int), Done, Cut }

pub(super) struct Frame {
    pub(super) groups: Seq<Group>,
    pub(super) cut: Option<Group>,
}
pub(super) enum Group {
    Rejected(Reply),
    Word(Reply, Option<Reply>),
    Paths(Reply, Fields),
}
pub(super) struct Fields {
    pub(super) items: Seq<Field>,
    pub(super) tail: FieldTail,
}
pub(super) enum FieldTail {
    Pending,
    Scan(Reply),
    Cut(Field),
}
pub(super) struct Field {
    pub(super) scan: Reply,
    pub(super) child: Child,
    pub(super) encoded: Option<Reply>,
}
pub(super) enum Child {
    Unentered,
    Refused(Reply),
    Loaded(Reply, Box<Frame>, Option<Reply>),
}

#[verifier::opaque]
pub(super) open spec fn frame_trace(frame: Frame) -> History
    decreases frame,
{
    groups_trace(frame.groups) + match frame.cut {
        Some(group) => group_trace(group),
        None => Seq::empty(),
    }
}

pub(super) open spec fn group_trace(group: Group) -> History
    decreases group,
{
    match group {
        Group::Rejected(header) => seq![header],
        Group::Word(header, word) => seq![header] + optional_reply(word),
        Group::Paths(header, fields) => seq![header] + fields_trace(fields),
    }
}

pub(super) open spec fn fields_trace(fields: Fields) -> History
    decreases fields,
{
    field_items_trace(fields.items) + match fields.tail {
        FieldTail::Pending => Seq::empty(),
        FieldTail::Scan(scan) => seq![scan],
        FieldTail::Cut(field) => field_trace(field),
    }
}

pub(super) open spec fn field_trace(field: Field) -> History
    decreases field,
{
    seq![field.scan] + child_trace(field.child) + optional_reply(field.encoded)
}

pub(super) open spec fn child_trace(child: Child) -> History
    decreases child,
{
    match child {
        Child::Unentered => Seq::empty(),
        Child::Refused(read) => seq![read],
        Child::Loaded(read, frame, stage) => seq![read] + frame_trace(*frame) + optional_reply(stage),
    }
}

pub(super) open spec fn optional_reply(answer: Option<Reply>) -> History {
    match answer {
        Some(reply) => seq![reply],
        None => Seq::empty(),
    }
}

pub(super) open spec fn groups_trace(groups: Seq<Group>) -> History
    decreases groups, 1int,
{
    groups_pieces(groups).flatten()
}

pub(super) open spec fn groups_pieces(groups: Seq<Group>) -> Seq<History>
    decreases groups, 0int,
{
    Seq::new(groups.len(), |i: int| if 0 <= i < groups.len() { group_trace(groups[i]) } else { Seq::empty() })
}

pub(super) proof fn groups_trace_push(groups: Seq<Group>, group: Group)
    ensures groups_trace(groups.push(group)) == groups_trace(groups) + group_trace(group),
{
    assert(groups_pieces(groups.push(group)) =~= groups_pieces(groups).push(group_trace(group)));
    groups_pieces(groups).lemma_flatten_push(group_trace(group));
}

pub(super) proof fn groups_trace_first(groups: Seq<Group>)
    requires groups.len() > 0,
    ensures groups_trace(groups) == group_trace(groups[0]) + groups_trace(groups.skip(1)),
{
    assert(groups_pieces(groups).drop_first() =~= groups_pieces(groups.skip(1)));
}

pub(super) open spec fn field_items_trace(items: Seq<Field>) -> History
    decreases items, 1int,
{
    field_items_pieces(items).flatten()
}

pub(super) open spec fn field_items_pieces(items: Seq<Field>) -> Seq<History>
    decreases items, 0int,
{
    Seq::new(items.len(), |i: int| if 0 <= i < items.len() { field_trace(items[i]) } else { Seq::empty() })
}

pub(super) proof fn field_items_trace_push(items: Seq<Field>, field: Field)
    ensures field_items_trace(items.push(field)) == field_items_trace(items) + field_trace(field),
{
    assert(field_items_pieces(items.push(field)) =~= field_items_pieces(items).push(field_trace(field)));
    field_items_pieces(items).lemma_flatten_push(field_trace(field));
}

pub(super) proof fn field_items_trace_first(items: Seq<Field>)
    requires items.len() > 0,
    ensures field_items_trace(items) == field_trace(items[0]) + field_items_trace(items.skip(1)),
{
    assert(field_items_pieces(items).drop_first() =~= field_items_pieces(items.skip(1)));
}

pub(super) open spec fn empty_frame() -> Frame {
    Frame { groups: Seq::empty(), cut: None }
}

pub(super) open spec fn empty_fields() -> Fields {
    Fields { items: Seq::empty(), tail: FieldTail::Pending }
}

pub(super) open spec fn group_entry(group: Group) -> Reply {
    match group {
        Group::Rejected(reply) | Group::Word(reply, _) | Group::Paths(reply, _) => reply,
    }
}

pub(super) open spec fn group_next(group: Group) -> int {
    group_entry(group)->Group_2->Some_0.0
}

pub(super) open spec fn field_next(field: Field) -> int {
    field.scan->Field_3->Ok_0->Some_0.next as int
}

pub(super) open spec fn group_index(groups: Seq<Group>, first: int, i: int) -> int {
    if i == 0 { first } else { group_next(groups[i - 1]) }
}

pub(super) open spec fn field_cursor(items: Seq<Field>, first: int, i: int) -> int {
    if i == 0 { first } else { field_next(items[i - 1]) }
}

#[verifier::opaque]
pub(super) open spec fn frame_valid(
    frame: Frame, at: Address, width: nat, depth: nat, cwd: bool, replaying: bool, first: int, end: ArgEnd,
) -> bool
    decreases frame,
{
    let groups = frame.groups;
    let next = group_index(groups, first, groups.len() as int);
    &&& forall|i: int| 0 <= i < groups.len() ==>
        group_valid(#[trigger] groups[i], at, width, depth, cwd, replaying, group_index(groups, first, i), true)
    &&& match frame.cut {
        None => end is Cut || end == ArgEnd::At(next),
        Some(group) => end is Cut && group_valid(group, at, width, depth, cwd, replaying, next, false),
    }
}

#[verifier::opaque]
pub(super) open spec fn fields_within(fields:Fields,at:Address,index:int) -> bool {
    forall|reply:Reply| #[trigger] fields_trace(fields).contains(reply) ==>
        (obs::field_suffix(at,index,0))(reply.key())
}

pub(super) open spec fn group_valid(
    group: Group, at: Address, width: nat, depth: nat, cwd: bool, replaying: bool, i: int, complete: bool,
) -> bool
    decreases group,
{
    let entry = group_entry(group);
    &&& 0 <= i < width
    &&& entry is Group && entry->Group_0 == at && entry->Group_1 == i
    &&& match (group,entry->Group_2) {
        (Group::Rejected(_),None) => !complete,
        (Group::Word(_,word),Some((next,_,Shape::Word))) => i < next <= width && match word {
            None => !complete,
            Some(reply) => reply matches Reply::Word(address,index,_) && address == at && index == i,
        },
        (Group::Paths(_,fields),Some((next,_,Shape::Fields(operand,_)))) => i < next <= width
            && fields_valid(fields,at,depth,cwd,replaying,i,operand,0,if complete { ListEnd::Done } else { ListEnd::Cut })
            && fields_within(fields,at,i),
        _ => false,
    }
}

pub(super) proof fn valid_path_group(
    entry: Reply, fields: Fields, at: Address, width: nat, depth: nat, cwd: bool, replaying: bool, index: int, complete: bool,
    before: History, after: History,
)
    requires 0 <= index < width,
        entry matches Reply::Group(address, group, Some((next, _, Shape::Fields(operand, _))))
            && address == at && group == index && index < next <= width
            && fields_valid(fields,at,depth,cwd,replaying,index,operand,0,if complete { ListEnd::Done } else { ListEnd::Cut }),
        obs::grows(before,after,obs::field_suffix(at,index,0)),
        fields_trace(fields) == after.skip(before.len() as int),
    ensures group_valid(Group::Paths(entry,fields),at,width,depth,cwd,replaying,index,complete),
{
    reveal(group_valid);
    reveal(fields_valid);
    let selection = entry->Group_2->Some_0;
    let operand = selection.2->Fields_0;
    let end = if complete { ListEnd::Done } else { ListEnd::Cut };
    assert(fields_valid(fields,at,depth,cwd,replaying,index,operand,0,end));
    assert(fields_within(fields,at,index)) by {
        reveal(fields_within);
        let suffix = fields_trace(fields);
        assert forall|reply:Reply| #[trigger] suffix.contains(reply) implies
            (obs::field_suffix(at,index,0))(reply.key()) by {
            let i = choose|i:int| 0 <= i < suffix.len() && suffix[i] == reply;
            assert(after[before.len()+i] == reply);
        }
    }
}

#[verifier::opaque]
pub(super) open spec fn fields_valid(
    fields: Fields, at: Address, depth: nat, cwd: bool, replaying: bool, group: int, operand: Seq<u8>, first: int, end: ListEnd,
) -> bool
    decreases fields,
{
    let items = fields.items;
    let next = field_cursor(items, first, items.len() as int);
    &&& forall|i: int| 0 <= i < items.len() ==>
        field_valid(#[trigger] items[i], at, depth, cwd, replaying, group, operand, field_cursor(items, first, i), true)
    &&& match fields.tail {
        FieldTail::Pending => end is Cut || end == ListEnd::At(next),
        FieldTail::Scan(reply) => reply matches Reply::Field(address, index, cursor, result)
            && address == at && index == group && cursor == next && 0 <= cursor <= operand.len()
            && match result {
                Ok(None) => end is Done || end is Cut,
                Ok(Some(field)) => end is Cut && !field.valid(cursor, operand.len()),
                Err(_) => end is Cut,
            },
        FieldTail::Cut(field) => end is Cut && field_valid(field, at, depth, cwd, replaying, group, operand, next, false),
    }
}

pub(super) open spec fn field_valid(
    field: Field, at: Address, depth: nat, cwd: bool, replaying: bool, group: int, operand: Seq<u8>, cursor: int, complete: bool,
) -> bool
    decreases field,
{
    &&& 0 <= cursor <= operand.len()
    &&& field.scan matches Reply::Field(address, index, scanned, Ok(Some(bounds)))
        && address == at && index == group && scanned == cursor && bounds.valid(cursor, operand.len()) && {
        let start = bounds.span.start as int;
        let child = at.push((group, start));
        let spelling = bounds.filename(operand);
        let edited = obs::edited(child_trace(field.child));
        match field.encoded {
            None => child_valid(field.child, child, depth, cwd, replaying, spelling, complete)
                && (complete && replaying ==> !edited),
            Some(reply) => reply matches Reply::Encode(address, index, offset, path, value)
                && address == at && index == group && offset == start
                && child_valid(field.child, child, depth, cwd, replaying, spelling, true)
                && (cwd && replaying ==> edited)
                && (replaying && edited ==> (
                    field.child matches Child::Loaded(_, _, Some(Reply::Stage(reg)))
                    && reg.image.path == path && (complete ==> value is Some)
                )),
        }
    }
}

#[verifier::opaque]
pub(super) open spec fn child_valid(
    child: Child, at: Address, depth: nat, cwd: bool, replaying: bool, spelling: Seq<u8>, complete: bool,
) -> bool
    decreases child,
{
    match child {
        Child::Unentered => !complete,
        Child::Refused(read) => read matches Reply::Read(address, path, None)
            && address == at && depth > 0 && (cwd ==> path == spelling) && !complete,
        Child::Loaded(read, frame, stage) => read matches Reply::Read(address, path, Some(input))
            && address == at && depth > 0 && (cwd ==> path == spelling)
            && match stage {
                Some(Reply::Stage(reg)) => reg.address == at
                    && super::replay::changed_child(read,*frame,at,input.source,reg.image.words),
                Some(Reply::FailedStage(place)) => place == at && !complete
                    && super::replay::changed_child(read,*frame,at,input.source,
                        super::render::frame(*frame,input.prepared).words),
                Some(_) => false,
                None => true,
            }
            && (complete && replaying ==> (stage is Some) == obs::edited(frame_trace(*frame)))
            && frame_valid(*frame, at, input.prepared.len(), (depth - 1) as nat, cwd, replaying, 0,
                if stage is Some || complete { ArgEnd::At(input.prepared.len() as int) } else { ArgEnd::Cut }),
    }
}

pub(super) proof fn frame_tail(
    frame: Frame, at: Address, width: nat, depth: nat, cwd: bool, replaying: bool, first: int, end: ArgEnd,
)
    requires frame.groups.len() > 0, frame_valid(frame, at, width, depth, cwd, replaying, first, end),
    ensures group_valid(frame.groups[0], at, width, depth, cwd, replaying, first, true),
        first < group_next(frame.groups[0]),
        frame_valid(Frame { groups: frame.groups.skip(1), cut: frame.cut },
            at, width, depth, cwd, replaying, group_next(frame.groups[0]), end),
{
    reveal(frame_valid);
    let tail = frame.groups.skip(1);
    let next = group_next(frame.groups[0]);
    assert(group_valid(frame.groups[0], at, width, depth, cwd, replaying, first, true));
    assert forall|i: int| 0 <= i < tail.len() implies
        group_valid(#[trigger] tail[i], at, width, depth, cwd, replaying, group_index(tail, next, i), true) by {
        assert(tail[i] == frame.groups[i + 1]);
        assert(group_index(tail, next, i) == group_index(frame.groups, first, i + 1));
    }
    assert(group_index(tail, next, tail.len() as int) == group_index(frame.groups, first, frame.groups.len() as int));
}

pub(super) open spec fn frame_record(prior: Frame, item: Group, complete: bool) -> Frame {
    if complete { Frame { groups: prior.groups.push(item), cut: None } }
    else { Frame { groups: prior.groups, cut: Some(item) } }
}

pub(super) proof fn frame_append(
    prior: Frame, item: Group, at: Address, width: nat, depth: nat, cwd: bool, replaying: bool, first: int, index: int, complete: bool,
)
    requires frame_valid(prior, at, width, depth, cwd, replaying, first, ArgEnd::At(index)),
        group_valid(item, at, width, depth, cwd, replaying, index, complete),
    ensures frame_trace(frame_record(prior,item,complete)) == frame_trace(prior) + group_trace(item),
        frame_valid(frame_record(prior,item,complete), at, width, depth, cwd, replaying, first,
            if complete { ArgEnd::At(group_next(item)) } else { ArgEnd::Cut }),
{
    reveal(frame_valid);
    assert(prior.cut is None);
    assert(frame_trace(frame_record(prior,item,complete)) == frame_trace(prior) + group_trace(item)) by {
        reveal(frame_trace);
        if complete { groups_trace_push(prior.groups,item); }
    }
    if complete {
        let groups = prior.groups.push(item);
        assert forall|i: int| 0 <= i < groups.len() implies
            group_valid(#[trigger] groups[i], at, width, depth, cwd, replaying, group_index(groups, first, i), true) by {
            if i < prior.groups.len() {
                assert(groups[i] == prior.groups[i]);
                assert(group_valid(prior.groups[i], at, width, depth, cwd, replaying, group_index(prior.groups, first, i), true));
            } else {
                assert(groups[i] == item);
                assert(group_index(groups, first, i) == index);
            }
        }
        assert(group_index(groups,first,groups.len() as int) == group_next(item));
    }
}

proof fn earlier_group(at: Address, first:int, next:int, key:Key)
    requires first <= next, (obs::group_suffix(at,next))(key),
    ensures (obs::group_suffix(at,first))(key),
{}

proof fn frame_cut_valid(
    frame:Frame,at:Address,width:nat,depth:nat,cwd:bool,replaying:bool,first:int,end:ArgEnd,
)
    requires frame.groups.len()==0, frame.cut is Some,
        frame_valid(frame,at,width,depth,cwd,replaying,first,end),
    ensures group_valid(frame.cut->Some_0,at,width,depth,cwd,replaying,first,false),
{
    reveal(frame_valid);
}

pub(super) proof fn frame_complete(
    frame:Frame,at:Address,width:nat,depth:nat,cwd:bool,replaying:bool,first:int,next:int,
)
    requires frame_valid(frame,at,width,depth,cwd,replaying,first,ArgEnd::At(next)),
    ensures frame.cut is None, frame_valid(frame,at,width,depth,cwd,replaying,first,ArgEnd::Cut),
{
    reveal(frame_valid);
}

pub(super) proof fn fields_done(
    fields:Fields,at:Address,depth:nat,cwd:bool,replaying:bool,group:int,operand:Seq<u8>,first:int,
)
    requires fields_valid(fields,at,depth,cwd,replaying,group,operand,first,ListEnd::Done),
    ensures fields.tail matches FieldTail::Scan(Reply::Field(_,_,_,Ok(None))),
{
    reveal(fields_valid);
}

#[verifier::spinoff_prover]
pub(super) proof fn frame_reply(
    frame:Frame,at:Address,width:nat,depth:nat,cwd:bool,replaying:bool,first:int,end:ArgEnd,reply:Reply,
)
    requires frame_valid(frame,at,width,depth,cwd,replaying,first,end), frame_trace(frame).contains(reply),
    ensures (obs::group_suffix(at,first))(reply.key()),
    decreases frame.groups.len(),
{
    hide(group_valid);
    reveal(frame_trace);
    if frame.groups.len()>0 {
        let group=frame.groups[0];
        let tail=Frame { groups:frame.groups.skip(1), cut:frame.cut };
        frame_tail(frame,at,width,depth,cwd,replaying,first,end);
        groups_trace_first(frame.groups);
        let head = group_trace(group);
        let rest = frame_trace(tail);
        assert(frame_trace(frame) =~= head + rest);
        let whole = frame_trace(frame);
        let index = choose|i:int| 0 <= i < whole.len() && whole[i] == reply;
        if index < head.len() {
            assert(head[index] == reply);
            head.lemma_index_contains(index);
            group_reply(group,at,width,depth,cwd,replaying,first,true,reply);
        } else {
            assert(rest[index - head.len() as int] == reply);
            rest.lemma_index_contains(index - head.len() as int);
            assert(first < group_next(group));
            frame_reply(tail,at,width,depth,cwd,replaying,group_next(group),end,reply);
            earlier_group(at,first,group_next(group),reply.key());
        }
    } else if let Some(group)=frame.cut {
        assert(groups_trace(frame.groups) =~= History::empty());
        frame_cut_valid(frame,at,width,depth,cwd,replaying,first,end);
        group_reply(group,at,width,depth,cwd,replaying,first,false,reply);
    } else { assert(frame_trace(frame) =~= History::empty()); }
}

pub(super) proof fn group_reply(
    group:Group,at:Address,width:nat,depth:nat,cwd:bool,replaying:bool,first:int,complete:bool,reply:Reply,
)
    requires group_valid(group,at,width,depth,cwd,replaying,first,complete), group_trace(group).contains(reply),
    ensures only_group(at,first)(reply.key()),
{
    reveal(frame_trace);
    reveal(fields_within);
    let trace = group_trace(group);
    let index = choose|i:int| 0 <= i < trace.len() && trace[i] == reply;
    match group {
        Group::Paths(entry,fields) if reply != entry => {
            let body = fields_trace(fields);
            assert(trace =~= seq![entry]+body);
            assert(index > 0 && body[index-1] == reply);
            body.lemma_index_contains(index-1);
            assert((obs::field_suffix(at,first,0))(reply.key()));
        },
        Group::Rejected(entry) | Group::Paths(entry,_) => { assert(reply == entry); },
        Group::Word(entry,word) => {
            assert(trace =~= seq![entry]+optional_reply(word));
            assert(reply == entry || word == Some(reply));
        },
    }
}

pub(super) proof fn step_suffix(before:History,middle:History,after:History,base:int)
    requires 0 <= base <= before.len(), super::replay::prefix(before,middle), super::replay::prefix(middle,after),
    ensures after.skip(base) == before.skip(base) + after.skip(before.len() as int),
        after.skip(before.len() as int) == middle.skip(before.len() as int) + after.skip(middle.len() as int),
{
    assert(after.skip(base) =~= before.skip(base) + after.skip(before.len() as int)) by {
        assert forall|i:int| 0 <= i < before.len()-base implies #[trigger] after.skip(base)[i] == before.skip(base)[i] by {
            assert(after[i+base] == middle[i+base]);
        }
    }
    assert(after.skip(before.len() as int) =~= middle.skip(before.len() as int) + after.skip(middle.len() as int));
}

pub(super) open spec fn only_group(at:Address,index:int) -> obs::Region {
    |key:Key| (obs::group_suffix(at,index))(key) && !(obs::group_suffix(at,index+1))(key)
}
}
