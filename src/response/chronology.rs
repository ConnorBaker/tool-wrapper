//! A response history is a sequence of complete groups and at most one unfinished group.

use super::{
    bounds::IncludeField,
    model::Address,
    observations::{self as obs, History, Key, Reply, Shape, Site},
};
use vstd::prelude::*;

verus! {

pub(super) enum ArgEnd { At(int), Cut }
pub(super) enum ListEnd { At(int), Done, Cut }

pub(super) open spec fn slice(log:History,start:int,end:int) -> History {
    log.subrange(start,end)
}

// Within a completed group or field, the next sibling key is absent.
// The next sibling, when present, starts the next segment of this log.
pub(super) open spec fn boundary(log:History,key:Key) -> int {
    match obs::keys(log).skip(1).index_of_first(key) {
        Some(i) => i+1,
        None => log.len() as int,
    }
}

pub(super) proof fn bounded(log:History,key:Key)
    requires log.len() > 0,
    ensures 1 <= boundary(log,key) <= log.len(),
{
    obs::keys(log).skip(1).index_of_first_ensures(key);
}

pub(super) proof fn stable_cut(left:History,right:History,key:Key)
    requires left.len() > 0, right.len() > 0 && boundary(left,key) == left.len() ==> right[0].key() == key,
    ensures boundary(left+right,key) == boundary(left,key),
{
    let before = obs::keys(left).skip(1);
    let after = obs::keys(left+right).skip(1);
    assert(after =~= before+obs::keys(right));
    before.index_of_first_ensures(key);
    after.index_of_first_ensures(key);
    match before.index_of_first(key) {
        Some(i) => {
            after.lemma_index_contains(i);
            after.index_of_first_ensures(key);
            let j = after.index_of_first(key)->Some_0;
            assert(j <= i);
            assert(before[j] == key);
        },
        None => {
            if right.len() > 0 {
                assert(after[before.len() as int] == key);
                after.lemma_index_contains(before.len() as int);
                after.index_of_first_ensures(key);
                let j = after.index_of_first(key)->Some_0;
                if j < before.len() {
                    before.lemma_index_contains(j);
                    assert(false);
                }
            } else { assert(after =~= before); }
        },
    }
}

pub(super) proof fn body_fresh(before:History,after:History,region:obs::Region,key:Key)
    requires obs::grows(before,after,region), !region(key),
    ensures obs::fresh(after.skip(before.len() as int),|later:Key| later == key),
{
    let body = after.skip(before.len() as int);
    assert forall|i:int| 0 <= i < body.len() implies #[trigger] body[i].key() != key by {
        assert(body[i] == after[i+before.len()]);
        assert(region(after[i+before.len()].key()));
    }
}

pub(super) proof fn body_boundary(entry:Reply,body:History,key:Key)
    requires obs::fresh(body,|later:Key| later == key),
    ensures boundary(seq![entry]+body,key) == 1+body.len(),
{
    let tail = obs::keys(seq![entry]+body).skip(1);
    assert(tail =~= obs::keys(body));
    tail.index_of_first_ensures(key);
    if let Some(i) = tail.index_of_first(key) { assert(body[i].key() == key); }
}

pub(super) open spec fn groups(log:History,at:Address,width:nat,depth:nat,cwd:bool,replaying:bool,index:int,end:ArgEnd) -> bool
    decreases log.len(), 3int,
{
    if log.len() == 0 { end == ArgEnd::At(index) || end is Cut }
    else if log[0] matches Reply::Group(address,key,_) && address == at && key == index && 0 <= index < width {
        match log[0]->Group_2 {
            None => end is Cut && log.len() == 1,
            Some((next,_,shape)) if index < next <= width => {
                ||| end is Cut && group(log.skip(1),at,depth,cwd,replaying,index,shape,false)
                ||| group_ending(log,at,width,depth,cwd,replaying,index,next,shape,end,boundary(log,(at,Site::Group(next))))
            },
            _ => false,
        }
    } else { false }
}

pub(super) open spec fn group_ending(log:History,at:Address,width:nat,depth:nat,cwd:bool,replaying:bool,index:int,next:int,shape:Shape,end:ArgEnd,cut:int) -> bool
    decreases log.len(), 2int,
{
    1 <= cut <= log.len() && group(slice(log,1,cut),at,depth,cwd,replaying,index,shape,true)
        && groups(log.skip(cut),at,width,depth,cwd,replaying,next,end)
}

pub(super) open spec fn group(log:History,at:Address,depth:nat,cwd:bool,replaying:bool,index:int,shape:Shape,complete:bool) -> bool
    decreases log.len(), 2int,
{
    match shape {
        Shape::Word => (log[0] matches Reply::Word(address,key,_) && address == at && key == index && log.len() == 1)
            || (!complete && log.len() == 0),
        Shape::Fields(operand,_) => fields(log,at,depth,cwd,replaying,index,operand,0,if complete { ListEnd::Done } else { ListEnd::Cut }),
    }
}

pub(super) open spec fn fields(log:History,at:Address,depth:nat,cwd:bool,replaying:bool,group:int,operand:Seq<u8>,cursor:int,end:ListEnd) -> bool
    decreases log.len(), 1int,
{
    if log.len() == 0 { end == ListEnd::At(cursor) || end is Cut }
    else if log[0] matches Reply::Field(address,key,scan,_)
        && address == at && key == group && scan == cursor && 0 <= cursor <= operand.len()
    {
        match log[0]->Field_3 {
            Ok(None) => (end is Done || end is Cut) && log.len() == 1,
            Ok(Some(field)) if field.valid(cursor,operand.len()) => {
                ||| end is Cut && field_body(log.skip(1),at,depth,cwd,replaying,group,field,operand,false)
                ||| field_ending(log,at,depth,cwd,replaying,group,operand,field,end,
                    boundary(log,(at,Site::Field(group,field.next as int))))
            },
            _ => end is Cut && log.len() == 1,
        }
    } else { false }
}

pub(super) open spec fn field_ending(log:History,at:Address,depth:nat,cwd:bool,replaying:bool,group:int,operand:Seq<u8>,field:IncludeField,end:ListEnd,cut:int) -> bool
    decreases log.len(), 0int,
{
    1 <= cut <= log.len() && field_body(slice(log,1,cut),at,depth,cwd,replaying,group,field,operand,true)
        && fields(log.skip(cut),at,depth,cwd,replaying,group,operand,field.next as int,end)
}

pub(super) open spec fn field_body(log:History,at:Address,depth:nat,cwd:bool,replaying:bool,group:int,field:IncludeField,operand:Seq<u8>,complete:bool) -> bool
    decreases log.len(), 4int,
{
    let start = field.span.start as int;
    let occurrence = at.push((group,start));
    let spelling = field.filename(operand);
    if log.last() matches Reply::Encode(address,i,s,_,_) && address == at && i == group && s == start && log.len() > 0 {
        let body = log.drop_last();
        &&& child(body,occurrence,depth,cwd,replaying,spelling,true)
        &&& (replaying && obs::edited(body) ==> (body.last() matches Reply::Stage(reg) && reg.image.path == log.last()->Encode_3
            && (complete ==> log.last()->Encode_4 is Some)))
    } else {
        child(log,occurrence,depth,cwd,replaying,spelling,complete) && (complete && replaying ==> !obs::edited(log))
    }
}

pub(super) open spec fn child(log:History,at:Address,depth:nat,cwd:bool,replaying:bool,spelling:Seq<u8>,complete:bool) -> bool
    decreases log.len(), 3int,
{
    if log.len() == 0 { !complete }
    else if log[0] matches Reply::Read(address,path,_) && address == at && depth > 0 && (cwd ==> path == spelling) {
        match log[0]->Read_2 {
            None => !complete && log.len() == 1,
            Some(data) => {
                let width = data.prepared.len();
                let frame_end = ArgEnd::At(width as int);
                let items = log.skip(1);
                let staged = items.len() > 0 && end_stage(items.last(),at);
                &&& (complete && replaying ==> staged == obs::edited(items))
                &&& if staged {
                    (!complete || items.last() is Stage)
                        && groups(items.drop_last(),at,width,(depth-1) as nat,cwd,replaying,0,frame_end)
                } else {
                    groups(items,at,width,(depth-1) as nat,cwd,replaying,0,if complete { frame_end } else { ArgEnd::Cut })
                }
            },
        }
    } else { false }
}

// Reading a complete prefix does not constrain its later returning effects.
pub(super) proof fn join_groups(left:History,right:History,at:Address,width:nat,depth:nat,cwd:bool,replaying:bool,start:int,middle:int,end:ArgEnd)
    requires groups(left,at,width,depth,cwd,replaying,start,ArgEnd::At(middle)),
        groups(right,at,width,depth,cwd,replaying,middle,end),
    ensures groups(left+right,at,width,depth,cwd,replaying,start,end),
    decreases left.len(),
{
    if left.len() == 0 { assert(left+right =~= right); }
    else {
        let (next,_,shape) = left[0]->Group_2->Some_0;
        let key = (at,Site::Group(next));
        let cut = boundary(left,key);
        assert(group_ending(left,at,width,depth,cwd,replaying,start,next,shape,ArgEnd::At(middle),cut));
        let remaining = left.skip(cut);
        if cut == left.len() {
            assert(remaining =~= Seq::<Reply>::empty());
            assert(next == middle);
        }
        join_groups(remaining,right,at,width,depth,cwd,replaying,next,middle,end);
        stable_cut(left,right,key);
        assert((left+right).skip(cut) =~= remaining+right);
        assert(slice(left+right,1,cut) =~= slice(left,1,cut));
        assert((left+right)[0] == left[0]);
    }
}

pub(super) proof fn join_fields(left:History,right:History,at:Address,depth:nat,cwd:bool,replaying:bool,index:int,operand:Seq<u8>,start:int,middle:int,end:ListEnd)
    requires fields(left,at,depth,cwd,replaying,index,operand,start,ListEnd::At(middle)),
        fields(right,at,depth,cwd,replaying,index,operand,middle,end),
    ensures fields(left+right,at,depth,cwd,replaying,index,operand,start,end),
    decreases left.len(),
{
    if left.len() == 0 { assert(left+right =~= right); }
    else {
        let field = left[0]->Field_3->Ok_0->Some_0;
        let next = field.next as int;
        let key = (at,Site::Field(index,next));
        let cut = boundary(left,key);
        assert(field_ending(left,at,depth,cwd,replaying,index,operand,field,ListEnd::At(middle),cut));
        let remaining = left.skip(cut);
        if cut == left.len() {
            assert(remaining =~= Seq::<Reply>::empty());
            assert(next == middle);
        }
        join_fields(remaining,right,at,depth,cwd,replaying,index,operand,next,middle,end);
        stable_cut(left,right,key);
        assert((left+right).skip(cut) =~= remaining+right);
        assert(slice(left+right,1,cut) =~= slice(left,1,cut));
        assert((left+right)[0] == left[0]);
    }
}

pub(super) proof fn group_step(entry:Reply,body:History,at:Address,width:nat,depth:nat,cwd:bool,replaying:bool,index:int,next:int,end:ArgEnd)
    requires entry matches Reply::Group(address,i,Some((end_index,_,shape))) && address == at && i == index && end_index == next
            && group(body,at,depth,cwd,replaying,index,shape,end is At),
        0 <= index < next <= width,
        end is At ==> end == ArgEnd::At(next) && obs::fresh(body,|key:Key| key == (at,Site::Group(next))),
    ensures groups(seq![entry]+body,at,width,depth,cwd,replaying,index,end),
{
    let log = seq![entry]+body;
    assert(slice(log,1,log.len() as int) =~= body);
    assert(log.skip(log.len() as int) =~= Seq::<Reply>::empty());
    assert(log[0] == entry);
    let shape = entry->Group_2->Some_0.2;
    if end is At {
        assert(group_ending(log,at,width,depth,cwd,replaying,index,next,shape,end,log.len() as int));
        body_boundary(entry,body,(at,Site::Group(next)));
    }
    else { assert(log.skip(1) =~= body); }
}

pub(super) proof fn field_step(entry:Reply,body:History,at:Address,depth:nat,cwd:bool,replaying:bool,index:int,operand:Seq<u8>,cursor:int,next:int,end:ListEnd)
    requires entry matches Reply::Field(address,i,scan,Ok(Some(field))) && address == at && i == index && scan == cursor
            && field.valid(cursor,operand.len()) && field.next == next && field_body(body,at,depth,cwd,replaying,index,field,operand,end is At),
        0 <= cursor <= operand.len(),
        end is At ==> end == ListEnd::At(next) && obs::fresh(body,|key:Key| key == (at,Site::Field(index,next))),
        !(end is Done),
    ensures fields(seq![entry]+body,at,depth,cwd,replaying,index,operand,cursor,end),
{
    let log = seq![entry]+body;
    assert(slice(log,1,log.len() as int) =~= body);
    assert(log.skip(log.len() as int) =~= Seq::<Reply>::empty());
    assert(log[0] == entry);
    let field = entry->Field_3->Ok_0->Some_0;
    if end is At {
        assert(field_ending(log,at,depth,cwd,replaying,index,operand,field,end,log.len() as int));
        body_boundary(entry,body,(at,Site::Field(index,next)));
    }
    else { assert(log.skip(1) =~= body); }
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


pub(super) open spec fn end_stage(item:Reply,at:Address) -> bool {
    (item matches Reply::Stage(r) && r.address == at) || item == Reply::FailedStage(at)
}

pub(super) proof fn rejected_read(log:History,at:Address,depth:nat,cwd:bool,replaying:bool,spelling:Seq<u8>)
    requires log.len() > 0 ==> {
        &&& depth > 0
        &&& log.len() == 1
        &&& log[0] matches Reply::Read(address,path,None) && address == at && (cwd ==> path == spelling)
    },
    ensures child(log,at,depth,cwd,replaying,spelling,false),
{}

pub(super) proof fn close_child(entry:Reply,body:History,stage:Option<Reply>,at:Address,depth:nat,cwd:bool,replaying:bool,spelling:Seq<u8>,complete:bool)
    requires entry matches Reply::Read(address,path,Some(_)) && address == at && (cwd ==> path == spelling),
        depth > 0, body.len() > 0 ==> !end_stage(body.last(),at),
        stage matches Some(item) ==> end_stage(item,at) && (complete ==> item is Stage),
        complete && replaying ==> (stage is Some) == obs::edited(body),
        {
            let width = entry->Read_2->Some_0.prepared.len();
            let end = if stage is Some || complete { ArgEnd::At(width as int) } else { ArgEnd::Cut };
            groups(body,at,width,(depth-1) as nat,cwd,replaying,0,end)
        },
    ensures child(seq![entry]+match stage { Some(item) => body.push(item), None => body },at,depth,cwd,replaying,spelling,complete),
{
    let trace = seq![entry]+match stage { Some(item) => body.push(item), None => body };
    let elements = trace.skip(1);
    assert(trace[0] == entry);
    if stage is Some {
        assert(elements.drop_last() =~= body);
        let item = stage->Some_0;
        assert(elements =~= body+seq![item]);
        obs::edited_join(body,seq![item]);
    } else { assert(elements =~= body); }
}


}
