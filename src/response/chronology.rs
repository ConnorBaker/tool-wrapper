//! Ordered observations from response traversal, including its last incomplete occurrence.

use super::{
    load,
    model::{Address, Context, Operand, Words},
    observations::{self as obs, History, Reply, Shape},
    paths,
};
use vstd::prelude::*;

verus! {

pub(super) open spec fn optional_reply(answer: Option<Reply>) -> History {
    match answer {
        Some(reply) => seq![reply],
        None => Seq::empty(),
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn step_suffix(before:History,middle:History,after:History,base:int)
    requires 0 <= base <= before.len(), middle == before.push(middle.last()),
        middle.last() is Group || middle.last() is Field, super::replay::prefix(middle,after),
    ensures super::replay::prefix(before,after),
        after.skip(before.len() as int)[0] == middle.last(),
        after.skip(before.len() as int).skip(1) == after.skip(middle.len() as int),
        after.skip(before.len() as int) == seq![middle.last()] + after.skip(middle.len() as int),
        obs::edited(after.skip(base)) == (obs::edited(before.skip(base)) || obs::edited(after.skip(middle.len() as int))),
{
    let item = after.skip(before.len() as int);
    let tail = after.skip(middle.len() as int);
    assert forall|i:int| 0 <= i < before.len() implies #[trigger] after[i] == before[i] by {
        assert(middle[i] == before[i]);
    }
    assert(item[0] == middle.last());
    assert(item.skip(1) =~= tail);
    assert(item =~= seq![middle.last()] + tail);
    assert(after.skip(base) =~= before.skip(base) + item);
    obs::edited_reply(middle.last());
    obs::edited_join(seq![middle.last()],tail);
    obs::edited_join(before.skip(base),item);
}

// Both loops concatenate complete items, followed by at most one interrupted
// item. Only the entry words or operand and this occurrence's replies matter.
pub(super) struct Occurrence {
    pub(super) context: Context,
    pub(super) depth: nat,
    pub(super) relative: bool,
}

pub(super) type Child = Result<Option<Seq<u8>>,()>;
pub(super) enum Work { Frame, Fields(int, Operand, bool) }
pub(super) enum End { At(int, Words, bool), Scan(int, Option<Seq<u8>>, bool), Done(Option<Seq<u8>>, bool), Cut }

impl Work {
    pub(super) open spec fn start(self,here:Occurrence) -> End {
        match self {
            Work::Frame => End::At(0,here.context.words,false),
            Work::Fields(_,_,missed) => End::Scan(0,None,missed),
        }
    }
}

pub(super) open spec fn segment(log: History, here: Occurrence, work: Work, end: End) -> bool
    decreases log.len(), 5int,
{
    if log.len() == 0 { end == work.start(here) || end is Cut }
    else {
        exists|w:(int,End)| 0 <= w.0 < log.len() && ((#[trigger] log[w.0]) is Group || log[w.0] is Field)
            && split(log,here,work,end,w.0,w.1)
    }
}

#[verifier::opaque]
pub(super) open spec fn split(log: History, here: Occurrence, work: Work, end: End, at: int, prior: End) -> bool
    decreases log.len(), 4int,
{
    &&& 0 <= at < log.len()
    &&& segment(log.take(at),here,work,prior)
    &&& item(log.skip(at),here,work,prior,end)
}

pub(super) open spec fn item(log: History, here: Occurrence, work: Work, prior: End, end: End) -> bool
    decreases log.len(), 3int,
{
    &&& log.len() > 0
    &&& match (work,prior) {
        (Work::Frame,End::At(i,previous,missed)) => {
            let words=here.context.words;
            &&& 0 <= i < words.len()
            &&& log[0] matches Reply::Group(at, index, choice)
            &&& at == here.context && i == index
            &&& match choice {
                None => end is Cut && log.len() == 1,
                Some((next,prefix,shape)) => i < next <= words.len() && match shape {
                    Shape::Word => (end is Cut && log.len() == 1)
                        || (log.len() == 2 && (log[1] matches Reply::Word(place,j,call)
                            && place == at && j == i && (end is Cut ||
                                end == group_result(previous,next,prefix,call.replacement,missed)))),
                    Shape::Fields(input,sep) => {
                        let fields=Work::Fields(i,Operand { context:at, bytes:input, sep },missed);
                        if end is Cut { segment(log.skip(1),here,fields,End::Cut) }
                        else { exists|edit:Option<Seq<u8>>| segment(log.skip(1),here,fields,End::Done(edit,end->At_2))
                            && end == #[trigger] group_result(previous,next,prefix,edit,end->At_2) }
                    },
                },
            }
        },
        (Work::Fields(group,operand,_),End::Scan(cursor,previous,missed)) => {
            let input=operand.bytes;
            &&& 0 <= cursor <= input.len()
            &&& log[0] matches Reply::Field(at,index,raw,answer)
            &&& at == operand && index == group && raw == cursor
            &&& match answer {
                Ok(None) => (end == End::Done(previous,missed) || end is Cut) && log.len() == 1,
                Ok(Some(field)) if field.valid(cursor,input.len()) =>
                    field_tail(log.skip(1),here,group,operand,field,previous,missed,end),
                _ => end is Cut && log.len() == 1,
            }
        },
        _ => false,
    }
}

// A group replaces only the final slot it consumed.
pub(super) open spec fn group_result(previous:Words,next:int,prefix:Seq<u8>,value:Option<Seq<u8>>,missed:bool) -> End {
    End::At(next,match value { Some(bytes) => previous.update(next-1,prefix+bytes), None => previous },missed)
}

// The group needs only the bytes. Whether the file needs staging follows from
// the visitor replies in its subtree, independent of the path encoding.
pub(super) open spec fn commit(previous:Option<Seq<u8>>,input:Seq<u8>,start:int,end:int,reply:Option<Seq<u8>>) -> Option<Seq<u8>> {
    match reply {
        Some(bytes) => Some(crate::byte_edits::splice(input.len(),previous.unwrap_or(input),start,end,bytes)),
        None => previous,
    }
}

pub(super) open spec fn staged_at(log:History,at:Address,path:Seq<u8>) -> bool {
    log.len()>0 && (log.last() matches Reply::Stage(reg) && reg.address==at && reg.image.path==path)
}

// The field span identifies both the returning child and its encoding.
// Nothing inside the child can edit the parent operand.
#[verifier::opaque]
pub(super) open spec fn field_tail(log:History,here:Occurrence,group:int,operand:Operand,
    field:super::bounds::IncludeField,previous:Option<Seq<u8>>,missed:bool,end:End) -> bool
    decreases log.len(), 2int,
{
    let input=operand.bytes;
    let start=field.span.start as int;
    let spelling=field.filename(input);
    let rebased=crate::unix_path::rebased(paths::directory(here.relative,here.context.source),spelling);
    let requested=rebased.unwrap_or(spelling);
    let child_at=here.context.at.push((group,start));
    match log.last() {
        Reply::Encode(at,path,value,sep) if log.len()>0 && at==child_at && sep==operand.sep => {
                let child = log.drop_last();
                let staged = staged_at(child,child_at,path);
                let replacement = if staged { Some(path) } else { None };
                let edit = commit(previous,input,start,field.span.end as int,value);
                child_visit(child,child_at,here.depth,here.relative,requested,Ok(replacement))
                    && (staged || rebased==Some(path))
                    && (end is Cut || ((!staged || value is Some) && end == End::Scan(field.next as int,edit,missed || value is None)))
            },
        _ => (end is Cut && child_visit(log,child_at,here.depth,here.relative,requested,Err(())))
            || ((end is Cut || end == End::Scan(field.next as int,previous,missed))
                && rebased is None && child_visit(log,child_at,here.depth,here.relative,requested,Ok(None))),
    }
}

// A completed frame can still fail the deferred rebase check.
pub(super) open spec fn walk_prefix(log:History,here:Occurrence,end:End) -> bool
    decreases log.len(), 7int,
{
    segment(log,here,Work::Frame,end) ||
        (end is Cut && complete(log,here))
}

#[verifier::opaque]
pub(super) open spec fn complete(log:History,here:Occurrence) -> bool
    decreases log.len(), 6int,
{
    exists|words:Words| #[trigger] words.len() == here.context.words.len() && (
        segment(log,here,Work::Frame,End::At(here.context.words.len() as int,words,false)) ||
        (here.relative && segment(log,here,Work::Frame,End::At(here.context.words.len() as int,words,true))))
}

// A completed occurrence returns new argv exactly when some editor
// requested a replacement. A provisional rebase cannot force a stage.
pub(super) open spec fn replayed(log: History, here: Occurrence, revised: Option<Words>) -> bool
    decreases log.len(), 7int,
{
    let original = here.context.words;
    &&& obs::edited(log) == (revised is Some)
    &&& match revised {
        Some(words) => segment(log,here,Work::Frame,End::At(original.len() as int,words,false)),
        None if here.relative => complete(log,here),
        None => segment(log,here,Work::Frame,End::At(original.len() as int,original,false)),
    }
}

#[verifier::opaque]
pub(super) open spec fn child_visit(
    log: History, at: Address, depth:nat, relative:bool, requested: Seq<u8>, decision: Child,
) -> bool
    decreases log.len(), 1int,
{
    if log.len() == 0 { decision is Err && depth == 0 }
    else if depth == 0 { false }
    else {
        log[0] matches Reply::Read(address, request, data) && address == at && request == requested && {
            match data {
                None => decision is Err && log.len() == 1,
                Some(input) => {
                    let child = Occurrence { context: Context { at, source: Some(input.source), words: input.prepared }, depth: (depth - 1) as nat, relative };
                    let returned = log.len() > 1 && log.last().key() == (at, obs::Site::Return);
                    let body = log.subrange(1, log.len() as int - (if returned { 1int } else { 0int }));
                    &&& load::opened(input, relative, requested)
                    &&& if returned {
                        match log.last() {
                            Reply::Reuse(_) => decision == Ok(None) && replayed(body,child,None),
                            Reply::FailedStage(_,d,words,source) => source == input.source && decision is Err
                                && d == child.depth && replayed(body,child,Some(words)),
                            Reply::Stage(reg) => decision == Ok(Some(reg.image.path)) && reg.depth == child.depth
                                && replayed(body,child,Some(reg.image.words)),
                            _ => false,
                        }
                    } else {
                        decision is Err && walk_prefix(body,child,End::Cut)
                    }
                },
            }
        }
    }
}

#[verifier::opaque]
pub(super) open spec fn ledger_closed(log: History, start: int, context: Context,
    depth: nat, cwd: bool, revised: Words, missed:bool) -> bool {
    &&& 0 <= start <= log.len()
    &&& obs::grows(log.take(start), log, obs::group_suffix(context.at, 0))
    &&& walk_prefix(log.skip(start), Occurrence { context, depth, relative: !cwd },
        End::At(context.words.len() as int, revised,missed))
}

pub(super) proof fn completed(log:History,here:Occurrence,words:Words,missed:bool)
    requires missed ==> here.relative,words.len()==here.context.words.len(), segment(log,here,Work::Frame,End::At(here.context.words.len() as int,words,missed)),
    ensures complete(log,here),
{
    reveal(complete);
}

pub(super) proof fn append(first:History,before:History,after:History,here:Occurrence,work:Work,prior:End,end:End)
    requires super::replay::prefix(first,before), super::replay::prefix(before,after),
        segment(before.skip(first.len() as int),here,work,prior),
        item(after.skip(before.len() as int),here,work,prior,end),
    ensures segment(after.skip(first.len() as int),here,work,end),
{
    reveal(split);
    let log=after.skip(first.len() as int);
    let at=before.len()-first.len();
    assert(log.take(at) =~= before.skip(first.len() as int));
    assert(log.skip(at) =~= after.skip(before.len() as int));
    assert(log[at]==log.skip(at)[0]);
    assert(split(log,here,work,end,at,prior));
    let w=(at,prior);
    assert(split(log,here,work,end,w.0,w.1));
    assert(exists|w:(int,End)| 0 <= w.0 < log.len() && ((#[trigger] log[w.0]) is Group || log[w.0] is Field)
        && split(log,here,work,end,w.0,w.1));
}

}
