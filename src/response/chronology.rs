//! Ordered observations from response traversal, including its last incomplete occurrence.

use super::{
    load,
    model::{Address, Words},
    observations::{self as obs, History, Reply, Shape},
    paths::{self, PathEdit},
    render,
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
    requires 0 <= base <= before.len(), super::replay::prefix(before,middle), super::replay::prefix(middle,after),
    ensures after.skip(base) == before.skip(base) + after.skip(before.len() as int),
        after.skip(before.len() as int) == middle.skip(before.len() as int) + after.skip(middle.len() as int),
        obs::edited(after.skip(base)) == (obs::edited(before.skip(base)) || obs::edited(after.skip(before.len() as int))),
        obs::edited(after.skip(before.len() as int)) ==
            (obs::edited(middle.skip(before.len() as int)) || obs::edited(after.skip(middle.len() as int))),
{
    assert(after.skip(base) =~= before.skip(base) + after.skip(before.len() as int)) by {
        assert forall|i:int| 0 <= i < before.len()-base implies #[trigger] after.skip(base)[i] == before.skip(base)[i] by {
            assert(after[i+base] == middle[i+base]);
        }
    }
    assert(after.skip(before.len() as int) =~= middle.skip(before.len() as int) + after.skip(middle.len() as int));
    obs::edited_join(before.skip(base),after.skip(before.len() as int));
    obs::edited_join(middle.skip(before.len() as int),after.skip(middle.len() as int));
}

// Both loops concatenate complete items, followed by at most one interrupted
// item. Only the entry words or operand and this occurrence's replies matter.
pub(super) struct Occurrence {
    pub(super) at: Address,
    pub(super) source: Option<Seq<u8>>,
    pub(super) depth: nat,
    pub(super) relative: bool,
}

pub(super) type Edit = PathEdit<Seq<u8>>;
pub(super) enum Work { Frame(Words), Fields(int, Seq<u8>) }
pub(super) enum End { At(int, Words), Scan(int, Edit), Done(Edit), Cut }

impl Work {
    pub(super) open spec fn start(self) -> End {
        match self {
            Work::Frame(words) => End::At(0,words),
            Work::Fields(..) => End::Scan(0,PathEdit::Keep),
        }
    }
}

pub(super) open spec fn segment(log: History, here: Occurrence, work: Work, end: End) -> bool
    decreases log.len(), 5int,
{
    if log.len() == 0 { end == work.start() || end is Cut }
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
    &&& (prior is At && end is At ==> {
        let region=obs::group_suffix(here.at,prior->At_0);
        obs::fresh(log.take(at),region) && obs::grows(log.take(at),log,region)
    })
}

pub(super) open spec fn item(log: History, here: Occurrence, work: Work, prior: End, end: End) -> bool
    decreases log.len(), 3int,
{
    &&& log.len() > 0
    &&& match (work,prior) {
        (Work::Frame(words),End::At(i,previous)) => {
            &&& 0 <= i < words.len()
            &&& log[0] matches Reply::Group(at, index, choice)
            &&& at == here.at && i == index
            &&& match choice {
                None => end is Cut && log.len() == 1,
                Some((next,prefix,shape)) => i < next <= words.len() && match shape {
                    Shape::Word => (end is Cut && log.len() == 1)
                        || (log.len() == 2 && (log[1] matches Reply::Word(place,j,call)
                            && place == at && j == i && (end is Cut ||
                                end == group_result(previous,next,prefix,call.replacement)))),
                    Shape::Fields(input,_) => {
                        let fields=Work::Fields(i,input);
                        if end is Cut { segment(log.skip(1),here,fields,End::Cut) }
                        else { exists|edit:Edit| segment(log.skip(1),here,fields,End::Done(edit))
                            && end == group_result(previous,next,prefix,#[trigger] edit.replacement()) }
                    },
                },
            }
        },
        (Work::Fields(group,input),End::Scan(cursor,previous)) => {
            &&& 0 <= cursor <= input.len()
            &&& log[0] matches Reply::Field(at,index,raw,answer)
            &&& at == here.at && index == group && raw == cursor
            &&& match answer {
                Ok(None) => (end == End::Done(previous) || end is Cut) && log.len() == 1,
                Ok(Some(field)) if field.valid(cursor,input.len()) =>
                    field_tail(log.skip(1),here,group,input,cursor,field,previous,end),
                _ => end is Cut && log.len() == 1,
            }
        },
        _ => false,
    }
}

// A group replaces only the final slot it consumed.
pub(super) open spec fn group_result(previous:Words,next:int,prefix:Seq<u8>,value:Option<Seq<u8>>) -> End {
    End::At(next,match value { Some(bytes) => previous.update(next-1,prefix+bytes), None => previous })
}

// The raw cursor binds the Encode. The span binds the child and its
// replacement range. Nothing inside that child can edit the parent operand.
#[verifier::opaque]
pub(super) open spec fn field_tail(log:History,here:Occurrence,group:int,input:Seq<u8>,cursor:int,
    field:super::bounds::IncludeField,previous:Edit,end:End) -> bool
    decreases log.len(), 2int,
{
    let start=field.span.start as int;
    let spelling=field.filename(input);
    match log.last() {
        Reply::Encode(at, index, raw, path, value)
            if log.len() > 0 && at == here.at && index == group && raw == cursor => {
                let child = log.drop_last();
                let staged = render::staged_at(child, here.at.push((group, start)), path);
                let decision = if staged { PathEdit::Stage(path) } else { PathEdit::Rebase(path) };
                let edit = previous.commit(input,start,field.span.end as int,value,staged);
                child_visit(child,here,group,start,spelling,Some(decision))
                    && (end is Cut || ((!staged || value is Some) && end == End::Scan(field.next as int,edit)))
            },
        _ => (end is Cut && child_visit(log,here,group,start,spelling,None))
            || ((end is Cut || end == End::Scan(field.next as int,previous))
                && child_visit(log,here,group,start,spelling,Some(PathEdit::Keep))),
    }
}

// A completed frame can still fail the deferred rebase check.
pub(super) open spec fn walk_prefix(log:History,here:Occurrence,original:Words,end:End) -> bool
{
    segment(log,here,Work::Frame(original),end) ||
        (end is Cut && complete(log,here,original))
}

#[verifier::opaque]
pub(super) open spec fn complete(log:History,here:Occurrence,original:Words) -> bool
    decreases log.len(), 6int,
{
    exists|words:Words| #[trigger] words.len() == original.len() && segment(log,here,Work::Frame(original),End::At(original.len() as int,words))
}

#[verifier::opaque]
pub(super) open spec fn child_visit(
    log: History, here: Occurrence, group: int, start: int, spelling: Seq<u8>, decision: Option<PathEdit<Seq<u8>>>,
) -> bool
    decreases log.len(), 1int,
{
    if log.len() == 0 { decision is None && here.depth == 0 }
    else if here.depth == 0 { false }
    else {
        let at = here.at.push((group, start));
        let base = paths::directory(here.relative, here.source);
        let requested = paths::resolved(base, spelling);
        let rebased = if base is Some && !load::absolute_path(spelling) { Some(requested) } else { None };
        log[0] matches Reply::Read(address, request, data) && address == at && request == requested && {
            match data {
                None => decision is None && log.len() == 1,
                Some(input) => {
                    let child = Occurrence { at, source: Some(input.source), depth: (here.depth - 1) as nat, ..here };
                    let stage = log.len() > 1 && log.last().key() == (at, obs::Site::Stage);
                    let body = log.subrange(1, log.len() as int - (if stage { 1int } else { 0int }));
                    let changed = obs::edited(body);
                    let complete = complete(body,child,input.prepared);
                    &&& load::opened(input, here.relative, requested)
                    &&& obs::fresh(body,|k:obs::Key| k.0 == at && (k.1==obs::Site::Read || k.1==obs::Site::Stage))
                    &&& if stage {
                        &&& changed && !render::missed(body,at,0)
                        &&& match log.last() {
                            Reply::FailedStage(_) => decision is None && complete,
                            Reply::Stage(reg) => decision == Some(PathEdit::Stage(reg.image.path))
                                && reg.depth == child.depth && segment(body, child, Work::Frame(input.prepared),
                                    End::At(input.prepared.len() as int, reg.image.words)),
                            _ => false,
                        }
                    } else if decision is None {
                        complete || segment(body, child, Work::Frame(input.prepared), End::Cut)
                    } else {
                        complete && !changed && (here.relative ||
                            segment(body,child,Work::Frame(input.prepared),End::At(input.prepared.len() as int,input.prepared)))
                            && decision == Some(paths::unchanged(rebased))
                    }
                },
            }
        }
    }
}

#[verifier::opaque]
pub(super) open spec fn ledger_closed(log: History, start: int, at: Address, original: Words,
    depth: nat, cwd: bool, revised: Words) -> bool {
    &&& 0 <= start <= log.len()
    &&& obs::grows(log.take(start), log, obs::group_suffix(at, 0))
    &&& walk_prefix(log.skip(start), Occurrence {
        at, source: obs::origin(log.take(start), at), depth, relative: !cwd,
    }, original, End::At(original.len() as int, revised))
}

pub(super) proof fn completed(log:History,here:Occurrence,original:Words,words:Words)
    requires words.len()==original.len(), segment(log,here,Work::Frame(original),End::At(original.len() as int,words)),
    ensures complete(log,here,original),
{
    reveal(complete);
}

pub(super) proof fn append(first:History,before:History,after:History,here:Occurrence,work:Work,prior:End,end:End)
    requires super::replay::prefix(first,before), super::replay::prefix(before,after),
        segment(before.skip(first.len() as int),here,work,prior),
        item(after.skip(before.len() as int),here,work,prior,end),
        prior is At && end is At ==> obs::fresh(before,obs::group_suffix(here.at,prior->At_0))
            && obs::grows(before,after,obs::group_suffix(here.at,prior->At_0)),
    ensures segment(after.skip(first.len() as int),here,work,end),
{
    reveal(split);
    let log=after.skip(first.len() as int);
    let at=before.len()-first.len();
    assert(log.take(at) =~= before.skip(first.len() as int));
    assert(log.skip(at) =~= after.skip(before.len() as int));
    assert(log[at]==log.skip(at)[0]);
    if prior is At {
        let region=obs::group_suffix(here.at,prior->At_0);
        if end is At {
            assert forall|j:int| 0<=j<at implies !region(#[trigger] log.take(at)[j].key()) by { assert(log.take(at)[j]==before[first.len()+j]); }
            assert forall|j:int| at<=j<log.len() implies region(#[trigger] log[j].key()) by { assert(log[j]==after[first.len()+j]); }
        }
    }
    assert(split(log,here,work,end,at,prior));
    let w=(at,prior);
    assert(split(log,here,work,end,w.0,w.1));
    assert(exists|w:(int,End)| 0 <= w.0 < log.len() && ((#[trigger] log[w.0]) is Group || log[w.0] is Field)
        && split(log,here,work,end,w.0,w.1));
}

}
