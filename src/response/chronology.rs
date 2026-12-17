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

/// A frontier on one exact chronological interval.
pub(super) enum End { At(int), Done, Cut }

pub(super) struct Occurrence {
    pub(super) at: Address,
    pub(super) source: Option<Seq<u8>>,
    pub(super) depth: nat,
    pub(super) relative: bool,
    pub(super) replay: bool,
}

/// A successful frame prefix carries the words derived from its completed groups.
pub(super) enum FrameEnd { At(int, Words), Complete(int), Cut }

impl FrameEnd {
    pub(super) open spec fn cursor(self) -> End {
        match self { Self::At(index, _) | Self::Complete(index) => End::At(index), Self::Cut => End::Cut }
    }
}

#[verifier::opaque]
pub(super) open spec fn walk_prefix(before: History, log: History, here: Occurrence, original: Words, end: FrameEnd) -> bool
    decreases log.len(), 7int,
{
    if log.len() == 0 { end == FrameEnd::At(0, original) || end == FrameEnd::Complete(0) || end is Cut }
    else {
        exists|witness: (int, Words)| 0 <= witness.0 < log.len() && (#[trigger] log[witness.0]) is Group
            && group_step(before, log, here, original, end, witness.0, witness.1)
    }
}

pub(super) open spec fn group_step(before: History, log: History, here: Occurrence, original: Words, end: FrameEnd, split: int, prior: Words) -> bool
    decreases log.len(), 6int,
{
    &&& 0 <= split < log.len()
    &&& log[split] matches Reply::Group(_, index, _)
    &&& group_tail(before + log.take(split), log.skip(split), here, original.len(), index, end.cursor())
    &&& walk_prefix(before, log.take(split), here, original, FrameEnd::At(index, prior))
    &&& match end {
        FrameEnd::At(_, revised) => revised == render::group_output(before + log, log.skip(split), prior),
        FrameEnd::Complete(_) | FrameEnd::Cut => true,
    }
}

pub(super) open spec fn group_tail(before: History, log: History, here: Occurrence, width: nat, index: int, end: End) -> bool
    decreases log.len(), 5int,
{
    &&& log.len() > 0 && 0 <= index < width
    &&& log[0] matches Reply::Group(at, i, choice)
    &&& at == here.at && i == index
    &&& match choice {
        None => end is Cut && log.len() == 1,
        Some((next, _, shape)) => index < next <= width && (end == End::At(next) || end is Cut)
            && match shape {
                Shape::Word => (end is Cut && log.len() == 1)
                    || (log.len() == 2 && (log[1] matches Reply::Word(address, word_index, _)
                        && address == here.at && word_index == index)),
                Shape::Fields(input, _) => fields_prefix(before.push(log[0]), log.skip(1), here, index, input,
                    if end is Cut { End::Cut } else { End::Done }),
            },
    }
}

#[verifier::opaque]
pub(super) open spec fn fields_prefix(
    before: History, log: History, here: Occurrence, group: int, input: Seq<u8>, end: End,
) -> bool
    decreases log.len(), 4int,
{
    if log.len() == 0 { end == End::At(0) || end is Cut }
    else {
        exists|split: int| 0 <= split < log.len() && (#[trigger] log[split]) is Field && scan_step(before, log, here, group, input, end, split)
    }
}

pub(super) open spec fn scan_step(before: History, log: History, here: Occurrence, group: int, input: Seq<u8>, end: End, split: int) -> bool
    decreases log.len(), 3int,
{
    &&& 0 <= split < log.len()
    &&& log[split] matches Reply::Field(_, _, cursor, _)
    &&& fields_prefix(before, log.take(split), here, group, input, End::At(cursor))
    &&& scan_tail(before + log.take(split), log.skip(split), here, group, input, cursor, end)
}

pub(super) open spec fn scan_tail(
    before: History, log: History, here: Occurrence, group: int, input: Seq<u8>, cursor: int, end: End,
) -> bool
    decreases log.len(), 2int,
{
    &&& log.len() > 0 && 0 <= cursor <= input.len()
    &&& log[0] matches Reply::Field(at, index, raw, answer)
    &&& at == here.at && index == group && raw == cursor
    &&& match answer {
        Ok(None) => (end is Done || end is Cut) && log.len() == 1,
        Ok(Some(field)) if field.valid(cursor, input.len()) =>
            (end == End::At(field.next as int) || end is Cut)
            && field_tail(before.push(log[0]), log.skip(1), here, group, cursor,
                field.span.start as int, field.filename(input), end is Cut),
        _ => end is Cut && log.len() == 1,
    }
}

// Encode uses the scan's raw cursor. The child address uses the span start.
// A different address or cursor leaves the reply inside the child interval.
#[verifier::opaque]
pub(super) open spec fn field_tail(
    before: History, log: History, here: Occurrence, group: int, cursor: int, start: int, spelling: Seq<u8>, cut: bool,
) -> bool
    decreases log.len(), 1int,
{
    match log.last() {
        Reply::Encode(at, index, raw, path, value)
            if log.len() > 0 && at == here.at && index == group && raw == cursor => {
                let child = log.drop_last();
                let staged = render::staged_at(child, here.at.push((group, start)), path);
                let decision = if staged { PathEdit::Stage(path) } else { PathEdit::Rebase(path) };
                child_visit(before, child, here, group, start, spelling, Some(decision))
                    && (cut || !staged || value is Some)
            },
        _ => (cut && child_visit(before, log, here, group, start, spelling, None))
            || child_visit(before, log, here, group, start, spelling, Some(PathEdit::Keep)),
    }
}

#[verifier::opaque]
pub(super) open spec fn child_visit(
    before: History, log: History, here: Occurrence, group: int, start: int, spelling: Seq<u8>, decision: Option<PathEdit<Seq<u8>>>,
) -> bool
    decreases log.len(), 0int,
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
                    let child_before = before.push(log[0]);
                    let child_log = child_before + body;
                    let complete = walk_prefix(child_before, body, child, input.prepared, FrameEnd::Complete(input.prepared.len() as int));
                    &&& load::opened(input, here.relative, requested)
                    &&& if stage {
                        &&& changed && !render::missed(child_log,at,child_before.len() as int)
                        &&& match log.last() {
                            Reply::FailedStage(_) => decision is None && complete,
                            Reply::Stage(reg) => decision == Some(PathEdit::Stage(reg.image.path))
                                && reg.depth == child.depth && walk_prefix(child_before, body, child, input.prepared,
                                    FrameEnd::At(input.prepared.len() as int, reg.image.words)),
                            _ => false,
                        }
                    } else if decision is None {
                        walk_prefix(child_before, body, child, input.prepared, FrameEnd::Cut)
                    } else {
                        complete && !changed
                            && decision == Some(paths::use_child(None::<Seq<u8>>, here.replay, rebased))
                    }
                },
            }
        }
    }
}

#[verifier::opaque]
pub(super) open spec fn ledger_closed(log: History, start: int, at: Address, original: Words,
    depth: nat, cwd: bool, replay: bool, revised: Words) -> bool {
    &&& 0 <= start <= log.len()
    &&& obs::grows(log.take(start), log, obs::group_suffix(at, 0))
    &&& walk_prefix(log.take(start), log.skip(start), Occurrence {
        at, source: obs::origin(log.take(start), at), depth, relative: !cwd, replay,
    }, original, FrameEnd::At(original.len() as int, revised))
}

pub(super) proof fn append_walk(before: History, previous: History, item: History, here: Occurrence,
    original: Words, index: int, prior: Words, end: FrameEnd)
    requires walk_prefix(before, previous, here, original, FrameEnd::At(index, prior)),
        group_tail(before + previous, item, here, original.len(), index, end.cursor()),
        end matches FrameEnd::At(_, words) ==> words == render::group_output(before + (previous + item), item, prior),
    ensures walk_prefix(before, previous + item, here, original, end),
{
    reveal(walk_prefix);
    let combined = previous + item;
    let split = previous.len() as int;
    assert(combined.take(split) =~= previous);
    assert(combined.skip(split) =~= item);
    assert(combined[split] == item[0]);
    assert(combined[split] is Group);
    assert(exists|candidate: (int, Words)| 0 <= candidate.0 < combined.len() && (#[trigger] combined[candidate.0]) is Group
        && group_step(before, combined, here, original, end, candidate.0, candidate.1)) by {
        let witness = (split, prior);
        assert(0 <= witness.0 < combined.len() && combined[witness.0] is Group);
        assert(group_step(before, combined, here, original, end, witness.0, witness.1));
    }
}

pub(super) proof fn append_fields(
    before: History, previous: History, item: History, here: Occurrence, group: int, input: Seq<u8>, cursor: int, end: End,
)
    requires fields_prefix(before, previous, here, group, input, End::At(cursor)),
        scan_tail(before + previous, item, here, group, input, cursor, end),
    ensures fields_prefix(before, previous + item, here, group, input, end),
{
    reveal(fields_prefix);
    let combined = previous + item;
    let split = previous.len() as int;
    assert(combined.take(split) =~= previous);
    assert(combined.skip(split) =~= item);
    assert(combined[split] == item[0]);
    assert(scan_step(before, combined, here, group, input, end, split));
    assert(exists|i: int| 0 <= i < combined.len() && (#[trigger] combined[i]) is Field && scan_step(before, combined, here, group, input, end, i));
}

// A rejected rebase occurs after the structural terminal scan.
proof fn done_then_cut(before: History, log: History, here: Occurrence, group: int, input: Seq<u8>)
    requires fields_prefix(before, log, here, group, input, End::Done),
    ensures fields_prefix(before, log, here, group, input, End::Cut),
{
    reveal(fields_prefix);
    assert(log.len() > 0);
    assert(exists|i: int| 0 <= i < log.len() && (#[trigger] log[i]) is Field && scan_step(before, log, here, group, input, End::Done, i));
    let split = choose|i: int| 0 <= i < log.len() && (#[trigger] log[i]) is Field && scan_step(before, log, here, group, input, End::Done, i);
    assert(scan_step(before, log, here, group, input, End::Cut, split));
    assert(exists|i: int| 0 <= i < log.len() && (#[trigger] log[i]) is Field && scan_step(before, log, here, group, input, End::Cut, i));
}

pub(super) proof fn forget_words(before: History, log: History, here: Occurrence, original: Words, index: int, revised: Words)
    requires walk_prefix(before, log, here, original, FrameEnd::At(index, revised)),
    ensures walk_prefix(before, log, here, original, FrameEnd::Complete(index)),
{
    reveal(walk_prefix);
    if log.len() > 0 {
        let witness = choose|witness: (int, Words)| 0 <= witness.0 < log.len() && (#[trigger] log[witness.0]) is Group
            && group_step(before, log, here, original, FrameEnd::At(index, revised), witness.0, witness.1);
        assert(group_step(before, log, here, original, FrameEnd::Complete(index), witness.0, witness.1));
        assert(exists|witness: (int, Words)| 0 <= witness.0 < log.len() && (#[trigger] log[witness.0]) is Group
            && group_step(before, log, here, original, FrameEnd::Complete(index), witness.0, witness.1));
    }
}

pub(super) proof fn closed_then_cut(before: History, log: History, here: Occurrence, original: Words, index: int, revised: Words)
    requires walk_prefix(before, log, here, original, FrameEnd::At(index, revised)),
    ensures walk_prefix(before, log, here, original, FrameEnd::Cut),
{
    reveal(walk_prefix);
    if log.len() > 0 {
        let complete = FrameEnd::At(index, revised);
        let (split, prior) = choose|witness: (int, Words)| 0 <= witness.0 < log.len() && (#[trigger] log[witness.0]) is Group
            && group_step(before, log, here, original, complete, witness.0, witness.1);
        assert(group_step(before, log, here, original, complete, split, prior));
        let item = log.skip(split);
        let prefix = before + log.take(split);
        let group = log[split]->Group_1;
        assert(item[0] == log[split]);
        assert(group_tail(prefix,item,here,original.len(),group,End::At(index)));
        if let Reply::Group(_, _, Some((_, _, Shape::Fields(input, _)))) = item[0] {
            reveal(fields_prefix);
            assert(fields_prefix(prefix.push(item[0]),item.skip(1),here,group,input,End::Done));
            done_then_cut(prefix.push(item[0]), item.skip(1), here, group, input);
        }
        assert(group_tail(prefix, item, here, original.len(), group, End::Cut));
        assert(group_step(before, log, here, original, FrameEnd::Cut, split, prior));
        assert(exists|witness: (int, Words)| 0 <= witness.0 < log.len() && (#[trigger] log[witness.0]) is Group
            && group_step(before, log, here, original, FrameEnd::Cut, witness.0, witness.1));
    }
}

}
