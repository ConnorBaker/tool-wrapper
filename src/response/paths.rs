//! Visit each nonempty field once and preserve the delimiters in its source spelling.

#[cfg(verus_keep_ghost)]
use super::{
    bounds::field_range,
    model::{Children, Plan, Trace, changes, changes_join},
    replay::prefix,
};
use super::{bounds::next_field, include, replay::Traversal};
use crate::byte_edits::ByteEdits;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(super) enum PathEdit {
    Keep,
    Rebase(Vec<u8>),
    Stage(Vec<u8>),
}

verus! {
    pub(super) struct Visit {
        pub start: usize, pub end: usize, pub result: PathEdit,
    }

    pub(super) open spec fn representable(value: Seq<u8>, sep: Option<u8>) -> bool {
        match sep { None => true, Some(b) => !value.contains(b) }
    }

    pub(super) open spec fn spelling(edit: PathEdit) -> Option<Seq<u8>> {
        match edit { PathEdit::Keep => None, PathEdit::Rebase(v) | PathEdit::Stage(v) => Some(v@) }
    }

    pub(super) struct Summary {
        pub end: int,
        pub valid: bool,
        pub staged: bool,
        pub rewritten: bool,
        pub invalid_rebase: bool,
        pub rendered: Seq<u8>,
    }

    spec fn record(s: Summary, v: Visit, input: Seq<u8>, sep: Option<u8>) -> Summary {
        let cut = field_range(input, sep, s.end, v.start as int, v.end as int);
        let edit = v.result;
        let value = match spelling(edit) { Some(v) if representable(v, sep) => Some(v), _ => None };
        Summary {
            end: v.end as int,
            valid: s.valid && cut && (edit is Stage ==> value is Some),
            staged: s.staged || edit is Stage,
            rewritten: s.rewritten || value is Some,
            invalid_rebase: s.invalid_rebase || (edit is Rebase && value is None),
            rendered: s.rendered + input.subrange(s.end, v.start as int) +
                value.unwrap_or(input.subrange(v.start as int, v.end as int)),
        }
    }

    pub(super) closed spec fn summary(log: Seq<Visit>, input: Seq<u8>, sep: Option<u8>) -> Summary
    {
        log.fold_left(Summary { end:0, valid:true, staged:false, rewritten:false, invalid_rebase:false, rendered:Seq::empty() },
            |s:Summary,v:Visit| record(s,v,input,sep))
    }

}

verus! {
    pub(super) open spec fn begins(input: Seq<u8>, sep: Option<u8>, i: int) -> bool {
        Some(input[i]) != sep && (i == 0 || Some(input[i-1]) == sep)
    }

    pub(super) open spec fn field(bytes: Seq<u8>, sep: Option<u8>, start: int, end: int) -> bool {
        0 <= start && begins(bytes, sep, start) && field_range(bytes, sep, start, start, end)
    }

    pub(super) open spec fn resolved(base: Option<Seq<u8>>, spelling: Seq<u8>) -> Seq<u8> {
        match base {
            Some(dir) if !super::load::absolute_path(spelling) => crate::unix_path::prefix(dir) + spelling,
            _ => spelling,
        }
    }

    pub(super) open spec fn expected_edit(kept: super::model::Registrations, plan: Plan, depth: nat, group: int, start: int, word: Seq<u8>, edit: PathEdit) -> bool {
        if changes((plan.children(depth, group))(start)) {
            let child = plan.child(group, start);
            let image = child.source().image;
            &&& kept.contains((child, (depth - 1) as nat))
            &&& depth > 0
            &&& edit matches PathEdit::Stage(path) && path@ == image.path
            &&& super::model::valid_image(child.source())
        } else if plan.replay && plan.source().base is Some && !super::load::absolute_path(word) {
            edit matches PathEdit::Rebase(path) && path@ == resolved(plan.source().base, word)
        } else { edit is Keep }
    }

    // A complete, ordered partition witnesses the bytes a rewritten list
    // places in its final argument. An untouched spelling can carry syntax
    // that the adapter exposes separately as a group prefix.
    pub(super) open spec fn renders(kept: super::model::Registrations, plan: Plan, depth: nat, group: int, bytes: Seq<u8>, sep: Option<u8>,
        log: Seq<Visit>, original: Seq<u8>, output: Seq<u8>) -> bool {
        let s = summary(log, bytes, sep);
        &&& s.valid
        &&& forall|i: int| s.end <= i < bytes.len() ==> Some(#[trigger] bytes[i]) == sep
        &&& forall|i: int| 0 <= i < log.len() ==> {
            let v = #[trigger] log[i];
            expected_edit(kept, plan, depth, group, v.start as int, bytes.subrange(v.start as int, v.end as int), v.result)
        }
        &&& output == if s.rewritten { (plan.source().prefix)(group) + (s.rendered + bytes.skip(s.end)) }
            else { original }
    }

    pub(super) open spec fn selection(kept: super::model::Registrations, plan: Plan, depth: nat, group: int, bytes: Seq<u8>,
        sep: Option<u8>, log: Seq<Visit>, value: PathEdit, before: bool, after: bool) -> bool {
        let s = summary(log, bytes, sep);
        let source = plan.source();
        let original = source.argv[(source.group)(group)->Some_0.0 - 1];
        let output = match spelling(value) { Some(text) => (source.prefix)(group) + text, None => original };
        &&& renders(kept, plan, depth, group, bytes, sep, log, original, output)
        &&& (spelling(value) is Some) == s.rewritten && (value is Stage) == s.staged
        &&& spelling(value).unwrap_or(bytes) == s.rendered + bytes.skip(s.end)
        &&& after == (before || s.invalid_rebase)
    }

    pub(super) open spec fn names_field(plan: Plan, group: int, start: int, path: Seq<u8>) -> bool {
        plan.list(group) matches Some((bytes, sep)) && exists|end: int|
            #[trigger] field(bytes, sep, start, end) && path == resolved(plan.source().base, bytes.subrange(start, end))
    }

    // Expand exactly the maximal nonempty fields. Offsets are occurrence
    // identities even when several fields have the same spelling.
    pub(super) open spec fn field_words(input: Seq<u8>, sep: Option<u8>, cursor: int, children: Children) -> Trace
        decreases input.len()-cursor,
    {
        if 0 <= cursor < input.len() && exists|start: int, end: int| #[trigger] field_range(input, sep, cursor, start, end) {
            let (start, end) = choose|start: int, end: int| #[trigger] field_range(input, sep, cursor, start, end);
            children(start) + field_words(input, sep, end, children)
        } else { Seq::empty() }
    }

    pub(super) proof fn split_field(input: Seq<u8>, sep: Option<u8>, cursor: int, start: int, end: int, children: Children)
        requires 0 <= cursor, cursor == 0 || Some(input[cursor]) == sep,
            field_range(input, sep, cursor, start, end),
        ensures field(input, sep, start, end),
            field_words(input, sep, cursor, children) == children(start)+field_words(input, sep, end, children),
    {
        let (s, e) = choose|s: int, e: int| #[trigger] field_range(input, sep, cursor, s, e);
        assert(s == start) by {
            if s < start { assert(Some(input[s]) == sep); } else if start < s { assert(Some(input[start]) == sep); }
        }
        assert(e == end) by {
            if e < end { assert(Some(input[e]) != sep); } else if end < e { assert(Some(input[end]) != sep); }
        }
        if cursor < start { assert(Some(input[start-1]) == sep); }
    }

}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(io).fault() is None, I::plan(frame).list(group as int) == Some((input@, sep)),
    ensures {
        let plan = I::plan(frame);
        let expansion = field_words(input@, sep, 0, plan.children(depth as nat, group as int));
        &&& super::replay::traversal_result::<F,I,_>(old(io), final(io), expansion, result)
        &&& result matches Ok(value) ==> {
            &&& (value is Stage) == changes(expansion)
            &&& exists|log: Seq<Visit>| #[trigger] selection(final(io).registrations(), plan, depth as nat, group as int,
                input@, sep, log, value, *old(invalid_rebase), *final(invalid_rebase))
        }
    },
    decreases depth, 1int,
))]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(80))]
pub(super) fn walk<F, I: Traversal<F>>(
    io: &mut I,
    frame: &F,
    group: usize,
    input: &[u8],
    sep: Option<u8>,
    depth: u8,
    invalid_rebase: &mut bool,
) -> Result<PathEdit, I::Error> {
    proof_decl! {
        let ghost mut log: Seq<Visit> = Seq::empty();
        let ghost children = I::plan(frame).children(depth as nat, group as int);
    }
    let mut cursor = 0;
    let mut changed = false;
    let mut edits = ByteEdits::new(input);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant super::model::registrations_grow(old(io).registrations(), io.registrations()),
            io.bytes_left() <= old(io).bytes_left(), io.fault() is None, I::plan(frame).list(group as int) == Some((input@, sep)),
            children == I::plan(frame).children(depth as nat, group as int),
            prefix(old(io).visits(), io.visits()),
            io.visits()+field_words(input@, sep, cursor as int, children) == old(io).visits()+field_words(input@, sep, 0, children),
            cursor == 0 || cursor == input.len() || Some(input@[cursor as int]) == sep,
            cursor <= input.len(), summary(log, input@, sep).end == cursor,
            summary(log, input@, sep).valid,
            edits.original() == input@, edits.cursor().unwrap_or(0) <= cursor,
            changed ==> edits.cursor() is Some,
            (edits.cursor() is Some) == summary(log, input@, sep).rewritten,
            summary(log, input@, sep).rendered == edits.rendered() +
                input@.subrange(edits.cursor().unwrap_or(0) as int, cursor as int),
            edits.cursor() is None ==> edits.rendered().len() == 0,
            changed == summary(log, input@, sep).staged,
            (changed || changes(field_words(input@, sep, cursor as int, children))) == changes(field_words(input@, sep, 0, children)),
            forall|i: int| 0 <= i < log.len() ==> {
                let v = #[trigger] log[i];
                expected_edit(io.registrations(), I::plan(frame), depth as nat, group as int, v.start as int, input@.subrange(v.start as int, v.end as int), v.result)
            },
            *invalid_rebase == (*old(invalid_rebase) || summary(log, input@, sep).invalid_rebase),
        decreases input.len()-cursor,
    ))]
    loop {
        let Some((start, end)) = next_field(input, sep, cursor) else {
            proof! {
                assert forall|s:int, e:int| !(#[trigger] field_range(input@, sep, cursor as int, s, e)) by {
                    if cursor <= s < input.len() { assert(Some(input@[s]) == sep); }
                }
                let copied = edits.cursor().unwrap_or(0) as int;
                assert(input@.subrange(copied, cursor as int) + input@.skip(cursor as int) =~= input@.skip(copied));
                assert(input@.skip(0) =~= input@);
            }
            let value = match edits.finish() {
                None => PathEdit::Keep,
                Some(text) if changed => PathEdit::Stage(text),
                Some(text) => PathEdit::Rebase(text),
            };
            proof! {
                assert(io.visits() =~= old(io).visits()+field_words(input@, sep, 0, children));
                assert(spelling(value).unwrap_or(input@) =~=
                    summary(log, input@, sep).rendered+input@.skip(cursor as int));
                let plan = I::plan(frame);
                assert(selection(io.registrations(), plan, depth as nat, group as int, input@, sep, log, value, *old(invalid_rebase), *invalid_rebase));
            }
            return Ok(value);
        };
        proof_decl! { let ghost prev = log; let ghost from = cursor; let ghost copied = edits.cursor().unwrap_or(0); }
        proof! {
            split_field(input@, sep, cursor as int, start as int, end as int, children);
            changes_join(children(start as int), field_words(input@, sep, end as int, children));
        }
        proof_decl! { let ghost kept = io.registrations(); }
        let decision = include::visit(io, frame, group, input, start, end, depth);
        proof! { super::model::join_registrations(old(io).registrations(), kept, io.registrations()); }
        let decision = decision?;
        proof! {
            assert((decision is Stage) == changes(children(start as int)));
            assert((changed || (decision is Stage) || changes(field_words(input@, sep, end as int, children))) == changes(field_words(input@, sep, 0, children)));
            log = log.push(Visit { start, end, result: decision });
            assert(log.drop_last() =~= prev);
            assert forall|i: int| 0 <= i < log.len() implies {
                let v = #[trigger] log[i];
                expected_edit(io.registrations(), I::plan(frame), depth as nat, group as int, v.start as int, input@.subrange(v.start as int, v.end as int), v.result)
            } by { if i < prev.len() { assert(prev[i] == log[i]); } }
            assert(input@.subrange(copied as int, from as int) + input@.subrange(from as int, start as int)
                =~= input@.subrange(copied as int, start as int));
            assert(input@.subrange(copied as int, start as int) + input@.subrange(start as int, end as int)
                =~= input@.subrange(copied as int, end as int));
        }
        cursor = end;
        let staged = matches!(decision, PathEdit::Stage(_));
        let value = match decision {
            PathEdit::Keep => continue,
            PathEdit::Rebase(v) | PathEdit::Stage(v) => v,
        };
        if matches!(sep, Some(delimiter) if value.contains(&delimiter)) {
            if staged {
                return Err(io.invalid_path());
            }
            *invalid_rebase = true;
            continue;
        }
        edits.replace(start..end, &value);
        changed |= staged;
    }
}

// The plain-argv owner harness must establish that it never asks to traverse a path.
#[cfg(kani)]
fn no_includes<F, I: Traversal<F>>(
    _: &mut I,
    _: &F,
    _: usize,
    _: &[u8],
    _: Option<u8>,
    _: u8,
    _: &mut bool,
) -> Result<PathEdit, I::Error> {
    unreachable!("the model supplies ordinary argv words")
}
