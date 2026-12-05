//! Visit each nonempty field once and preserve the delimiters in its source spelling.

#[cfg(verus_keep_ghost)]
use super::{
    bounds::IncludeField,
    model::{Event, Expansion, Plan, Registrations},
    replay::prefix,
};
use super::{
    include,
    replay::{Rejection, Traversal},
};
use crate::byte_edits::ByteEdits;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(super) enum PathEdit<P = Vec<u8>, S = P> {
    Keep,
    Rebase(P),
    Stage(S),
}

// A branch selection supplies the path to preserve or requests staging a child.
#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(use_child), open))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == use_child(changed, replay, rebased),
        (r is Stage) == (changed is Some),
        (r is Rebase) == (changed is None && replay && rebased is Some),
        r matches PathEdit::Rebase(path) ==> rebased == Some(path),
        r matches PathEdit::Stage(child) ==> changed == Some(child),
))]
pub(super) fn child_use<P, S>(
    changed: Option<S>,
    replay: bool,
    rebased: Option<P>,
) -> PathEdit<P, S> {
    match (changed, replay, rebased) {
        (Some(child), _, _) => PathEdit::Stage(child),
        (None, true, Some(path)) => PathEdit::Rebase(path),
        _ => PathEdit::Keep,
    }
}

verus! {
    pub(super) type Fields = spec_fn(int) -> Result<Option<IncludeField>,()>;
    pub(super) type Encoder = spec_fn(Seq<u8>) -> Option<Seq<u8>>;

    pub(super) struct List {
        pub input: Seq<u8>,
        pub separator: Option<u8>,
        pub field: Fields,
        pub encode: Encoder,
    }

    impl List {
        pub(super) open spec fn describes(self, input: Seq<u8>, separator: Option<u8>) -> bool {
            self.input == input && self.separator == separator
        }
    }

    pub(super) open spec fn meaning(edit: PathEdit) -> PathEdit<Seq<u8>> {
        match edit { PathEdit::Keep => PathEdit::Keep, PathEdit::Rebase(v) => PathEdit::Rebase(v@), PathEdit::Stage(v) => PathEdit::Stage(v@) }
    }

    pub(super) open spec fn resolved(base: Option<Seq<u8>>, spelling: Seq<u8>) -> Seq<u8> {
        match base {
            Some(dir) if !super::load::absolute_path(spelling) => crate::unix_path::prefix(dir) + spelling,
            _ => spelling,
        }
    }

    pub(super) open spec fn field_edit(plan: Plan, depth: nat, group: int, start: int, word: Seq<u8>) -> PathEdit<Seq<u8>>
        decreases depth, 1int,
    {
        let changed = (plan.children(depth, group))(start,word).changed;
        edit_path(plan, group, start, word, changed)
    }

    pub(super) open spec fn edit_path(plan: Plan, group: int, start: int, word: Seq<u8>, changed: bool) -> PathEdit<Seq<u8>> {
        let base = plan.source().base;
        let rebased = if base is Some && !super::load::absolute_path(word) { Some(resolved(base, word)) } else { None };
        match use_child(if changed { Some(()) } else { None }, plan.replay, rebased) {
            PathEdit::Stage(()) => PathEdit::Stage(plan.child(group,start).source().image.path),
            PathEdit::Rebase(path) => PathEdit::Rebase(path),
            PathEdit::Keep => PathEdit::Keep,
        }
    }

    pub(super) open spec fn argument(edit: PathEdit<Seq<u8>>, prefix: Seq<u8>, original: Seq<u8>) -> Seq<u8> {
        match edit { PathEdit::Keep => original, PathEdit::Rebase(word) | PathEdit::Stage(word) => prefix + word }
    }

    pub(super) open spec fn names_field(plan: Plan, group: int, start: int, path: Seq<u8>) -> bool {
        let list = plan.list(group);
        plan.has_list(group, list.input, list.separator) && exists|cursor:int| #[trigger] (list.field)(cursor) matches Ok(Some(f))
            && 0 <= cursor && f.valid(cursor, list.input.len())
            && start == f.span.start && path == resolved(plan.source().base, f.filename(list.input))
    }

    pub(super) struct Splice { pub start: int, pub end: int, pub replacement: Seq<u8> }

    pub(super) open spec fn render(input: Seq<u8>, edits: Seq<Splice>) -> Seq<u8> {
        edits.fold_left(input, |before: Seq<u8>, e: Splice|
            crate::byte_edits::splice(input.len(), before, e.start, e.end, e.replacement))
    }

    pub(super) struct ListRun {
        pub expansion: Expansion,
        pub edits: Seq<Splice>,
        pub owners: Registrations,
        pub admitted: bool,
    }

    impl ListRun {
        pub(super) open spec fn edit(self, input: Seq<u8>) -> PathEdit<Seq<u8>> {
            if self.expansion.changed { PathEdit::Stage(render(input, self.edits)) }
            else if self.edits.len() > 0 { PathEdit::Rebase(render(input, self.edits)) }
            else { PathEdit::Keep }
        }
    }

    // Each field contributes its ordered effects, optional splice, and owner.
    pub(super) open spec fn fields(plan: Plan, depth: nat, group: int, cursor: int) -> ListRun
        decreases depth, 2int, plan.list(group).input.len() - cursor,
    {
        let list = plan.list(group);
        let first = Expansion::event(Event::NextField(plan.address, group, cursor));
        match (list.field)(cursor) {
            Ok(Some(f)) if 0 <= cursor && f.valid(cursor, list.input.len()) => {
                let start = f.span.start as int;
                let word = f.filename(list.input);
                let child = (plan.children(depth, group))(start, word);
                let replacement = edit_path(plan, group, start, word, child.changed);
                let bytes = match replacement {
                    PathEdit::Keep => None,
                    PathEdit::Rebase(v) | PathEdit::Stage(v) => (list.encode)(v),
                };
                let rest = fields(plan, depth, group, f.next as int);
                let site = plan.child(group, start);
                let missed_rebase = replacement is Rebase && bytes is None;
                ListRun {
                    expansion: first.then(Expansion { missed_rebase, ..child }).then(rest.expansion),
                    edits: match bytes {
                        Some(replacement) => seq![Splice { start, end: f.span.end as int, replacement }] + rest.edits,
                        None => rest.edits,
                    },
                    owners: if replacement is Stage { rest.owners.insert((site, (depth - 1) as nat)) } else { rest.owners },
                    admitted: rest.admitted && (replacement is Stage ==> bytes is Some && depth > 0 && super::model::valid_image(site.source())),
                }
            }
            field => ListRun { expansion: first, edits: Seq::empty(), owners: Set::empty(), admitted: field == Ok(None) },
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(io).progress().fault is None, I::plan(frame).has_list(group as int, input@, sep),
    ensures {
        let run = fields(I::plan(frame), depth as nat, group as int, 0);
        &&& super::replay::traversal_result(old(io).progress(), final(io).progress(), run.expansion.trace, result)
        &&& result matches Ok((value, invalid_rebase)) ==> {
            &&& run.admitted && run.owners.subset_of(final(io).progress().registrations)
            &&& meaning(value) == run.edit(input@)
            &&& invalid_rebase == run.expansion.missed_rebase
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
) -> Result<(PathEdit, bool), I::Error> {
    proof_decl! {
        let ghost plan = I::plan(frame);
        let ghost start = fields(plan, depth as nat, group as int, 0);
        let ghost suffix = |i: int| fields(plan, depth as nat, group as int, i);
        let ghost mut rendered: Seq<Splice> = Seq::empty();
    }
    let mut cursor = 0;
    let mut changed = false;
    let mut invalid_rebase = false;
    let mut edits = ByteEdits::new(input);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant super::model::registrations_grow(old(io).progress().registrations, io.progress().registrations),
            io.progress().bytes_left <= old(io).progress().bytes_left, io.progress().fault is None,
            plan == I::plan(frame), plan.has_list(group as int, input@, sep),
            start == suffix(0), suffix == (|i: int| fields(plan, depth as nat, group as int, i)),
            prefix(old(io).progress().visits, io.progress().visits),
            io.progress().visits + suffix(cursor as int).expansion.trace == old(io).progress().visits + start.expansion.trace,
            cursor <= input.len(), edits.original() == input@, edits.cursor().unwrap_or(0) <= cursor,
            (edits.cursor() is Some) == (rendered.len() > 0), changed ==> edits.cursor() is Some,
            edits.value() == render(input@, rendered), rendered + suffix(cursor as int).edits == start.edits,
            (changed || suffix(cursor as int).expansion.changed) == start.expansion.changed,
            (invalid_rebase || suffix(cursor as int).expansion.missed_rebase) == start.expansion.missed_rebase,
            start.admitted == suffix(cursor as int).admitted,
            start.owners.subset_of(io.progress().registrations.union(suffix(cursor as int).owners)),
        decreases input.len()-cursor,
    ))]
    loop {
        proof_decl! { let ghost prior = io.progress(); let ghost current = suffix(cursor as int); }
        let Some(field) = io.next_file(frame, group, input, sep, cursor)? else {
            let value = match edits.finish() {
                None => PathEdit::Keep,
                Some(text) if changed => PathEdit::Stage(text),
                Some(text) => PathEdit::Rebase(text),
            };
            proof! {
                assert(current.expansion.trace =~= seq![Event::NextField(plan.address,group as int,cursor as int)]);
                assert(io.progress().visits =~= old(io).progress().visits + start.expansion.trace);
                assert(rendered =~= start.edits);
            }
            return Ok((value, invalid_rebase));
        };
        if !field.in_bounds(cursor, input.len()) {
            return Err(io.reject(Rejection::InvalidSpan(frame)));
        }
        let start_byte = field.span.start;
        let end_byte = field.span.end;
        proof_decl! {
            let ghost request = seq![Event::NextField(plan.address,group as int,cursor as int)];
            let ghost child = (plan.children(depth as nat, group as int))(start_byte as int, field.filename(input@));
            let ghost rest = suffix(field.next as int);
            let ghost kept = io.progress().registrations;
        }
        proof! {
            assert(io.progress().visits =~= prior.visits + request);
            assert(io.progress().visits + child.trace + rest.expansion.trace =~= prior.visits + current.expansion.trace);
        }
        let decision = include::visit(io, frame, group, input, &field, depth);
        proof! { super::model::join_registrations(old(io).progress().registrations, kept, io.progress().registrations); }
        let decision = decision?;
        cursor = field.next;
        let staged = matches!(decision, PathEdit::Stage(_));
        let decoded = match decision {
            PathEdit::Keep => continue,
            PathEdit::Rebase(v) | PathEdit::Stage(v) => v,
        };
        let Some(value) = io.encode_file(frame, group, decoded, sep) else {
            if staged {
                return Err(io.reject(Rejection::InvalidPath));
            }
            invalid_rebase = true;
            continue;
        };
        edits.replace(start_byte..end_byte, &value);
        changed |= staged;
        proof! {
            let prev = rendered;
            rendered = prev.push(Splice { start: start_byte as int, end: end_byte as int, replacement: value@ });
            assert(rendered.drop_last() =~= prev);
            assert(rendered + rest.edits =~= prev + current.edits);
        }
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
) -> Result<(PathEdit, bool), I::Error> {
    unreachable!("the model supplies ordinary argv words")
}
