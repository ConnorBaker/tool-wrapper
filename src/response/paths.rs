//! Visit each nonempty field once and preserve the delimiters in its source spelling.

#[cfg(verus_keep_ghost)]
use super::{
    bounds::IncludeField,
    model::{Event, Expansion, Plan, Run},
    replay::prefix,
};
use super::{
    include,
    replay::{Rejection, Traversal},
};
use crate::byte_edits::ByteEdits;
#[cfg(verus_keep_ghost)]
use {
    super::{observations as obs, render},
    vstd::prelude::*,
};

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
    pub(super) type Encoder = spec_fn(int, Seq<u8>) -> Option<Seq<u8>>;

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

    pub(super) open spec fn rebase_value(value: Option<Vec<u8>>) -> Option<Seq<u8>> {
        match value { Some(path) => Some(path@), None => None }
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

    pub(super) open spec fn names_field(plan: Plan, group: int, start: int, path: Seq<u8>) -> bool {
        let list = plan.list(group);
        plan.has_list(group, list.input, list.separator) && exists|cursor:int| #[trigger] (list.field)(cursor) matches Ok(Some(f))
            && 0 <= cursor && f.valid(cursor, list.input.len())
            && start == f.span.start && path == resolved(plan.source().base, f.filename(list.input))
    }

    pub(super) type Edits = Option<spec_fn(Seq<u8>) -> Seq<u8>>;

    pub(super) open spec fn apply(edit: Edits, value: Seq<u8>) -> Seq<u8> {
        match edit { Some(edit) => edit(value), None => value }
    }

    impl Run<Edits> {
        pub(super) open spec fn edit(self, input: Seq<u8>) -> PathEdit<Seq<u8>> {
            if self.expansion.changed { PathEdit::Stage(apply(self.out,input)) }
            else if let Some(edit) = self.out { PathEdit::Rebase(edit(input)) }
            else { PathEdit::Keep }
        }
    }

    // Each field contributes its ordered effects, optional byte transformation, and owner.
    pub(super) open spec fn fields(plan: Plan, depth: nat, group: int, cursor: int) -> Run<Edits>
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
                    PathEdit::Rebase(v) | PathEdit::Stage(v) => (list.encode)(start,v),
                };
                let rest = fields(plan, depth, group, f.next as int);
                let site = plan.child(group, start);
                let missed_rebase = replacement is Rebase && bytes is None;
                Run {
                    expansion: first.then(Expansion { missed_rebase, ..child }).then(rest.expansion),
                    out: match bytes {
                        Some(replacement) => Some(|value| apply(rest.out,
                            crate::byte_edits::splice(list.input.len(),value,start,f.span.end as int,replacement))),
                        None => rest.out,
                    },
                    owners: if replacement is Stage { rest.owners.insert(site.registration((depth - 1) as nat)) } else { rest.owners },
                    admitted: rest.admitted && (replacement is Stage ==> bytes is Some && depth > 0 && super::model::valid_image(site.source())),
                }
            }
            field => Run { expansion: first, ..Run::empty(None,field == Ok(None)) },
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(io).progress().fault is None,
        obs::keys(old(io).progress().history).no_duplicates(),
        obs::fresh(old(io).progress().history,obs::field_suffix(I::address(frame),group as int,0)),
    ensures {
        &&& super::replay::traversal_result(old(io).progress(), final(io).progress(), result)
        &&& render::staged_since(old(io).progress().history,final(io).progress().history,I::encoding())
        &&& obs::keys(final(io).progress().history).no_duplicates()
        &&& obs::grows(old(io).progress().history, final(io).progress().history,
            obs::field_suffix(I::address(frame),group as int,0))
        &&& result matches Ok((value, invalid_rebase)) ==> {
            &&& meaning(value) == render::fields(final(io).progress().history,I::address(frame),group as int,input@).edit()
            &&& invalid_rebase == render::fields(final(io).progress().history,I::address(frame),group as int,input@).missed
            &&& render::fields(final(io).progress().history,I::address(frame),group as int,input@).complete
            &&& render::fields(final(io).progress().history,I::address(frame),group as int,input@).lawful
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
        let ghost at = I::address(frame);
        let ghost lane = obs::field_suffix(at,group as int,0);
    }
    let mut cursor = 0;
    let mut changed = false;
    let mut invalid_rebase = false;
    let mut edits = ByteEdits::new(input);
    proof! { render::untouched(io.progress().history,at,group as int,input@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant old(io).progress().registrations().subset_of(io.progress().registrations()),
            super::replay::keeps_owners(old(io).progress(),io.progress()),
            io.progress().bytes_left <= old(io).progress().bytes_left, io.progress().fault is None,
            at == I::address(frame),
            obs::keys(io.progress().history).no_duplicates(),
            render::staged_since(old(io).progress().history,io.progress().history,I::encoding()),
            lane == obs::field_suffix(at,group as int,0),
            obs::grows(old(io).progress().history,io.progress().history,lane),
            obs::fresh(io.progress().history,obs::field_suffix(at,group as int,cursor as int)),
            prefix(old(io).progress().visits(), io.progress().visits()),
            cursor <= input.len(), edits.original() == input@, edits.cursor().unwrap_or(0) <= cursor,
            changed ==> edits.cursor() is Some,
            render::fields(io.progress().history,at,group as int,input@).cursor == cursor,
            !render::fields(io.progress().history,at,group as int,input@).complete,
            render::fields(io.progress().history,at,group as int,input@).lawful,
            render::fields(io.progress().history,at,group as int,input@).field is Some ==>
                render::fields(io.progress().history,at,group as int,input@).opened,
            render::fields(io.progress().history,at,group as int,input@).describes(
                edits.value(),edits.cursor() is Some,changed,invalid_rebase),
        decreases input.len()-cursor,
    ))]
    loop {
        proof_decl! { let ghost prior = io.progress(); }
        let next = io.next_file(frame, group, input, sep, cursor);
        proof! {
            let key = (at,obs::Site::Field(group as int,cursor as int));
            let untouched = obs::field_suffix(at,group as int,cursor as int);
            obs::fresh_subset(prior.history,untouched,|k:obs::Key| k == key);
            obs::recorded(prior.history,io.progress().history,key,|k:obs::Key| k == key);
            render::no_stage(prior.history,io.progress().history,I::encoding());
            render::join_stages(old(io).progress().history,prior.history,io.progress().history,I::encoding());
            render::append(prior.history,at,group as int,input@,io.progress().history.last());
            obs::widen(prior.history,io.progress().history,|k:obs::Key| k == key,lane);
            obs::combine(old(io).progress().history,prior.history,io.progress().history,lane);
        }
        let Some(field) = next? else {
            let value = match edits.finish() {
                None => PathEdit::Keep,
                Some(text) if changed => PathEdit::Stage(text),
                Some(text) => PathEdit::Rebase(text),
            };
            return Ok((value, invalid_rebase));
        };
        if !field.in_bounds(cursor, input.len()) {
            return Err(io.reject(Rejection::InvalidSpan(frame)));
        }
        let start_byte = field.span.start;
        let end_byte = field.span.end;
        proof_decl! {
            let ghost scanned = io.progress().history;
            let ghost child_region = obs::subtree(at.push((group as int,start_byte as int)));
            let ghost past_field = |k:obs::Key| k == (at,obs::Site::Field(group as int,cursor as int));
            let ghost pending = obs::field_suffix(at,group as int,cursor as int);
            let ghost future = obs::field_suffix(at,group as int,field.next as int);
            let ghost encode_key = (at,obs::Site::Encode(group as int,start_byte as int));
        }
        proof! {
            obs::fresh_subset(prior.history,pending,child_region);
            obs::preserve_fresh(prior.history,scanned,past_field,child_region);
        }
        let decision = include::visit(io, frame, group, input, &field, depth);
        proof! {
            let current = io.progress().history;
            obs::widen(scanned,current,child_region,lane);
            render::join_stages(old(io).progress().history,scanned,current,I::encoding());
            obs::combine(old(io).progress().history,scanned,current,lane);
            obs::fresh_subset(prior.history,pending,future);
            obs::preserve_fresh(prior.history,scanned,past_field,future);
            obs::preserve_fresh(scanned,current,child_region,future);
            obs::fresh_subset(prior.history,pending,|k:obs::Key| k == encode_key);
            obs::preserve_fresh(prior.history,scanned,past_field,|k:obs::Key| k == encode_key);
            obs::preserve_fresh(scanned,current,child_region,|k:obs::Key| k == encode_key);
            assert(old(io).progress().registrations().subset_of(io.progress().registrations()));
        }
        let decision = decision?;
        cursor = field.next;
        let staged = matches!(decision, PathEdit::Stage(_));
        let decoded = match decision {
            PathEdit::Keep => continue,
            PathEdit::Rebase(v) | PathEdit::Stage(v) => v,
        };
        proof_decl! { let ghost before_encode = io.progress().history; }
        let encoded = io.encode_file(frame, group, start_byte, decoded, sep);
        proof! {
            let current = io.progress().history;
            let only = |k:obs::Key| k == encode_key;
            obs::recorded(before_encode,current,encode_key,only);
            render::no_stage(before_encode,current,I::encoding());
            render::join_stages(old(io).progress().history,before_encode,current,I::encoding());
            render::append(before_encode,at,group as int,input@,current.last());
            obs::widen(before_encode,current,only,lane);
            obs::combine(old(io).progress().history,before_encode,current,lane);
            obs::preserve_fresh(before_encode,current,only,future);
        }
        let Some(value) = encoded else {
            if staged {
                return Err(io.reject(Rejection::InvalidPath));
            }
            invalid_rebase = true;
            continue;
        };
        edits.replace(start_byte..end_byte, &value);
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
) -> Result<(PathEdit, bool), I::Error> {
    unreachable!("the model supplies ordinary argv words")
}
