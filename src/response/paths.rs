//! Visit each nonempty field once and preserve the delimiters in its source spelling.

#[cfg(verus_keep_ghost)]
use super::{
    bounds::IncludeField,
    model::{Address, Children, Event, Plan, Trace, changes, changes_join},
    replay::prefix,
};
use super::{include, replay::Traversal};
use crate::byte_edits::ByteEdits;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(super) enum PathEdit {
    Keep,
    Rebase(Vec<u8>),
    Stage(Vec<u8>),
}

verus! {
    pub(super) type Fields = spec_fn(int) -> Result<Option<IncludeField>,()>;
    pub(super) type Encoder = spec_fn(Seq<u8>) -> Option<Seq<u8>>;

    pub(super) struct Visit {
        pub field: IncludeField, pub result: PathEdit,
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

    spec fn record(s: Summary, v: Visit, input: Seq<u8>, fields:Fields, encode:Encoder) -> Summary {
        let f = v.field;
        let cut = fields(s.end) == Ok(Some(f)) && f.valid(s.end,input.len());
        let edit = v.result;
        let value = match spelling(edit) { Some(v) => encode(v), None => None };
        Summary {
            end: f.next as int,
            valid: s.valid && cut && (edit is Stage ==> value is Some),
            staged: s.staged || edit is Stage,
            rewritten: s.rewritten || value is Some,
            invalid_rebase: s.invalid_rebase || (edit is Rebase && value is None),
            rendered: match value {
                Some(bytes) => crate::byte_edits::splice(input.len(), s.rendered, f.span.start as int, f.span.end as int, bytes),
                None => s.rendered,
            },
        }
    }

    pub(super) closed spec fn summary(log: Seq<Visit>, input: Seq<u8>, fields:Fields, encode:Encoder) -> Summary
    {
        log.fold_left(Summary { end:0, valid:true, staged:false, rewritten:false, invalid_rebase:false, rendered:input },
            |s:Summary,v:Visit| record(s,v,input,fields,encode))
    }

}

verus! {
    pub(super) open spec fn resolved(base: Option<Seq<u8>>, spelling: Seq<u8>) -> Seq<u8> {
        match base {
            Some(dir) if !super::load::absolute_path(spelling) => crate::unix_path::prefix(dir) + spelling,
            _ => spelling,
        }
    }

    pub(super) open spec fn expected_edit(kept: super::model::Registrations, plan: Plan, depth: nat, group: int, start: int, word: Seq<u8>, edit: PathEdit) -> bool {
        if changes((plan.children(depth, group))(start,word)) {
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
        let s = summary(log, bytes, (plan.source().fields)(group), (plan.source().encode_file)(group));
        &&& plan.list(group) == Some((bytes,sep)) && s.valid
        &&& ((plan.source().fields)(group))(s.end) == Ok(None)
        &&& forall|i: int| 0 <= i < log.len() ==> {
            let v = #[trigger] log[i];
            expected_edit(kept, plan, depth, group, v.field.span.start as int, v.field.filename(bytes), v.result)
        }
        &&& output == if s.rewritten { (plan.source().prefix)(group) + s.rendered }
            else { original }
    }

    pub(super) open spec fn selection(kept: super::model::Registrations, plan: Plan, depth: nat, group: int, bytes: Seq<u8>,
        sep: Option<u8>, log: Seq<Visit>, value: PathEdit, before: bool, after: bool) -> bool {
        let s = summary(log, bytes, (plan.source().fields)(group), (plan.source().encode_file)(group));
        let source = plan.source();
        let original = source.argv[(source.group)(group)->Some_0.0 - 1];
        let output = match spelling(value) { Some(text) => (source.prefix)(group) + text, None => original };
        &&& renders(kept, plan, depth, group, bytes, sep, log, original, output)
        &&& (spelling(value) is Some) == s.rewritten && (value is Stage) == s.staged
        &&& spelling(value).unwrap_or(bytes) == s.rendered
        &&& after == (before || s.invalid_rebase)
    }

    pub(super) open spec fn names_field(plan: Plan, group: int, start: int, path: Seq<u8>) -> bool {
        plan.list(group) matches Some((bytes, _)) && exists|cursor:int|
            #[trigger] ((plan.source().fields)(group))(cursor) matches Ok(Some(f)) && 0 <= cursor && f.valid(cursor, bytes.len())
                && start == f.span.start && path == resolved(plan.source().base, f.filename(bytes))
    }

    // Only valid, advancing fields contribute child visits. A parser fault or
    // malformed span ends the possible prefix before that child can be opened.
    pub(super) open spec fn field_words(site:(Address,int),fields:Fields, input:Seq<u8>, cursor:int, children:Children) -> Trace
        decreases input.len()-cursor,
    {
        seq![Event::NextField(site.0,site.1,cursor)] + match fields(cursor) {
            Ok(Some(f)) if 0 <= cursor && f.valid(cursor,input.len()) =>
                children(f.span.start as int,f.filename(input)) + field_words(site,fields,input,f.next as int,children),
            _ => Seq::empty(),
        }
    }

}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(io).fault() is None, I::plan(frame).list(group as int) == Some((input@, sep)),
    ensures {
        let plan = I::plan(frame);
        let expansion = field_words((plan.address, group as int), (plan.source().fields)(group as int), input@, 0, plan.children(depth as nat, group as int));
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
        let ghost site = (I::plan(frame).address, group as int);
        let ghost fields = (I::plan(frame).source().fields)(group as int);
        let ghost encode = (I::plan(frame).source().encode_file)(group as int);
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
            io.visits()+field_words(site, fields, input@, cursor as int, children) == old(io).visits()+field_words(site, fields, input@, 0, children),
            site == (I::plan(frame).address, group as int),
            fields == (I::plan(frame).source().fields)(group as int), encode == (I::plan(frame).source().encode_file)(group as int),
            cursor <= input.len(), summary(log, input@, fields, encode).end == cursor,
            summary(log, input@, fields, encode).valid,
            edits.original() == input@, edits.cursor().unwrap_or(0) <= cursor,
            changed ==> edits.cursor() is Some,
            (edits.cursor() is Some) == summary(log, input@, fields, encode).rewritten,
            edits.value() == summary(log, input@, fields, encode).rendered,
            edits.cursor() is None ==> edits.value() == input@,
            changed == summary(log, input@, fields, encode).staged,
            (changed || changes(field_words(site, fields, input@, cursor as int, children))) == changes(field_words(site, fields, input@, 0, children)),
            forall|i: int| 0 <= i < log.len() ==> {
                let v = #[trigger] log[i];
                expected_edit(io.registrations(), I::plan(frame), depth as nat, group as int, v.field.span.start as int, v.field.filename(input@), v.result)
            },
            *invalid_rebase == (*old(invalid_rebase) || summary(log, input@, fields, encode).invalid_rebase),
        decreases input.len()-cursor,
    ))]
    loop {
        proof_decl! { let ghost request = seq![Event::NextField(site.0,site.1,cursor as int)]; let ghost prior = io.visits(); }
        proof! { super::model::no_word(request[0]); }
        let Some(field) = io.next_file(frame, group, input, sep, cursor)? else {
            let value = match edits.finish() {
                None => PathEdit::Keep,
                Some(text) if changed => PathEdit::Stage(text),
                Some(text) => PathEdit::Rebase(text),
            };
            proof! {
                assert(field_words(site,fields,input@,cursor as int,children) =~= request);
                assert(io.visits() =~= old(io).visits()+field_words(site, fields, input@, 0, children));
                assert(spelling(value).unwrap_or(input@) =~=
                    summary(log, input@, fields, encode).rendered);
                let plan = I::plan(frame);
                assert(selection(io.registrations(), plan, depth as nat, group as int, input@, sep, log, value, *old(invalid_rebase), *invalid_rebase));
            }
            return Ok(value);
        };
        if !field.in_bounds(cursor, input.len()) {
            return Err(io.invalid_span(frame));
        }
        let start = field.span.start;
        let end = field.span.end;
        proof_decl! { let ghost prev = log; }
        proof! {
            let head = children(start as int,field.filename(input@));
            let tail = field_words(site,fields,input@,field.next as int,children);
            changes_join(head,tail);
            changes_join(request,head+tail);
            assert(io.visits() =~= prior+request);
            assert(io.visits()+head+tail =~= prior+field_words(site,fields,input@,cursor as int,children));
        }
        proof_decl! { let ghost kept = io.registrations(); }
        let decision = include::visit(io, frame, group, input, &field, depth);
        proof! { super::model::join_registrations(old(io).registrations(), kept, io.registrations()); }
        let decision = decision?;
        proof! {
            assert((decision is Stage) == changes(children(start as int, field.filename(input@))));
            assert((changed || (decision is Stage) || changes(field_words(site, fields, input@, field.next as int, children))) == changes(field_words(site, fields, input@, 0, children)));
            log = log.push(Visit { field, result: decision });
            assert(log.drop_last() =~= prev);
            assert forall|i: int| 0 <= i < log.len() implies {
                let v = #[trigger] log[i];
                expected_edit(io.registrations(), I::plan(frame), depth as nat, group as int, v.field.span.start as int, v.field.filename(input@), v.result)
            } by { if i < prev.len() { assert(prev[i] == log[i]); } }
        }
        cursor = field.next;
        let staged = matches!(decision, PathEdit::Stage(_));
        let value = match decision {
            PathEdit::Keep => continue,
            PathEdit::Rebase(v) | PathEdit::Stage(v) => v,
        };
        let Some(value) = io.encode_file(frame, group, value, sep) else {
            if staged {
                return Err(io.invalid_path());
            }
            *invalid_rebase = true;
            continue;
        };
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
