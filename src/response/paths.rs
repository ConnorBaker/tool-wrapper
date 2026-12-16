//! Visit each nonempty field once and preserve the delimiters in its source spelling.

#[cfg(verus_keep_ghost)]
use super::replay::prefix;
use super::{
    include,
    replay::{Rejection, Traversal},
};
use crate::byte_edits::ByteEdits;
#[cfg(verus_keep_ghost)]
use {
    super::{
        chronology::{self as order, ListEnd},
        model::Address,
        observations::{self as obs, History, Reply},
        render,
    },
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

    pub(super) open spec fn directory(relative:bool,source:Option<Seq<u8>>) -> Option<Seq<u8>> {
        match source {
            Some(path) if relative => crate::path_coordinates::parent_bytes(path),
            _ => None,
        }
    }

    pub(super) open spec fn operand(log:History,at:Address,group:int) -> Option<(Seq<u8>,Option<u8>)> {
        match obs::lookup(log,(at,obs::Site::Group(group))) {
            Some(Reply::Group(_,_,Some((_,_,obs::Shape::Fields(input,sep))))) => Some((input,sep)),
            _ => None,
        }
    }

    // Before opening, the last field selects a child of this occurrence.
    // Use its decoded filename or the original operand slice. A relative
    // grammar resolves it against the file actually read by the parent.
    pub(super) open spec fn request(log:History,relative:bool) -> Option<(Address,Seq<u8>)> {
        if log.len() == 0 { None }
        else if let Reply::Field(at,group,cursor,Ok(Some(field))) = log.last() {
            match operand(log,at,group) {
                Some((input,_)) if field.valid(cursor,input.len()) => Some((
                    at.push((group,field.span.start as int)),
                    resolved(directory(relative,obs::origin(log,at)),field.filename(input)),
                )),
                _ => None,
            }
        } else { None }
    }

    #[verifier::opaque]
    pub(super) open spec fn follows(log:History,reply:Reply,relative:bool) -> bool {
        match reply {
            Reply::Read(at,path,data) => request(log,relative) == Some((at,path))
                && (data matches Some(input) ==> super::load::opened(input,relative,path)),
            _ => true,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(io).progress().ready(), old(io).progress().input_origin is Some,
        obs::keys(old(io).progress().history).no_duplicates(),
        operand(old(io).progress().history,I::address(frame),group as int) == Some((input@,sep)),
        I::source_path(frame) == obs::origin(old(io).progress().history,I::address(frame)),
        I::file_relative() ==> (I::source_path(frame) matches Some(path) ==> super::load::absolute_path(path)),
        obs::source(old(io).progress().history,old(io).progress().root_words,I::address(frame)) is Some,
        obs::fresh(old(io).progress().history,obs::field_suffix(I::address(frame),group as int,0)),
        I::gnu() ==> (obs::original(old(io).progress().history,old(io).progress().root_words,I::address(frame),group as int)
            matches Some(raw) && obs::gnu_include(raw) && raw.skip(1) == input@ && sep is None),
    ensures {
        &&& super::replay::traversal_result(old(io).progress(), final(io).progress(), result)
        &&& order::fields_trace(final(tree)@) == final(io).progress().history.skip(old(io).progress().history.len() as int)
        &&& order::fields_valid(final(tree)@,
            I::address(frame),depth as nat,!I::file_relative(),I::replay_mode(frame),group as int,input@,0,if result is Ok { ListEnd::Done } else { ListEnd::Cut })
        &&& obs::keys(final(io).progress().history).no_duplicates()
        &&& obs::grows(old(io).progress().history, final(io).progress().history,
            obs::field_suffix(I::address(frame),group as int,0))
        &&& result matches Ok((value, invalid_rebase)) ==> {
            &&& super::replay::group_end(final(io).progress().history,I::address(frame))
            &&& (I::gnu() ==> !invalid_rebase)
            &&& obs::admissible(final(io).progress().history,old(io).progress().history.len() as int,|word:Seq<u8>| I::ordinary(word))
            &&& ((value is Stage) == obs::edited(final(io).progress().history.skip(old(io).progress().history.len() as int)))
            &&& meaning(value) == render::file_edits(final(tree)@,input@).edit
            &&& invalid_rebase == render::file_edits(final(tree)@,input@).missed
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
    #[cfg(verus_keep_ghost)] tree: &mut Ghost<order::Fields>,
) -> Result<(PathEdit, bool), I::Error> {
    proof_decl! {
        let ghost at = I::address(frame);
        let ghost base = io.progress().history.len() as int;
        let ghost lane = obs::field_suffix(at,group as int,0);
        let ghost initial = io.progress();
        let ghost raw = obs::original(initial.history,initial.root_words,at,group as int);
    }
    let mut cursor = 0;
    let mut changed = false;
    let mut invalid_rebase = false;
    let mut edits = ByteEdits::new(input);
    proof! {
        reveal(order::fields_valid);
        reveal(render::file_edits);
        *tree = Ghost(order::empty_fields());
        assert(io.progress().history.skip(base) =~= Seq::<Reply>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant old(io).progress().registrations().subset_of(io.progress().registrations()),
            super::replay::keeps_owners(old(io).progress(),io.progress()),
            io.progress().bytes_left <= old(io).progress().bytes_left, io.progress().fault is None,
            at == I::address(frame), base == old(io).progress().history.len(), initial == old(io).progress(),
            io.progress().root_words == initial.root_words,
            operand(initial.history,at,group as int) == Some((input@,sep)),
            I::source_path(frame) == obs::origin(initial.history,at),
            I::file_relative() ==> (I::source_path(frame) matches Some(path) ==> super::load::absolute_path(path)),
            obs::source(initial.history,initial.root_words,at) is Some,
            I::gnu() ==> (raw matches Some(word) && obs::gnu_include(word) && word.skip(1) == input@ && sep is None),
            I::gnu() ==> obs::original(io.progress().history,initial.root_words,at,group as int) == raw,
            obs::admissible(io.progress().history,base,|word:Seq<u8>| I::ordinary(word)),
            order::fields_trace(tree@) == io.progress().history.skip(base),
            order::fields_valid(tree@,at,depth as nat,!I::file_relative(),I::replay_mode(frame),group as int,input@,0,ListEnd::At(cursor as int)),
            obs::keys(io.progress().history).no_duplicates(),
            lane == obs::field_suffix(at,group as int,0),
            obs::grows(old(io).progress().history,io.progress().history,lane),
            obs::fresh(io.progress().history,obs::field_suffix(at,group as int,cursor as int)),
            prefix(old(io).progress().visits(), io.progress().visits()),
            cursor <= input.len(), edits.original() == input@, edits.cursor().unwrap_or(0) <= cursor,
            edits.cursor() is None ==> !changed && edits.value() == input@,
            I::gnu() ==> !invalid_rebase,
            changed == obs::edited(io.progress().history.skip(base)),
            render::file_edits(tree@,input@) == (render::FieldEdits {
                edit: if changed { PathEdit::Stage(edits.value()) }
                    else if edits.cursor() is Some { PathEdit::Rebase(edits.value()) } else { PathEdit::Keep },
                missed: invalid_rebase,
            }),
        decreases input.len()-cursor,
    ))]
    loop {
        proof_decl! { let ghost prior = io.progress(); }
        proof! {
            obs::settles(initial.history,prior.history,lane,(at,obs::Site::Group(group as int)));
            obs::preserve_source(initial.history,prior.history,initial.root_words,at);
        }
        let next = io.next_file(frame, group, input, sep, cursor);
        proof! {
            let key = (at,obs::Site::Field(group as int,cursor as int));
            let untouched = obs::field_suffix(at,group as int,cursor as int);
            obs::fresh_subset(prior.history,untouched,|k:obs::Key| k == key);
            obs::recorded(prior.history,io.progress().history,key,|k:obs::Key| k == key);
            obs::widen(prior.history,io.progress().history,|k:obs::Key| k == key,lane);
            let log = io.progress().history;
            if I::gnu() { obs::preserve_source(prior.history,log,initial.root_words,at); }
            obs::join_admissible(prior.history,log,base,|word:Seq<u8>| I::ordinary(word));
            obs::combine(old(io).progress().history,prior.history,log,lane);
            obs::settles(initial.history,log,lane,(at,obs::Site::Group(group as int)));
            obs::settles(initial.history,log,lane,(at,obs::Site::Read));
            let single = log.skip(prior.history.len() as int);
            assert(single =~= seq![log.last()]);
            let returned = next;
            if !(returned matches Ok(Some(field)) && field.valid(cursor as int,input@.len())) {
                let end = if next == Ok(None) { ListEnd::Done } else { ListEnd::Cut };
                let fields = record_scan(tree@,io.history().last(),at,depth as nat,!I::file_relative(),
                    I::replay_mode(frame),group as int,input@,cursor as int,end);
                order::step_suffix(prior.history,prior.history,log,base);
                obs::edited_join(prior.history.skip(base),single);
                assert(order::fields_trace(fields) =~= log.skip(base));
                *tree = Ghost(fields);
            }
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
            let ghost scan = io.history().last();
            let ghost prior_cursor = cursor as int;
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
        #[cfg(verus_keep_ghost)]
        let mut child = verus_exec_expr!(Ghost(order::Child::Unentered));
        let decision = include::visit(
            io,
            frame,
            group,
            input,
            &field,
            depth,
            #[cfg(verus_keep_ghost)]
            &mut child,
        );
        proof! {
            let current = io.progress().history;
            obs::widen(scanned,current,child_region,lane);
            if decision is Ok {
                if I::gnu() { obs::preserve_source(scanned,current,initial.root_words,at); }
                obs::join_admissible(scanned,current,base,|word:Seq<u8>| I::ordinary(word));
            }
            obs::combine(old(io).progress().history,scanned,current,lane);
            obs::fresh_subset(prior.history,pending,future);
            obs::preserve_fresh(prior.history,scanned,past_field,future);
            obs::preserve_fresh(scanned,current,child_region,future);
            obs::fresh_subset(prior.history,pending,|k:obs::Key| k == encode_key);
            obs::preserve_fresh(prior.history,scanned,past_field,|k:obs::Key| k == encode_key);
            obs::preserve_fresh(scanned,current,child_region,|k:obs::Key| k == encode_key);
            assert(old(io).progress().registrations().subset_of(io.progress().registrations()));
            let body = current.skip(scanned.len() as int);
            let complete = decision is Ok;
            if body.len() > 0 { assert(child_region(current.last().key())); }
            order::step_suffix(prior.history,scanned,current,base);
            obs::edited_join(seq![scan],body);
            obs::edited_join(prior.history.skip(base),seq![scan]+body);
            if !complete || decision matches Ok(PathEdit::Keep) {
                let entry = order::Field { scan, child:child@, encoded:None };
                let updated = record_field(tree@,entry,at,depth as nat,!I::file_relative(),I::replay_mode(frame),
                    group as int,input@,prior_cursor,complete);
                assert(order::fields_trace(updated) =~= current.skip(base));
                *tree = Ghost(updated);
            }
        }
        let decision = decision?;
        cursor = field.next;
        let staged = matches!(decision, PathEdit::Stage(_));
        let decoded = match decision {
            PathEdit::Keep => continue,
            PathEdit::Rebase(v) | PathEdit::Stage(v) => v,
        };
        proof_decl! { let ghost before_encode = io.progress().history; }
        proof! { obs::settles(initial.history,before_encode,lane,(at,obs::Site::Group(group as int))); }
        let encoded = io.encode_file(frame, group, start_byte, decoded, sep);
        proof! {
            let current = io.progress().history;
            let only = |k:obs::Key| k == encode_key;
            obs::recorded(before_encode,current,encode_key,only);
            obs::widen(before_encode,current,only,lane);
            if I::gnu() { obs::preserve_source(before_encode,current,initial.root_words,at); }
            obs::join_admissible(before_encode,current,base,|word:Seq<u8>| I::ordinary(word));
            obs::combine(old(io).progress().history,before_encode,current,lane);
            obs::preserve_fresh(before_encode,current,only,future);
            let body = current.skip(scanned.len() as int);
            assert(body.drop_last() =~= before_encode.skip(scanned.len() as int));
            assert(body =~= body.drop_last()+seq![current.last()]);
            obs::edited_join(body.drop_last(),seq![current.last()]);
            let complete = !staged || encoded is Some;
            order::step_suffix(prior.history,scanned,current,base);
            obs::edited_join(seq![scan],body);
            obs::edited_join(prior.history.skip(base),seq![scan]+body);
            let entry = order::Field { scan, child:child@, encoded:Some(io.history().last()) };
            let updated = record_field(tree@,entry,at,depth as nat,!I::file_relative(),I::replay_mode(frame),
                group as int,input@,prior_cursor,complete);
            assert(order::fields_trace(updated) =~= current.skip(base));
            *tree = Ghost(updated);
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

verus! {
    proof fn record_scan(fields:order::Fields, scan:Reply, at:Address, depth:nat, cwd:bool,
        replaying:bool, group:int, operand:Seq<u8>, cursor:int, end:ListEnd) -> (out:order::Fields)
        requires order::fields_valid(fields,at,depth,cwd,replaying,group,operand,0,ListEnd::At(cursor)),
            0 <= cursor <= operand.len(),
            scan matches Reply::Field(address,index,offset,result) && address == at && index == group && offset == cursor &&
                match result {
                    Ok(None) => end is Done || end is Cut,
                    Ok(Some(field)) => end is Cut && !field.valid(cursor,operand.len()),
                    Err(_) => end is Cut,
                },
        ensures order::fields_valid(out,at,depth,cwd,replaying,group,operand,0,end),
            order::fields_trace(out) == order::fields_trace(fields) + seq![scan],
            render::file_edits(out,operand) == render::file_edits(fields,operand),
    {
        reveal(order::fields_valid);
        reveal(render::file_edits);
        order::Fields { items:fields.items, tail:order::FieldTail::Scan(scan) }
    }

    proof fn record_field(fields:order::Fields, field:order::Field, at:Address, depth:nat, cwd:bool,
        replaying:bool, group:int, operand:Seq<u8>, cursor:int, complete:bool) -> (out:order::Fields)
        requires order::fields_valid(fields,at,depth,cwd,replaying,group,operand,0,ListEnd::At(cursor)),
            order::field_valid(field,at,depth,cwd,replaying,group,operand,cursor,complete),
        ensures order::fields_valid(out,at,depth,cwd,replaying,group,operand,0,
                if complete { ListEnd::At(order::field_next(field)) } else { ListEnd::Cut }),
            order::fields_trace(out) == order::fields_trace(fields)+order::field_trace(field),
            render::file_edits(out,operand) == if complete {
                render::file_edits(fields,operand).apply(operand,field)
            } else { render::file_edits(fields,operand) },
    {
        reveal(order::fields_valid);
        reveal(render::file_edits);
        assert(fields.tail is Pending);
        assert(order::field_cursor(fields.items,0,fields.items.len() as int) == cursor);
        if complete {
            let items = fields.items.push(field);
            assert forall|i:int| 0 <= i < items.len() implies order::field_valid(#[trigger] items[i],
                at,depth,cwd,replaying,group,operand,order::field_cursor(items,0,i),true) by {
                if i < fields.items.len() {
                    assert(items[i] == fields.items[i]);
                    assert(order::field_cursor(items,0,i) == order::field_cursor(fields.items,0,i));
                    assert(order::field_valid(fields.items[i],at,depth,cwd,replaying,group,operand,
                        order::field_cursor(fields.items,0,i),true));
                } else {
                    assert(items[i] == field);
                    assert(order::field_cursor(items,0,i) == cursor);
                }
            };
            order::field_items_trace_push(fields.items,field);
            render::append_field(fields,operand,field);
            assert(order::field_cursor(items,0,items.len() as int) == order::field_next(field));
            order::Fields { items, tail:order::FieldTail::Pending }
        } else {
            order::Fields { items:fields.items, tail:order::FieldTail::Cut(field) }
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
