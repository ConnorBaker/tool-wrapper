//! Visit each nonempty field once and preserve the delimiters in its source spelling.

use super::{
    include,
    replay::{Failure, Frame, Rejection, Traversal},
};
use crate::byte_edits::ByteEdits;
#[cfg(verus_keep_ghost)]
use {
    super::{
        chronology::{self as order, End, Work},
        model::Address,
        observations::{self as obs, History, Reply},
        render,
    },
    vstd::prelude::*,
};

pub(super) enum PathEdit<P = Vec<u8>> {
    Keep,
    Rebase(P),
    Stage(P),
}

verus! {
    spec fn pending(edits:&ByteEdits<'_>,changed:bool) -> order::Edit {
        if changed { PathEdit::Stage(edits.value()) }
        else if edits.cursor() is Some { PathEdit::Rebase(edits.value()) }
        else { PathEdit::Keep }
    }

    pub(super) open spec fn unchanged(rebased:Option<Seq<u8>>) -> PathEdit<Seq<u8>> {
        match rebased {Some(path) => PathEdit::Rebase(path), None => PathEdit::Keep}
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
        operand(old(io).progress().history,Frame::address(frame),group as int) == Some((input@,sep)),
        Frame::path(frame) == obs::origin(old(io).progress().history,Frame::address(frame)),
        I::file_relative() ==> (Frame::path(frame) matches Some(path) ==> super::load::absolute_path(path)),
        obs::source(old(io).progress().history,old(io).progress().root_words,Frame::address(frame)) is Some,
        obs::fresh(old(io).progress().history,obs::field_suffix(Frame::address(frame),group as int,0)),
    ensures {
        let before=old(io).progress().history;
        let log=final(io).progress().history;
        let here=super::replay::occurrence::<I>(frame,depth as nat);
        &&& super::replay::traversal_result(old(io).progress(), final(io).progress(), result)
        &&& order::segment(log.skip(before.len() as int),here,Work::Fields(group as int,input@),
            match result { Ok((edit,_)) => End::Done(meaning(edit)), Err(_) => End::Cut })
        &&& obs::keys(final(io).progress().history).no_duplicates()
        &&& obs::grows(old(io).progress().history, final(io).progress().history,
            obs::field_suffix(Frame::address(frame),group as int,0))
        &&& result matches Ok((value, invalid_rebase)) ==> {
            let log=final(io).progress().history;
            let at=Frame::address(frame);
            &&& super::replay::group_end(log,at)
            &&& log.last() matches Reply::Field(address,index,_,Ok(None)) && address==at && index==group
            &&& (!I::file_relative() ==> !(value is Rebase))
            &&& obs::admissible(log,old(io).progress().history.len() as int,|word:Seq<u8>| I::ordinary(word))
            &&& ((value is Stage) == obs::edited(log.skip(old(io).progress().history.len() as int)))
            &&& invalid_rebase == render::missed(log,at,before.len() as int)
        }
    },
    decreases depth, 1int,
))]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(80))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
pub(super) fn walk<I: Traversal>(
    io: &mut I,
    frame: &Frame<'_>,
    group: usize,
    input: &[u8],
    sep: Option<u8>,
    depth: u8,
) -> Result<(PathEdit, bool), Failure> {
    proof_decl! {
        let ghost at = Frame::address(frame);
        let ghost initial = io.progress();
        let ghost base = initial.history.len() as int;
        let ghost lane = obs::field_suffix(at,group as int,0);
        let ghost work=Work::Fields(group as int,input@);
        let ghost here=super::replay::occurrence::<I>(frame,depth as nat);
    }
    let mut cursor = 0;
    let mut changed = false;
    let mut invalid_rebase = false;
    let mut edits = ByteEdits::new(input);
    proof! {
        assert(io.progress().history.skip(base) =~= Seq::<Reply>::empty());
        assert(order::segment(io.progress().history.skip(base),here,work,End::Scan(0,PathEdit::Keep))) by { reveal(order::segment); }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant initial == old(io).progress(), at == Frame::address(frame),
            base == initial.history.len(), lane == obs::field_suffix(at,group as int,0),
            here == super::replay::occurrence::<I>(frame,depth as nat),
            work == Work::Fields(group as int,input@),
            operand(initial.history,at,group as int) == Some((input@,sep)),
            obs::source(initial.history,initial.root_words,at) is Some,
            Frame::path(frame) == obs::origin(initial.history,at),
            I::file_relative() ==> (Frame::path(frame) matches Some(path) ==> super::load::absolute_path(path)),
            initial.input_origin is Some, io.progress().input_origin == initial.input_origin,
            io.progress().bytes_left <= initial.bytes_left, io.progress().fault is None,
            io.progress().root_words == initial.root_words,
            obs::admissible(io.progress().history,base,|word:Seq<u8>| I::ordinary(word)),
            order::segment(io.progress().history.skip(base),here,work,End::Scan(cursor as int,pending(&edits,changed))),
            obs::keys(io.progress().history).no_duplicates(),
            obs::grows(initial.history,io.progress().history,lane),
            obs::fresh(io.progress().history,obs::field_suffix(at,group as int,cursor as int)),
            cursor <= input.len(), edits.original() == input@, edits.cursor().unwrap_or(0) <= cursor,
            edits.cursor() is None ==> !changed && edits.value() == input@,
            !I::file_relative() && !changed ==> edits.cursor() is None,
            changed == obs::edited(io.progress().history.skip(base)),
            invalid_rebase == render::missed(io.progress().history,at,base),
        decreases input.len()-cursor,
    ))]
    loop {
        proof_decl! {
            let ghost prior = io.progress();
            let ghost previous = pending(&edits,changed);
            let ghost scan_start = End::Scan(cursor as int,previous);
        }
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
            let log = io.progress().history;
            render::preserve_missed(prior.history,log,at,base,|k:obs::Key| k == key);
            obs::join_admissible(prior.history,log,base,|word:Seq<u8>| I::ordinary(word));
            obs::combine(initial.history,prior.history,log,lane,|k:obs::Key| k == key);
            obs::settles(initial.history,log,lane,(at,obs::Site::Group(group as int)));
            obs::settles(initial.history,log,lane,(at,obs::Site::Read));
            let single = log.skip(prior.history.len() as int);
            assert(single =~= seq![log.last()]);
            let returned = next;
            if returned is Err || (returned matches Ok(Some(field)) && !field.valid(cursor as int,input@.len())) {
                order::append(initial.history,prior.history,log,here,work,scan_start,End::Cut);
            }
        }
        let Some(field) = next? else {
            proof! {
                let log = io.progress().history;
                assert(log.last() == Reply::Field(at,group as int,cursor as int,Ok(None)));
                obs::edited_reply(log.last());
                order::step_suffix(prior.history,prior.history,log,base);
                order::append(initial.history,prior.history,log,here,work,scan_start,End::Done(previous));
            }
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
            let ghost scan = io.progress().history.last();
            let ghost prior_cursor = cursor as int;
            let ghost child_at = at.push((group as int,start_byte as int));
            let ghost child_region = obs::subtree(child_at);
            let ghost field_key = (at,obs::Site::Field(group as int,prior_cursor));
            let ghost past_field = |k:obs::Key| k == field_key;
            let ghost pending = obs::field_suffix(at,group as int,cursor as int);
            let ghost future = obs::field_suffix(at,group as int,field.next as int);
            let ghost encode_key = (at,obs::Site::Encode(group as int,prior_cursor));
        }
        proof! {
            obs::preserve_fresh(prior.history,scanned,past_field,pending,child_region);
            obs::lookup_observed(scanned,scanned.len()-1);
            assert(obs::lookup(scanned,field_key) == Some(Reply::Field(at,group as int,prior_cursor,Ok(Some(field)))));
        }
        let decision = include::visit(io, frame, group, input, &field, depth);
        proof! {
            let current = io.progress().history;
            assert forall|key:obs::Key| #[trigger] child_region(key) implies key.0 != at by {
                assert(child_at.len() <= key.0.len());
            }
            render::preserve_missed(scanned,current,at,base,child_region);
            if decision is Ok {
                obs::join_admissible(scanned,current,base,|word:Seq<u8>| I::ordinary(word));
            }
            obs::combine(initial.history,scanned,current,lane,child_region);
            obs::preserve_fresh(prior.history,scanned,past_field,pending,future);
            obs::preserve_fresh(scanned,current,child_region,future,future);
            obs::preserve_fresh(prior.history,scanned,past_field,pending,|k:obs::Key| k == encode_key);
            obs::preserve_fresh(scanned,current,child_region,|k:obs::Key| k == encode_key,|k:obs::Key| k == encode_key);
            let body = current.skip(scanned.len() as int);
            let complete = decision is Ok;
            if body.len() > 0 { assert(child_region(current.last().key())); }
            order::step_suffix(prior.history,scanned,current,base);
            if !complete || decision matches Ok(PathEdit::Keep) {
                let end=if complete { End::Scan(field.next as int,previous) } else { End::Cut };
                assert(order::item(seq![scan]+body,here,work,scan_start,end)) by {
                    assert(current.skip(prior.history.len() as int) =~= seq![scan]+body);
                    assert((seq![scan]+body).skip(1) =~= body);
                    reveal(order::field_tail);
                    if body.len()>0 { assert(child_at.len()<=body.last().key().0.len()); }
                }
                order::append(initial.history,prior.history,current,here,work,scan_start,end);
            }
        }
        let decision = decision?;
        cursor = field.next;
        let staged = matches!(decision, PathEdit::Stage(_));
        proof_decl! { let ghost child_edit=meaning(decision); }
        proof! { assert(I::file_relative() || staged || decision is Keep); }
        let decoded = match decision {
            PathEdit::Keep => continue,
            PathEdit::Rebase(v) | PathEdit::Stage(v) => v,
        };
        proof_decl! { let ghost before_encode = io.progress().history; let ghost path = decoded@; }
        proof! {
            obs::settles(initial.history,before_encode,lane,(at,obs::Site::Group(group as int)));
            obs::lookup_prefix(scanned,before_encode,field_key);
            assert(render::staged_at(before_encode,child_at,path) == staged);
        }
        let encoded = io.encode_file(
            frame,
            group,
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(prior_cursor)),
            decoded,
            sep,
        );
        proof! {
            let current = io.progress().history;
            let value = match &encoded { Some(bytes) => Some(bytes@), None => None };
            obs::lookup_prefix(before_encode,current,field_key);
            let only = |k:obs::Key| k == encode_key;
            obs::recorded(before_encode,current,encode_key,only);
            render::extend_missed(before_encode,current,at,base);
            assert(render::missed(current,at,before_encode.len() as int) == (encoded is None));
            obs::join_admissible(before_encode,current,base,|word:Seq<u8>| I::ordinary(word));
            obs::combine(initial.history,before_encode,current,lane,only);
            obs::preserve_fresh(before_encode,current,only,future,future);
            let body = current.skip(scanned.len() as int);
            assert(body.drop_last() =~= before_encode.skip(scanned.len() as int));
            assert(body =~= body.drop_last()+seq![current.last()]);
            obs::edited_join(body.drop_last(),seq![current.last()]);
            let complete = !staged || encoded is Some;
            let updated=previous.commit(input@,start_byte as int,end_byte as int,value,staged);
            let end=if complete { End::Scan(field.next as int,updated) } else { End::Cut };
            order::step_suffix(prior.history,scanned,current,base);
            assert(body.drop_last().len()>0 && body.drop_last().last()==before_encode.last());
            assert(render::staged_at(body.drop_last(),child_at,path)==staged);
            assert(child_edit == if staged { PathEdit::Stage(path) } else { PathEdit::Rebase(path) });
            assert(order::item(seq![scan]+body,here,work,scan_start,end)) by {
                assert(current.skip(prior.history.len() as int) =~= seq![scan]+body);
                assert((seq![scan]+body).skip(1) =~= body);
                reveal(order::field_tail);
            }
            order::append(initial.history,prior.history,current,here,work,scan_start,end);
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
fn no_includes<I: Traversal>(
    _: &mut I,
    _: &Frame<'_>,
    _: usize,
    _: &[u8],
    _: Option<u8>,
    _: u8,
) -> Result<(PathEdit, bool), Failure> {
    unreachable!("the model supplies ordinary argv words")
}
