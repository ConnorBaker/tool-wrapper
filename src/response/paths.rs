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
        chronology::{self as order, End, Occurrence},
        model::{Address, gnu_expansion as gnu_visit},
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
        let before=old(io).progress().history;
        let log=final(io).progress().history;
        let here=Occurrence { at:I::address(frame), source:I::source_path(frame), depth:depth as nat,
            relative:I::file_relative(), replay:I::replay_mode(frame) };
        &&& super::replay::traversal_result(old(io).progress(), final(io).progress(), result)
        &&& I::gnu() ==> gnu_visit::visit_group(final(io).progress().history.skip(old(io).progress().history.len() as int),
            I::address(frame),group as int,seq![b'@']+input@,result is Ok)
        &&& order::fields_prefix(before,log.skip(before.len() as int),here,group as int,input@,
            if result is Ok { End::Done } else { End::Cut })
        &&& obs::keys(final(io).progress().history).no_duplicates()
        &&& obs::grows(old(io).progress().history, final(io).progress().history,
            obs::field_suffix(I::address(frame),group as int,0))
        &&& result matches Ok((value, invalid_rebase)) ==> {
            let log=final(io).progress().history;
            let at=I::address(frame);
            let edit=render::ledger_file_edits(log,at,group as int,input@);
            &&& super::replay::gnu_rewrite::<F,I>() && I::replay_mode(frame) ==> gnu_visit::rewrite_group(
                log.skip(old(io).progress().history.len() as int),at,group as int,
                seq![b'@']+edit.replacement().unwrap_or(input@),depth as nat)
            &&& super::replay::group_end(log,at)
            &&& log.last() matches Reply::Field(address,index,_,Ok(None)) && address==at && index==group
            &&& (I::gnu() ==> !invalid_rebase)
            &&& (!I::file_relative() ==> !(value is Rebase))
            &&& obs::admissible(log,old(io).progress().history.len() as int,|word:Seq<u8>| I::ordinary(word))
            &&& ((value is Stage) == obs::edited(log.skip(old(io).progress().history.len() as int)))
            &&& meaning(value) == edit && invalid_rebase == render::missed(log,at,before.len() as int)
        }
    },
    decreases depth, 1int,
))]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(80))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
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
        let ghost base = io.progress().history.len() as int;
        let ghost lane = obs::field_suffix(at,group as int,0);
        let ghost initial = io.progress();
        let ghost raw = obs::original(initial.history,initial.root_words,at,group as int);
        let ghost original_word=seq![b'@']+input@;
        let ghost here=Occurrence { at, source:I::source_path(frame), depth:depth as nat,
            relative:I::file_relative(), replay:I::replay_mode(frame) };
    }
    let mut cursor = 0;
    let mut changed = false;
    let mut invalid_rebase = false;
    let mut edits = ByteEdits::new(input);
    proof! {
        let empty=Seq::<Reply>::empty();
        let unrelated=|key:obs::Key| !lane(key);
        assert(obs::grows(empty,initial.history,unrelated));
        assert forall|key:obs::Key| #[trigger] unrelated(key) implies !render::writes_field(key,at,group as int) by {};
        render::ignore_file_edits(empty,initial.history,unrelated,at,group as int,input@);
        assert(render::ledger_file_edits(empty,at,group as int,input@) == PathEdit::Keep) by {
            reveal(render::ledger_file_edits);
        }
        assert(io.progress().history.skip(base) =~= Seq::<Reply>::empty());
        assert(order::fields_prefix(initial.history,io.progress().history.skip(base),here,group as int,input@,End::At(0))) by {
            reveal(order::fields_prefix);
        }
        gnu_visit::quiet(Seq::<Reply>::empty(),at,group as int,original_word);
        if I::gnu() { assert(raw->Some_0 =~= original_word); }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant old(io).progress().registrations().subset_of(io.progress().registrations()),
            super::replay::keeps_owners(old(io).progress(),io.progress()),
            io.progress().bytes_left <= old(io).progress().bytes_left, io.progress().fault is None,
            io.progress().root_words == initial.root_words,
            I::gnu() ==> obs::original(io.progress().history,initial.root_words,at,group as int) == raw,
            obs::admissible(io.progress().history,base,|word:Seq<u8>| I::ordinary(word)),
            order::fields_prefix(initial.history,io.progress().history.skip(base),here,group as int,input@,End::At(cursor as int)),
            obs::keys(io.progress().history).no_duplicates(),
            obs::grows(old(io).progress().history,io.progress().history,lane),
            obs::fresh(io.progress().history,obs::field_suffix(at,group as int,cursor as int)),
            prefix(old(io).progress().visits(), io.progress().visits()),
            cursor <= input.len(), edits.original() == input@, edits.cursor().unwrap_or(0) <= cursor,
            edits.cursor() is None ==> !changed && edits.value() == input@,
            !I::file_relative() && !changed ==> edits.cursor() is None,
            I::gnu() ==> !invalid_rebase,
            super::replay::gnu_rewrite::<F,I>() && I::replay_mode(frame) && cursor==input@.len() ==> {
                let log=io.progress().history;
                let edit=render::ledger_file_edits(log,at,group as int,input@);
                gnu_visit::rewrite_group(log.skip(base),at,group as int,seq![b'@']+edit.replacement().unwrap_or(input@),depth as nat)
            },
            I::gnu() ==> raw==Some(original_word) && input@.len()>0 && (cursor==0 || cursor==input@.len())
                && (cursor==0 ==> io.progress().history == initial.history)
                && gnu_visit::visit_group(io.progress().history.skip(base),at,group as int,original_word,cursor==input@.len()),
            changed == obs::edited(io.progress().history.skip(base)),
            invalid_rebase == render::missed(io.progress().history,at,base),
            render::ledger_file_edits(io.progress().history,at,group as int,input@) ==
                (if changed { PathEdit::Stage(edits.value()) }
                    else if edits.cursor() is Some { PathEdit::Rebase(edits.value()) } else { PathEdit::Keep }),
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
            let log = io.progress().history;
            render::ignore_file_edits(prior.history,log,|k:obs::Key| k == key,at,group as int,input@);
            render::preserve_missed(prior.history,log,at,base,|k:obs::Key| k == key);
            if I::gnu() { obs::preserve_source(prior.history,log,initial.root_words,at); }
            obs::join_admissible(prior.history,log,base,|word:Seq<u8>| I::ordinary(word));
            obs::combine(old(io).progress().history,prior.history,log,lane,|k:obs::Key| k == key);
            obs::settles(initial.history,log,lane,(at,obs::Site::Group(group as int)));
            obs::settles(initial.history,log,lane,(at,obs::Site::Read));
            let single = log.skip(prior.history.len() as int);
            assert(single =~= seq![log.last()]);
            let returned = next;
            if I::gnu() {
                assert(obs::original(log,initial.root_words,at,group as int) == Some(original_word));
                assert(obs::gnu_reply(log,initial.root_words,log.last()));
                match &next {
                    Ok(Some(field)) => assert(cursor==0 && field.span.start==0 && field.span.end==input@.len()
                        && field.next==input@.len() && field.decoded is None),
                    Ok(None) => assert(cursor==input@.len()),
                    Err(_) => (),
                }
                if !(returned matches Ok(Some(field))) {
                    let body=prior.history.skip(base);
                    assert(log.skip(base) =~= body+single);
                    gnu_visit::carry(body,log.last(),false,at,group as int,original_word,None,
                        cursor==input@.len(),next is Ok);
                    if super::replay::gnu_rewrite::<F,I>() && I::replay_mode(frame) && next == Ok(None) {
                        let actual=seq![b'@']+render::ledger_file_edits(prior.history,at,group as int,input@).replacement().unwrap_or(input@);
                        gnu_visit::carry(body,log.last(),false,at,group as int,actual,Some(depth as nat),true,true);
                    }
                }
            }
            if returned is Err || (returned matches Ok(Some(field)) && !field.valid(cursor as int,input@.len())) {
                append_observed_fields(initial.history,prior.history,log,here,group as int,input@,cursor as int,End::Cut);
            }
        }
        let Some(field) = next? else {
            proof! {
                let log = io.progress().history;
                assert(log.last() == Reply::Field(at,group as int,cursor as int,Ok(None)));
                obs::edited_reply(log.last());
                order::step_suffix(prior.history,prior.history,log,base);
                append_observed_fields(initial.history,prior.history,log,here,group as int,input@,cursor as int,End::Done);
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
            let ghost scan = io.history().last();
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
            if I::gnu() { assert(field.filename(input@) =~= input@); }
            obs::preserve_fresh(prior.history,scanned,past_field,pending,child_region);
            obs::lookup_observed(scanned,scanned.len()-1);
            assert(obs::lookup(scanned,field_key) == Some(Reply::Field(at,group as int,prior_cursor,Ok(Some(field)))));
        }
        let decision = include::visit(io,frame,group,input,&field,depth);
        proof! {
            let current = io.progress().history;
            assert forall|key:obs::Key| #[trigger] child_region(key) implies
                !render::writes_field(key,at,group as int) by {
                assert(child_at.len() <= key.0.len());
            }
            render::ignore_file_edits(scanned,current,child_region,at,group as int,input@);
            assert forall|key:obs::Key| #[trigger] child_region(key) implies key.0 != at by {
                assert(child_at.len() <= key.0.len());
            }
            render::preserve_missed(scanned,current,at,base,child_region);
            if decision is Ok {
                if I::gnu() { obs::preserve_source(scanned,current,initial.root_words,at); }
                obs::join_admissible(scanned,current,base,|word:Seq<u8>| I::ordinary(word));
            }
            obs::combine(old(io).progress().history,scanned,current,lane,child_region);
            obs::preserve_fresh(prior.history,scanned,past_field,pending,future);
            obs::preserve_fresh(scanned,current,child_region,future,future);
            obs::preserve_fresh(prior.history,scanned,past_field,pending,|k:obs::Key| k == encode_key);
            obs::preserve_fresh(scanned,current,child_region,|k:obs::Key| k == encode_key,|k:obs::Key| k == encode_key);
            assert(old(io).progress().registrations().subset_of(io.progress().registrations()));
            let body = current.skip(scanned.len() as int);
            let complete = decision is Ok;
            if body.len() > 0 { assert(child_region(current.last().key())); }
            order::step_suffix(prior.history,scanned,current,base);
            if I::gnu() {
                assert(prior.history == initial.history);
                assert(current.skip(base) =~= seq![scan]+body);
                gnu_visit::carry(body,scan,true,at,group as int,original_word,None,complete,complete);
                if super::replay::gnu_rewrite::<F,I>() && I::replay_mode(frame) {
                    if let Ok(edit) = &decision {
                        let actual=match meaning(*edit) {
                            PathEdit::Keep => original_word,
                            PathEdit::Stage(path) | PathEdit::Rebase(path) => seq![b'@']+path,
                        };
                        gnu_visit::carry(body,scan,true,at,group as int,actual,Some(depth as nat),true,true);
                    }
                }
            }
            if !complete || decision matches Ok(PathEdit::Keep) {
                let end=if complete { End::At(field.next as int) } else { End::Cut };
                assert(order::field_tail(scanned,body,here,group as int,prior_cursor,start_byte as int,field.filename(input@),!complete)) by {
                    reveal(order::field_tail);
                    if body.len()>0 { assert(child_at.len()<=body.last().key().0.len()); }
                }
                let item=current.skip(prior.history.len() as int);
                assert(item =~= seq![scan]+body);
                assert(item.skip(1) =~= body);
                append_observed_fields(initial.history,prior.history,current,here,group as int,input@,prior_cursor,end);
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
            frame, group,
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(prior_cursor)),
            decoded, sep,
        );
        proof! {
            let current = io.progress().history;
            let value = match &encoded { Some(bytes) => Some(bytes@), None => None };
            render::encode_edit(before_encode,at,group as int,prior_cursor,path,value,field,input@);
            obs::lookup_prefix(before_encode,current,field_key);
            let only = |k:obs::Key| k == encode_key;
            obs::recorded(before_encode,current,encode_key,only);
            render::extend_missed(before_encode,current,at,base);
            assert(render::missed(current,at,before_encode.len() as int) == (encoded is None));
            if I::gnu() { obs::preserve_source(before_encode,current,initial.root_words,at); }
            obs::join_admissible(before_encode,current,base,|word:Seq<u8>| I::ordinary(word));
            obs::combine(old(io).progress().history,before_encode,current,lane,only);
            obs::preserve_fresh(before_encode,current,only,future,future);
            let body = current.skip(scanned.len() as int);
            assert(body.drop_last() =~= before_encode.skip(scanned.len() as int));
            assert(body =~= body.drop_last()+seq![current.last()]);
            obs::edited_join(body.drop_last(),seq![current.last()]);
            let complete = !staged || encoded is Some;
            let end=if complete { End::At(field.next as int) } else { End::Cut };
            order::step_suffix(prior.history,scanned,current,base);
            if I::gnu() {
                assert(before_encode.skip(base) =~= seq![scan]+body.drop_last());
                assert(current.skip(base) =~= before_encode.skip(base)+seq![current.last()]);
                gnu_visit::carry(before_encode.skip(base),current.last(),false,
                    at,group as int,original_word,None,true,complete);
                if super::replay::gnu_rewrite::<F,I>() && I::replay_mode(frame) {
                    let before=render::ledger_file_edits(before_encode,at,group as int,input@);
                    let after=render::ledger_file_edits(current,at,group as int,input@);
                    assert(value==Some(path) && staged);
                    assert(field.span.start==0 && field.span.end==input@.len());
                    assert(current =~= before_encode.push(Reply::Encode(at,group as int,prior_cursor,path,value)));
                    assert(after == before.commit(input@,0,input@.len() as int,Some(path),true));
                    rewrite_full_field(before,input@,path);
                    gnu_visit::carry(before_encode.skip(base),current.last(),false,at,group as int,seq![b'@']+path,Some(depth as nat),true,true);
                }
            }
            assert(body.drop_last().len()>0 && body.drop_last().last()==before_encode.last());
            assert(render::staged_at(body.drop_last(),child_at,path)==staged);
            assert(child_edit == if staged { PathEdit::Stage(path) } else { PathEdit::Rebase(path) });
            assert(order::field_tail(scanned,body,here,group as int,prior_cursor,start_byte as int,field.filename(input@),!complete)) by {
                reveal(order::field_tail);
            }
            let item=current.skip(prior.history.len() as int);
            assert(item =~= seq![scan]+body);
            assert(item.skip(1) =~= body);
            append_observed_fields(initial.history,prior.history,current,here,group as int,input@,prior_cursor,end);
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
    proof fn append_observed_fields(initial:History,before:History,after:History,here:Occurrence,
        group:int,input:Seq<u8>,cursor:int,end:End)
        requires prefix(initial,before), prefix(before,after),
            order::fields_prefix(initial,before.skip(initial.len() as int),here,group,input,End::At(cursor)),
            order::scan_tail(before,after.skip(before.len() as int),here,group,input,cursor,end),
        ensures order::fields_prefix(initial,after.skip(initial.len() as int),here,group,input,end),
    {
        let previous=before.skip(initial.len() as int);
        assert(initial+previous =~= before);
        order::step_suffix(before,before,after,initial.len() as int);
        order::append_fields(initial,previous,after.skip(before.len() as int),here,group,input,cursor,end);
    }

    proof fn rewrite_full_field(before:PathEdit<Seq<u8>>,input:Seq<u8>,path:Seq<u8>)
        requires before.replacement() is None,
        ensures before.commit(input,0,input.len() as int,Some(path),true).replacement()==Some(path),
    {
        reveal(crate::byte_edits::splice);
        assert(input.take(0) =~= Seq::<u8>::empty());
        assert(input.skip(input.len() as int) =~= Seq::<u8>::empty());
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
