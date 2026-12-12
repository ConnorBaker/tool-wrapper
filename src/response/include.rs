//! Inspect one field and stage its child frame only after an actual edit.

use super::{
    bounds::IncludeField,
    paths::{PathEdit, child_use},
    replay::{self, Rejection, Traversal},
};
#[cfg(verus_keep_ghost)]
use {
    super::{
        chronology as order,
        observations::{self as obs, Reply},
        render,
    },
    vstd::prelude::*,
};

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).progress().ready(), old(io).progress().input_origin is Some,
        obs::keys(old(io).progress().history).no_duplicates(),
        super::paths::requested(old(io).progress().history,I::file_relative()),
        I::source_path(parent) == obs::origin(old(io).progress().history,I::address(parent)),
        super::paths::request(old(io).progress().history,I::file_relative()) == Some((
            I::address(parent).push((group as int,field.span.start as int)),
            super::paths::resolved(super::paths::directory(I::file_relative(),I::source_path(parent)),field.filename(input@)))),
        render::fields(old(io).progress().history,I::address(parent),group as int,input@).field == Some(*field),
        render::fields(old(io).progress().history,I::address(parent),group as int,input@).stage is None,
        !render::fields(old(io).progress().history,I::address(parent),group as int,input@).opened,
        obs::fresh(old(io).progress().history,obs::subtree(I::address(parent).push((group as int,field.span.start as int)))),
        field.valid(0, input@.len()),
        I::gnu() ==> obs::pending_include(old(io).progress().history,old(io).progress().root_words,field.filename(input@)),
    ensures {
        &&& replay::traversal_result(old(io).progress(), final(io).progress(), r)
        &&& order::child(final(io).progress().history.skip(old(io).progress().history.len() as int),
            I::address(parent).push((group as int,field.span.start as int)),depth as nat,!I::file_relative(),I::replay_mode(parent),field.filename(input@),r is Ok)
        &&& render::staged_since(old(io).progress().history,final(io).progress().history,I::encoding())
        &&& obs::keys(final(io).progress().history).no_duplicates()
        &&& super::paths::requested(final(io).progress().history,I::file_relative())
        &&& obs::grows(old(io).progress().history,final(io).progress().history,
            obs::subtree(I::address(parent).push((group as int,field.span.start as int))))
        &&& I::gnu() ==> !I::file_relative()
        &&& r matches Ok(decision) ==> {
            let at = I::address(parent);
            let child = at.push((group as int,field.span.start as int));
            let log = final(io).progress().history;
            let before = render::fields(old(io).progress().history,at,group as int,input@);
            let spelling = field.filename(input@);
            let base = I::base_path(parent);
            let path = super::paths::resolved(base,spelling);
            let child_trace = log.skip(old(io).progress().history.len() as int);
            &&& obs::admissible(log,old(io).progress().history.len() as int,|word:Seq<u8>| I::ordinary(word))
            &&& (!I::file_relative() ==> !(decision is Rebase))
            &&& ((decision is Stage) == obs::edited(child_trace))
            &&& decision matches PathEdit::Stage(path) ==> log.len()>0 &&
                (log.last() matches Reply::Stage(reg) && reg.address == child && reg.image.path == path@ && path.len() > 0)
            &&& render::fields(log,at,group as int,input@) == render::Fields {
                opened: true, stage: match decision { PathEdit::Stage(path) => Some(path@), _ => None }, ..before
            }
            &&& depth > 0
            &&& obs::lookup(log,(child,obs::Site::Read)) matches Some(Reply::Read(_,p,Some(_))) && p == path
            &&& if let Some(Reply::Read(_,_,Some(data))) = obs::lookup(log,(child,obs::Site::Read)) {
                let child_args = render::arguments(log,child,data.prepared);
                let rebased = if base is Some && !super::load::absolute_path(spelling) { Some(path) } else { None };
                &&& render::complete(log,child,data.prepared)
                &&& match super::paths::use_child(if child_args.changed { Some(()) } else { None },I::replay_mode(parent),rebased) {
                    PathEdit::Stage(()) => obs::lookup(log,(child,obs::Site::Stage)) matches Some(Reply::Stage(item))
                        && super::paths::meaning(decision) == PathEdit::Stage(item.image.path),
                    PathEdit::Rebase(path) => super::paths::meaning(decision) == PathEdit::Rebase(path),
                    PathEdit::Keep => decision is Keep,
                }
            } else { false }
        }
    },
    decreases depth, 0int,
))]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(40))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
pub(super) fn visit<F, I: Traversal<F>>(
    io: &mut I,
    parent: &F,
    group: usize,
    input: &[u8],
    field: &IncludeField,
    depth: u8,
) -> Result<PathEdit, I::Error> {
    proof_decl! {
        let ghost at = I::address(parent).push((group as int,field.span.start as int));
        let ghost cwd = !I::file_relative();
        let ghost replaying = I::replay_mode(parent);
        let ghost spelling = field.filename(input@);
    }
    let start = field.span.start;
    let original = match &field.decoded {
        Some(path) => path.as_slice(),
        None => &input[start..field.span.end],
    };
    proof! { if I::file_relative() { super::paths::rooted(io.progress().history,I::address(parent)); } }
    let rebased = crate::unix_path::rebase(I::base(parent), original);
    let path = match &rebased {
        Some(path) => path.as_slice(),
        None => original,
    };
    proof! {
        let base = I::base_path(parent);
        assert(original@ == spelling);
        assert(path@ == super::paths::resolved(base,spelling));
        assert(cwd ==> path@ == spelling);
        assert(super::paths::rebase_value(rebased) == if base is Some && !super::load::absolute_path(spelling) { Some(path@) } else { None });
    }
    let Some(child_depth) = depth.checked_sub(1) else {
        proof! {
            let suffix = io.progress().history.skip(old(io).progress().history.len() as int);
            assert(suffix =~= Seq::<Reply>::empty());
            order::rejected_read(suffix,at,depth as nat,cwd,replaying,spelling);
        }
        return Err(io.reject(Rejection::Depth(path)));
    };
    proof_decl! { let ghost prior_state = io.progress(); }
    proof_decl! {
        let ghost parent_address = I::address(parent);
        let ghost region = obs::subtree(at);
    }
    let loaded = io.load(parent, group, start, path);
    proof! {
        let key = (at,obs::Site::Read);
        obs::fresh_subset(prior_state.history,region,|k:obs::Key| k == key);
        obs::recorded(prior_state.history,io.progress().history,key,region);
        render::no_stage(prior_state.history,io.progress().history,I::encoding());
        super::paths::append(prior_state.history,io.progress().history,I::file_relative());
        obs::lookup_observed(io.progress().history,io.progress().history.len()-1);
        let suffix = io.progress().history.skip(prior_state.history.len() as int);
        assert(suffix =~= seq![io.progress().history.last()]);
        if loaded is Err {
            order::rejected_read(suffix,at,depth as nat,cwd,replaying,spelling);
        }
        render::append(prior_state.history,parent_address,group as int,input@,io.progress().history.last());
        let groups = obs::group_suffix(at,0);
        obs::fresh_subset(prior_state.history,region,groups);
        obs::preserve_fresh(prior_state.history,io.progress().history,|k:obs::Key| k == key,groups);
    }
    let mut child = loaded?;
    proof_decl! { let ghost entered = io.progress().history; let ghost original_args = I::argv(&child);
    let ghost data = I::input(&child)->Some_0; }
    proof! {
        assert(at.len() > 0);
        assert(obs::source(entered,io.progress().root_words,at) == Some(original_args));
    }
    let result = replay::walk(io, &mut child, child_depth);
    proof! {
        let groups = obs::group_suffix(at,0);
        let append = io.progress().history;
        assert(at =~= parent_address.push((group as int,field.span.start as int)));
        render::elsewhere(entered,append,parent_address,group as int,input@,at);
        obs::lookup_prefix(entered,append,(at,obs::Site::Read));
        render::join_stages(prior_state.history,entered,append,I::encoding());
        obs::widen(entered,append,groups,region);
        obs::combine(prior_state.history,entered,io.progress().history,region);
        let body = append.skip(entered.len() as int);
        if body.len() > 0 { assert(groups(append.last().key())); }
        if !(replaying && result == Ok(true)) {
            order::close_child(entered.last(),body,None,at,depth as nat,cwd,replaying,spelling,result is Ok);
        }
        order::step_suffix(prior_state.history,entered,append,prior_state.history.len() as int);
        assert(append.skip(prior_state.history.len() as int) =~= seq![entered.last()]+body);
        obs::edited_join(seq![entered.last()],body);
        if result is Ok {
            obs::join_admissible(entered,append,prior_state.history.len() as int,|word:Seq<u8>| I::ordinary(word));
        }
    }
    let changed = if result? { Some(()) } else { None };
    match child_use(changed, io.replaying(parent), rebased) {
        PathEdit::Stage(()) => {
            proof_decl! { let ghost before = io.progress(); }
            proof! { obs::edited_suffix(before.history,entered.len() as int); }
            let staged = io.stage(child, child_depth);
            proof! {
                let groups = obs::group_suffix(at,0);
                let key = (at,obs::Site::Stage);
                let only = |k:obs::Key| k == key;
                obs::fresh_subset(prior_state.history,region,only);
                obs::preserve_fresh(prior_state.history,entered,|k:obs::Key| k == (at,obs::Site::Read),only);
                obs::preserve_fresh(entered,before.history,groups,only);
                obs::recorded(before.history,io.progress().history,key,region);
                super::paths::append(before.history,io.progress().history,I::file_relative());
                obs::lookup_observed(io.progress().history,io.progress().history.len()-1);
                obs::lookup_prefix(before.history,io.progress().history,(at,obs::Site::Read));
                render::other_groups(before.history,io.progress().history,at,only);
                render::stable_arguments(before.history,io.progress().history,at,original_args,only);
                let reply = io.progress().history.last();
                let body = before.history.skip(entered.len() as int);
                if staged is Ok {
                    obs::join_admissible(before.history,io.progress().history,prior_state.history.len() as int,|word:Seq<u8>| I::ordinary(word));
                }
                if body.len() > 0 { assert(groups(before.history.last().key())); }
                order::close_child(entered.last(),body,Some(reply),at,depth as nat,cwd,replaying,spelling,staged is Ok);
                let complete = io.progress().history;
                assert(complete.skip(prior_state.history.len() as int) =~= seq![entered.last()]+body.push(reply));
                assert(body.push(reply) =~= body+seq![reply]);
                obs::edited_join(body,seq![reply]);
                obs::edited_join(seq![entered.last()],body.push(reply));
                render::append(before.history,parent_address,group as int,input@,reply);
                obs::append(before.history,reply);
                obs::combine(prior_state.history,before.history,io.progress().history,region);
                if staged is Ok {
                    let registered = reply->Stage_0;
                    let owner = io.progress().owners.last();
                    let done = io.progress().history;
                    assert(done.take(before.history.len() as int) =~= before.history);
                    assert(render::stage_image(done,before.history.len() as int,I::encoding()));
                    if super::model::backed(before.registrations(),before.owners) {
                        super::model::register_owner(before.registrations(),before.owners,registered,owner);
                    }
                }
                assert(render::staged_since(before.history,io.progress().history,I::encoding()));
                render::join_stages(prior_state.history,before.history,io.progress().history,I::encoding());
            }
            Ok(PathEdit::Stage(staged?))
        }
        PathEdit::Rebase(path) => Ok(PathEdit::Rebase(path)),
        PathEdit::Keep => Ok(PathEdit::Keep),
    }
}
