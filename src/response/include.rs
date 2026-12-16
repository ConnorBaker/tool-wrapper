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
        I::file_relative() ==> (I::source_path(parent) matches Some(path) ==> super::load::absolute_path(path)),
        I::source_path(parent) == obs::origin(old(io).progress().history,I::address(parent)),
        super::paths::request(old(io).progress().history,I::file_relative()) == Some((
            I::address(parent).push((group as int,field.span.start as int)),
            super::paths::resolved(super::paths::directory(I::file_relative(),I::source_path(parent)),field.filename(input@)))),
        obs::fresh(old(io).progress().history,obs::subtree(I::address(parent).push((group as int,field.span.start as int)))),
        field.valid(0, input@.len()),
        I::gnu() ==> obs::pending_include(old(io).progress().history,old(io).progress().root_words,field.filename(input@)),
    ensures {
        &&& replay::traversal_result(old(io).progress(), final(io).progress(), r)
        &&& order::child_trace(final(tree)@) == final(io).progress().history.skip(old(io).progress().history.len() as int)
        &&& order::child_valid(final(tree)@,
            I::address(parent).push((group as int,field.span.start as int)),depth as nat,!I::file_relative(),I::replay_mode(parent),field.filename(input@),r is Ok)
        &&& obs::keys(final(io).progress().history).no_duplicates()
        &&& obs::grows(old(io).progress().history,final(io).progress().history,
            obs::subtree(I::address(parent).push((group as int,field.span.start as int))))
        &&& I::gnu() ==> !I::file_relative()
        &&& r matches Ok(decision) ==> {
            let at = I::address(parent);
            let place = at.push((group as int,field.span.start as int));
            let log = final(io).progress().history;
            let spelling = field.filename(input@);
            let base = I::base_path(parent);
            let path = super::paths::resolved(base,spelling);
            let child_trace = log.skip(old(io).progress().history.len() as int);
            &&& obs::admissible(log,old(io).progress().history.len() as int,|word:Seq<u8>| I::ordinary(word))
            &&& (!I::file_relative() ==> !(decision is Rebase))
            &&& ((decision is Stage) == obs::edited(child_trace))
            &&& decision matches PathEdit::Stage(path) ==> log.len()>0 &&
                (log.last() matches Reply::Stage(reg) && reg.address == place && reg.image.path == path@ && path.len() > 0)
            &&& depth > 0
            &&& final(tree)@ matches order::Child::Loaded(Reply::Read(address,name,Some(data)),walk,staged)
                && address == place && name == path && {
                let child_args = render::frame(*walk,data.prepared);
                let rebased = if base is Some && !super::load::absolute_path(spelling) { Some(path) } else { None };
                &&& child_args.lawful && child_args.next == data.prepared.len() && (child_args.changed ==> !child_args.missed)
                &&& match super::paths::use_child(if child_args.changed { Some(()) } else { None },I::replay_mode(parent),rebased) {
                    PathEdit::Stage(()) => staged matches Some(Reply::Stage(item))
                        && item.address == place && super::paths::meaning(decision) == PathEdit::Stage(item.image.path),
                    PathEdit::Rebase(path) => staged is None && super::paths::meaning(decision) == PathEdit::Rebase(path),
                    PathEdit::Keep => staged is None && decision is Keep,
                }
            }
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
    #[cfg(verus_keep_ghost)] tree: &mut Ghost<order::Child>,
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
            *tree = Ghost(order::Child::Unentered);
            assert(order::child_valid(tree@,at,depth as nat,cwd,replaying,spelling,false)) by {
                reveal(order::child_valid);
            }
            let suffix = io.progress().history.skip(old(io).progress().history.len() as int);
            assert(suffix =~= Seq::<Reply>::empty());
        }
        return Err(io.reject(Rejection::Depth(path)));
    };
    proof_decl! { let ghost prior_state = io.progress(); }
    proof_decl! {
        let ghost parent_address = I::address(parent);
        let ghost region = obs::subtree(at);
    }
    let loaded = io.load(parent, group, start, path);
    proof_decl! { let ghost entered = io.history(); }
    proof! {
        let key = (at,obs::Site::Read);
        obs::fresh_subset(prior_state.history,region,|k:obs::Key| k == key);
        obs::recorded(prior_state.history,io.progress().history,key,region);
        obs::lookup_observed(io.progress().history,io.progress().history.len()-1);
        let suffix = io.progress().history.skip(prior_state.history.len() as int);
        assert(suffix =~= seq![io.progress().history.last()]);
        if loaded is Err {
            *tree = Ghost(order::Child::Refused(entered.last()));
            assert(order::child_valid(tree@,at,depth as nat,cwd,replaying,spelling,false)) by {
                reveal(order::child_valid);
            }
        }
        let groups = obs::group_suffix(at,0);
        obs::fresh_subset(prior_state.history,region,groups);
        obs::preserve_fresh(prior_state.history,io.progress().history,|k:obs::Key| k == key,groups);
    }
    let mut child = loaded?;
    proof_decl! { let ghost original_args = I::argv(&child);
    let ghost data = I::input(&child)->Some_0; }
    proof! {
        assert(at.len() > 0);
        assert(data.prepared == original_args);
        assert(entered.last() == Reply::Read(at,path@,Some(data)));
        assert(obs::source(entered,io.progress().root_words,at) == Some(original_args));
    }
    #[cfg(verus_keep_ghost)]
    let mut child_tree = verus_exec_expr!(Ghost(order::empty_frame()));
    let result = replay::walk(
        io,
        &mut child,
        child_depth,
        #[cfg(verus_keep_ghost)]
        &mut child_tree,
    );
    proof! {
        *tree = Ghost(order::Child::Loaded(entered.last(), Box::new(child_tree@), None));
        let groups = obs::group_suffix(at,0);
        let append = io.progress().history;
        assert(at =~= parent_address.push((group as int,field.span.start as int)));
        obs::widen(entered,append,groups,region);
        obs::combine(prior_state.history,entered,io.progress().history,region);
        let body = append.skip(entered.len() as int);
        if body.len() > 0 { assert(groups(append.last().key())); }
        order::step_suffix(prior_state.history,entered,append,prior_state.history.len() as int);
        assert(append.skip(prior_state.history.len() as int) =~= seq![entered.last()]+body);
        assert(order::child_trace(tree@) =~= append.skip(prior_state.history.len() as int));
        obs::edited_reply(entered.last());
        obs::edited_join(seq![entered.last()],body);
        if result != Ok(true) {
            let complete = result is Ok;
            assert(order::child_valid(tree@,at,depth as nat,cwd,replaying,spelling,complete)) by {
                reveal(order::child_valid);
                reveal(order::frame_valid);
            }
        }
        if result is Ok {
            obs::join_admissible(entered,append,prior_state.history.len() as int,|word:Seq<u8>| I::ordinary(word));
        }
    }
    let changed = if result? { Some(()) } else { None };
    match child_use(changed, io.replaying(parent), rebased) {
        PathEdit::Stage(()) => {
            proof_decl! { let ghost before = io.progress(); }
            proof! {
                reveal(replay::changed_child);
                assert(result == Ok(true));
                assert(before.history.skip(entered.len() as int) == order::frame_trace(child_tree@));
                assert(before.history.take(entered.len() as int) =~= entered);
                assert(before.history[entered.len()-1] == entered.last());
                assert(order::frame_valid(child_tree@,at,data.prepared.len(),child_depth as nat,cwd,replaying,
                    0,order::ArgEnd::At(data.prepared.len() as int)));
                assert(child_tree@.cut is None) by {
                    reveal(order::frame_valid);
                }
                assert(replay::changed_child(entered.last(),child_tree@,
                    I::address(&child), I::source_path(&child)->Some_0, I::argv(&child)));
            }
            let staged = io.stage(
                child,
                child_depth,
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost((entered.len() as int,child_tree@))),
            );
            proof! {
                *tree = Ghost(order::Child::Loaded(entered.last(), Box::new(child_tree@), Some(io.history().last())));
                let groups = obs::group_suffix(at,0);
                let key = (at,obs::Site::Stage);
                let only = |k:obs::Key| k == key;
                obs::fresh_subset(prior_state.history,region,only);
                obs::preserve_fresh(prior_state.history,entered,|k:obs::Key| k == (at,obs::Site::Read),only);
                obs::preserve_fresh(entered,before.history,groups,only);
                obs::recorded(before.history,io.progress().history,key,region);
                let reply = io.progress().history.last();
                let body = before.history.skip(entered.len() as int);
                assert(replay::changed_child(entered.last(),child_tree@,at,data.source,
                    if staged is Ok { reply->Stage_0.image.words }
                    else { render::frame(child_tree@,data.prepared).words }));
                if staged is Ok {
                    obs::join_admissible(before.history,io.progress().history,prior_state.history.len() as int,|word:Seq<u8>| I::ordinary(word));
                }
                if body.len() > 0 { assert(groups(before.history.last().key())); }
                let complete = io.progress().history;
                assert(complete.skip(prior_state.history.len() as int) =~= seq![entered.last()]+body.push(reply));
                assert(body.push(reply) =~= body+seq![reply]);
                assert(order::child_trace(tree@) =~= complete.skip(prior_state.history.len() as int));
                obs::edited_reply(reply);
                obs::edited_join(body,seq![reply]);
                obs::edited_join(seq![entered.last()],body.push(reply));
                obs::append(before.history,reply);
                obs::combine(prior_state.history,before.history,io.progress().history,region);
                if staged is Ok {
                    let registered = reply->Stage_0;
                    let owner = io.progress().owners.last();
                    if super::model::backed(before.registrations(),before.owners) {
                        super::model::register_owner(before.registrations(),before.owners,registered,owner);
                    }
                }
                assert(order::child_valid(tree@,at,depth as nat,cwd,replaying,spelling,staged is Ok)) by {
                    reveal(order::child_valid);
                    reveal(order::frame_valid);
                }
            }
            Ok(PathEdit::Stage(staged?))
        }
        PathEdit::Rebase(path) => Ok(PathEdit::Rebase(path)),
        PathEdit::Keep => Ok(PathEdit::Keep),
    }
}
