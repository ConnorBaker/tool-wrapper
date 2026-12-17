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
        model::gnu_expansion as gnu_visit,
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
        I::gnu() ==> obs::pending_include(old(io).progress().history,old(io).progress().root_words,field.filename(input@))
            && field.span.start==0 && field.filename(input@).len()>0,
    ensures {
        &&& replay::traversal_result(old(io).progress(), final(io).progress(), r)
        &&& I::gnu() ==> gnu_visit::visit_group(final(io).progress().history.skip(old(io).progress().history.len() as int),
            I::address(parent),group as int,seq![b'@']+field.filename(input@),r is Ok)
        &&& order::child_visit(old(io).progress().history,
            final(io).progress().history.skip(old(io).progress().history.len() as int),
            replay::occurrence::<F,I>(parent,depth as nat),
            group as int,field.span.start as int,field.filename(input@),
            match r { Ok(value) => Some(super::paths::meaning(value)), Err(_) => None })
        &&& obs::keys(final(io).progress().history).no_duplicates()
        &&& obs::grows(old(io).progress().history,final(io).progress().history,
            obs::subtree(I::address(parent).push((group as int,field.span.start as int))))
        &&& I::gnu() ==> !I::file_relative()
        &&& r matches Ok(decision) ==> {
            let at = I::address(parent);
            let place = at.push((group as int,field.span.start as int));
            let log = final(io).progress().history;
            let spelling = field.filename(input@);
            let child_trace = log.skip(old(io).progress().history.len() as int);
            &&& obs::admissible(log,old(io).progress().history.len() as int,|word:Seq<u8>| I::ordinary(word))
            &&& (!I::file_relative() ==> !(decision is Rebase))
            &&& ((decision is Stage) == obs::edited(child_trace))
            &&& decision matches PathEdit::Stage(path) ==> log.len()>0 &&
                (log.last() matches Reply::Stage(reg) && reg.address == place && reg.image.path == path@ && path.len() > 0)
            &&& !(decision is Stage) ==> !(log.last() matches Reply::Stage(reg) && reg.address == place)
            &&& depth > 0 && child_trace.len() > 0
            &&& replay::gnu_rewrite::<F,I>() && I::replay_mode(parent) ==> {
                let actual=seq![b'@']+match decision { PathEdit::Stage(word) | PathEdit::Rebase(word) => word@, PathEdit::Keep => spelling };
                gnu_visit::rewrite_group(child_trace,at,group as int,actual,depth as nat)
            }
        }
    },
    decreases depth, 0int,
))]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(90))]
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
        let ghost parent_address = I::address(parent);
        let ghost at = parent_address.push((group as int,field.span.start as int));
        let ghost here = replay::occurrence::<F,I>(parent,depth as nat);
        let ghost prior_state = io.progress();
        let ghost region = obs::subtree(at);
        let ghost replaying = I::replay_mode(parent);
        let ghost spelling = field.filename(input@);
        let ghost operand=seq![b'@']+spelling;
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
        assert(!I::file_relative() ==> path@ == spelling);
        assert(base == super::paths::directory(here.relative,here.source));
        assert(super::paths::rebase_value(rebased) == if base is Some && !super::load::absolute_path(spelling) { Some(path@) } else { None });
    }
    let Some(child_depth) = depth.checked_sub(1) else {
        proof! {
            let suffix = io.progress().history.skip(prior_state.history.len() as int);
            assert(suffix =~= Seq::<Reply>::empty());
            assert(order::child_visit(prior_state.history,suffix,here,group as int,field.span.start as int,spelling,None)) by {
                reveal(order::child_visit);
            }
            gnu_visit::quiet(suffix,I::address(parent),group as int,operand);
        }
        return Err(io.reject(Rejection::Depth(path)));
    };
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
            assert(suffix[0] == Reply::Read(at,path@,None));
            gnu_visit::quiet(suffix,parent_address,group as int,operand);
            assert(order::child_visit(prior_state.history,suffix,here,group as int,field.span.start as int,spelling,None)) by {
                reveal(order::child_visit);
            }
        }
        let groups = obs::group_suffix(at,0);
        obs::preserve_fresh(prior_state.history,io.progress().history,|k:obs::Key| k == key,region,groups);
    }
    let mut child = loaded?;
    proof_decl! { let ghost original_args = I::argv(&child);
    let ghost data = I::input(&child)->Some_0; }
    proof! {
        assert(at.len() > 0);
        assert(data.prepared == original_args);
        assert(entered.last() == Reply::Read(at,path@,Some(data)));
        assert(obs::source(entered,io.progress().root_words,at) == Some(original_args));
        assert(obs::origin(entered,at) == Some(data.source));
    }
    let result = replay::walk(io, &mut child, child_depth);
    proof_decl! {
        let ghost append = io.progress().history;
        let ghost body = append.skip(entered.len() as int);
        let ghost suffix = append.skip(prior_state.history.len() as int);
        let ghost child_here = order::Occurrence { at, source:Some(data.source), depth:child_depth as nat, ..here };
    }
    proof! {
        let groups = obs::group_suffix(at,0);
        assert(at =~= here.at.push((group as int,field.span.start as int)));
        assert(child_here.depth == (here.depth - 1) as nat);
        obs::combine(prior_state.history,entered,append,region,groups);
        if body.len() > 0 { assert(groups(append.last().key())); }
        else { assert(append == entered); }
        assert(!(append.last() matches Reply::Stage(reg) && reg.address==at));
        order::step_suffix(prior_state.history,entered,append,prior_state.history.len() as int);
        assert(entered =~= prior_state.history.push(entered.last()));
        assert(suffix =~= seq![entered.last()]+body);
        assert(suffix[0] == Reply::Read(at,path@,Some(data)));
        assert(super::load::opened(data,here.relative,path@));
        assert(append =~= entered+body);
        assert(order::walk_prefix(entered,body,child_here,original_args,
            if result is Ok { order::FrameEnd::At(original_args.len() as int,I::argv(&child)) } else { order::FrameEnd::Cut }));
        if I::gnu() {
            assert(at =~= parent_address.push((group as int,0)));
            assert(path@ == spelling && operand.skip(1) =~= spelling);
            assert(obs::gnu_reply(entered,prior_state.root_words,entered.last()));
            assert(crate::quoting::tujob_gnu::decoded(data.contents,data.decoded));
            assert(data.prepared == data.decoded);
            assert(gnu_visit::visit_fold(body,at,data.prepared,result is Ok));
            if result!=Ok(true) {
                gnu_visit::descend(entered.last(),body,None,parent_address,group as int,None,result is Ok,result is Ok);
            }
            assert(obs::fresh(body,|key:obs::Key| key.0 == at && (key.1==obs::Site::Read || key.1==obs::Site::Stage))) by {
                assert forall|i:int| 0<=i<body.len() implies groups(#[trigger] body[i].key()) by {
                    assert(append[entered.len()+i] == body[i]);
                }
            }
            if replay::gnu_rewrite::<F,I>() && replaying && result==Ok(false) {
                gnu_visit::descend(entered.last(),body,None,parent_address,group as int,Some(depth as nat),true,true);
            }
        }
        obs::edited_reply(entered.last());
        obs::edited_join(seq![entered.last()],body);
        if result != Ok(true) {
            let choice = if result is Ok {
                Some(super::paths::use_child(None::<Seq<u8>>,replaying,super::paths::rebase_value(rebased)))
            } else { None };
            assert(suffix.subrange(1,suffix.len() as int) =~= body);
            assert(!obs::edited(body) || result is Err);
            if result is Ok {
                order::forget_words(entered,body,child_here,data.prepared,data.prepared.len() as int,I::argv(&child));
            }
            assert(order::child_visit(prior_state.history,suffix,here,group as int,field.span.start as int,spelling,choice)) by {
                reveal(order::child_visit);
            }
        }
        if result is Ok {
            obs::join_admissible(entered,append,prior_state.history.len() as int,|word:Seq<u8>| I::ordinary(word));
        }
    }
    let changed = if result? { Some(()) } else { None };
    match child_use(changed, io.replaying(parent), rebased) {
        PathEdit::Stage(()) => {
            proof_decl! { let ghost before = io.progress(); let ghost rewritten=I::argv(&child); }
            proof! {
                assert(result == Ok(true));
                assert(before.history == append);
                assert(before.history.take(entered.len() as int) =~= entered);
                assert(!render::missed(before.history,at,entered.len() as int));
                assert(before.history[entered.len()-1] == entered.last());
                assert(obs::origin(entered,at) == Some(data.source));
                assert(order::ledger_closed(before.history,entered.len() as int,at,original_args,
                    child_depth as nat,!I::file_relative(),replaying,rewritten)) by { reveal(order::ledger_closed); }
                assert(replay::staged_arguments(before.history,entered.len() as int,
                    I::address(&child),I::source_path(&child)->Some_0,I::argv(&child),child_depth as nat,!I::file_relative(),replaying)) by {
                    reveal(replay::staged_arguments);
                }
            }
            let staged = io.stage(
                child,
                child_depth,
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(entered.len() as int)),
            );
            proof! {
                let groups = obs::group_suffix(at,0);
                let key = (at,obs::Site::Stage);
                let only = |k:obs::Key| k == key;
                obs::preserve_fresh(prior_state.history,entered,|k:obs::Key| k == (at,obs::Site::Read),region,only);
                obs::preserve_fresh(entered,before.history,groups,only,only);
                obs::recorded(before.history,io.progress().history,key,region);
                let reply = io.progress().history.last();
                let body = before.history.skip(entered.len() as int);
                if staged is Ok {
                    obs::join_admissible(before.history,io.progress().history,prior_state.history.len() as int,|word:Seq<u8>| I::ordinary(word));
                }
                if body.len() > 0 { assert(groups(before.history.last().key())); }
                let complete = io.progress().history;
                let suffix = complete.skip(prior_state.history.len() as int);
                assert(suffix =~= seq![entered.last()]+body+seq![reply]);
                assert(body.push(reply) =~= body+seq![reply]);
                if I::gnu() {
                    gnu_visit::descend(entered.last(),body,Some(reply),parent_address,group as int,None,true,staged is Ok);
                    assert(gnu_visit::visit_group(suffix,parent_address,group as int,operand,staged is Ok));
                }
                obs::edited_reply(reply);
                obs::edited_join(body,seq![reply]);
                obs::edited_join(seq![entered.last()],body.push(reply));
                obs::append(before.history,reply);
                obs::combine(prior_state.history,before.history,io.progress().history,region,region);
                if staged is Ok {
                    let registered = reply->Stage_0;
                    assert(registered.image.words==rewritten);
                    if replay::gnu_rewrite::<F,I>() && replaying {
                        assert(crate::quoting::gnu_represents(registered.image.bytes,registered.image.words));
                        gnu_visit::descend(entered.last(),body,Some(reply),parent_address,group as int,Some(depth as nat),true,true);
                        assert(gnu_visit::rewrite_group(suffix,parent_address,group as int,
                            seq![b'@']+registered.image.path,depth as nat));
                    }
                    let owner = io.progress().owners.last();
                    if super::model::backed(before.registrations(),before.owners) {
                        super::model::register_owner(before.registrations(),before.owners,registered,owner);
                    }
                }
                let choice = match &staged { Ok(path) => Some(PathEdit::Stage(path@)), Err(_) => None };
                assert(suffix[0] == entered.last() && suffix.last() == reply);
                assert(suffix.subrange(1,suffix.len() as int-1) =~= body);
                assert(prior_state.history.push(suffix[0]) =~= entered);
                assert(prior_state.history.push(suffix[0])+body =~= before.history);
                order::forget_words(entered,body,child_here,data.prepared,data.prepared.len() as int,rewritten);
                assert(order::child_visit(prior_state.history,suffix,here,group as int,field.span.start as int,spelling,choice)) by {
                    reveal(order::child_visit);
                }
            }
            Ok(PathEdit::Stage(staged?))
        }
        PathEdit::Rebase(path) => Ok(PathEdit::Rebase(path)),
        PathEdit::Keep => Ok(PathEdit::Keep),
    }
}
