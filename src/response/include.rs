//! Inspect one field and stage its child frame only after an actual edit.

use super::{
    bounds::IncludeField,
    paths::{PathEdit, child_use},
    replay::{self, Rejection, Traversal},
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).progress().fault is None,
        I::plan(parent).has_list(group as int, input@, I::plan(parent).list(group as int).separator),
        exists|cursor:int| 0 <= cursor && #[trigger] (I::plan(parent).list(group as int).field)(cursor) == Ok(Some(*field)) && field.valid(cursor, input@.len()),
    ensures {
        let expansion = (I::plan(parent).children(depth as nat, group as int))(field.span.start as int,field.filename(input@));
        &&& replay::traversal_result(old(io).progress(), final(io).progress(), expansion.trace, r)
        &&& r matches Ok(decision) ==> {
            let plan = I::plan(parent);
            let child = plan.child(group as int, field.span.start as int);
            &&& super::paths::meaning(decision) == super::paths::field_edit(
                plan, depth as nat, group as int, field.span.start as int, field.filename(input@))
            &&& decision is Stage ==> depth > 0
                && final(io).progress().registrations.contains((child, (depth - 1) as nat))
                && super::model::valid_image(child.source())
        }
    },
    decreases depth, 0int,
))]
pub(super) fn visit<F, I: Traversal<F>>(
    io: &mut I,
    parent: &F,
    group: usize,
    input: &[u8],
    field: &IncludeField,
    depth: u8,
) -> Result<PathEdit, I::Error> {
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
        let plan = I::plan(parent);
        assert(path@ == super::paths::resolved(plan.source().base, field.filename(input@)));
        assert(super::paths::names_field(plan, group as int, start as int, path@));
    }
    let Some(child_depth) = depth.checked_sub(1) else {
        return Err(io.reject(Rejection::Depth(path)));
    };
    proof_decl! { let ghost prior = io.progress().visits; let ghost reads = seq![super::model::Event::Read(I::plan(parent).child(group as int,start as int).address,path@)]; }
    let mut child = io.load(parent, group, start, path)?;
    proof! {
        let tail = I::plan(&child).remaining(child_depth as nat,0).expansion;
        let whole = (I::plan(parent).children(depth as nat,group as int))(start as int,field.filename(input@));
        assert(io.progress().visits =~= prior + reads);
        assert(io.progress().visits + tail.trace =~= prior + whole.trace);
    }
    let result = replay::walk(io, &mut child, child_depth);
    proof! {
        assert forall|i:int| 0 <= i < prior.len() implies io.progress().visits[i] == prior[i] by {
            assert((prior+reads)[i] == prior[i]);
        }
    }
    let changed = if result? { Some(()) } else { None };
    match child_use(changed, io.replaying(parent), rebased) {
        PathEdit::Stage(()) => {
            proof_decl! { let ghost before = io.progress(); let ghost site = (I::plan(&child), child_depth as nat); }
            let staged = io.stage(child, child_depth);
            proof! {
                if staged is Ok {
                    super::model::add_registration(before.registrations,site);
                    if super::model::backed(before.registrations,before.owners) {
                        super::model::register_owner(before.registrations,before.owners,site,io.progress().owners.last());
                    }
                }
                super::model::join_registrations(old(io).progress().registrations,before.registrations,io.progress().registrations);
            }
            Ok(PathEdit::Stage(staged?))
        }
        PathEdit::Rebase(path) => Ok(PathEdit::Rebase(path)),
        PathEdit::Keep => Ok(PathEdit::Keep),
    }
}
