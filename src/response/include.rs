//! Inspect one field and stage its child frame only after an actual edit.

use super::{
    paths::PathEdit,
    replay::{self, Traversal},
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).fault() is None,
        I::plan(parent).list(group as int) matches Some((bytes, sep)) && bytes == input@ &&
            super::paths::field(bytes, sep, start as int, end as int),
    ensures {
        let expansion = (I::plan(parent).children(depth as nat, group as int))(start as int);
        &&& replay::traversal_result::<F,I,_>(old(io), final(io), expansion, r)
        &&& r matches Ok(decision) ==> super::paths::expected_edit(
            final(io).registrations(), I::plan(parent), depth as nat, group as int, start as int, input@.subrange(start as int, end as int), decision)
    },
    decreases depth, 0int,
))]
pub(super) fn visit<F, I: Traversal<F>>(
    io: &mut I,
    parent: &F,
    group: usize,
    input: &[u8],
    start: usize,
    end: usize,
    depth: u8,
) -> Result<PathEdit, I::Error> {
    let original = &input[start..end];
    let rebased = crate::unix_path::rebase(I::base(parent), original);
    let path = match &rebased {
        Some(path) => path.as_slice(),
        None => original,
    };
    proof! {
        let plan = I::plan(parent);
        assert(path@ == super::paths::resolved(plan.source().base, input@.subrange(start as int, end as int)));
        assert(super::paths::names_field(plan, group as int, start as int, path@));
    }
    let Some(child_depth) = depth.checked_sub(1) else {
        return Err(io.depth_error(path));
    };
    let mut child = io.load(parent, group, start, path)?;
    let edited = replay::walk(io, &mut child, child_depth)?;
    if edited {
        proof_decl! { let ghost before = io.registrations(); let ghost site = (I::plan(&child), child_depth as nat); }
        let staged = io.stage(child, child_depth);
        proof! {
            if staged is Ok { super::model::add_registration(before, site); }
            super::model::join_registrations(old(io).registrations(), before, io.registrations());
        }
        return Ok(PathEdit::Stage(staged?));
    }
    match rebased {
        Some(path) if io.replaying(parent) => Ok(PathEdit::Rebase(path)),
        _ => Ok(PathEdit::Keep),
    }
}
