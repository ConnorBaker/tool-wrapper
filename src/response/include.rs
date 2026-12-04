//! Inspect one field and stage its child frame only after an actual edit.

use super::{
    bounds::IncludeField,
    paths::PathEdit,
    replay::{self, Traversal},
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).fault() is None,
        I::plan(parent).list(group as int) matches Some((bytes, _)) && bytes == input@,
        exists|cursor:int| 0 <= cursor && #[trigger] ((I::plan(parent).source().fields)(group as int))(cursor) == Ok(Some(*field)) && field.valid(cursor, input@.len()),
    ensures {
        let expansion = (I::plan(parent).children(depth as nat, group as int))(field.span.start as int,field.filename(input@));
        &&& replay::traversal_result::<F,I,_>(old(io), final(io), expansion, r)
        &&& r matches Ok(decision) ==> super::paths::expected_edit(
            final(io).registrations(), I::plan(parent), depth as nat, group as int, field.span.start as int, field.filename(input@), decision)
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
        return Err(io.depth_error(path));
    };
    proof_decl! { let ghost prior = io.visits(); let ghost reads = seq![super::model::Event::Read(I::plan(parent).child(group as int,start as int).address,path@)]; }
    let mut child = io.load(parent, group, start, path)?;
    proof! {
        let tail = I::plan(&child).remaining(child_depth as nat,0);
        super::model::changes_join(reads,tail);
        super::model::no_word(reads[0]);
        let whole = (I::plan(parent).children(depth as nat,group as int))(start as int,field.filename(input@));
        assert(whole == reads + tail);
        assert(io.visits() =~= prior + reads);
        assert(io.visits() + tail =~= prior + whole);
        assert(super::model::changes(whole) == super::model::changes(tail));
    }
    let result = replay::walk(io, &mut child, child_depth);
    proof! {
        assert forall|i:int| 0 <= i < prior.len() implies io.visits()[i] == prior[i] by {
            assert((prior+reads)[i] == prior[i]);
        }
    }
    let edited = result?;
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
