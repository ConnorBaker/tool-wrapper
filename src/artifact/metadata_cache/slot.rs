//! One initialized allocation per stable cache slot.

use std::cell::OnceCell;

use super::SLOTS;

#[cfg(verus_keep_ghost)]
use super::{CacheState, CacheView, owns};
#[cfg(verus_keep_ghost)]
use crate::file_bytes::located;
#[cfg(verus_keep_ghost)]
use vstd::{
    prelude::*,
    resource::{Loc, ghost_var::GhostVarAuth},
};

// The identity is proof-only. Installation moves in the original Vec.
#[cfg_attr(not(verus_keep_ghost), repr(transparent))]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
pub(crate) struct CacheSlots {
    cells: [OnceCell<(u64, Vec<u8>)>; SLOTS],
    #[cfg(verus_keep_ghost)]
    identity: Ghost<Loc>,
}

verus! {
    #[verus::trusted]
    #[verifier::external_type_specification]
    #[verifier::external_body]
    #[verifier::reject_recursive_types(T)]
    pub struct ExOnceCell<T>(OnceCell<T>);

    #[verus::trusted]
    pub assume_specification<T>[OnceCell::<T>::new]() -> OnceCell<T>;

    impl CacheSlots {
        #[verus::trusted]
        pub(crate) closed spec fn identity(&self) -> Loc { self.identity@ }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CacheSlots {
    #[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result.identity() == identity@,))]
    const fn new(#[cfg(verus_keep_ghost)] identity: Ghost<Loc>) -> Self {
        Self {
            cells: [OnceCell::new(), OnceCell::new(), OnceCell::new(), OnceCell::new()],
            #[cfg(verus_keep_ghost)]
            identity,
        }
    }

    // The volatile state cannot be inferred from a shared OnceCell borrow.
    // The scoped cache authority supplies its exact insertion history.
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus::trusted)]
    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.identity() == state@@.owner, index < SLOTS,
        ensures match r {
            Some(block) => index < state@@.blocks.len()
                && *block == state@@.blocks[index as int],
            None => index >= state@@.blocks.len(),
        },
    ))]
    fn stored(
        &self,
        index: usize,
        #[cfg(verus_keep_ghost)] state: &Tracked<CacheState>,
    ) -> Option<&(u64, Vec<u8>)> {
        self.cells[index].get()
    }

    #[inline]
    #[cfg_attr(verus_keep_ghost, verus::trusted)]
    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.identity() == state@@.owner, index < SLOTS, index == state@@.blocks.len(),
        ensures *r == block,
    ))]
    fn install(
        &self,
        index: usize,
        block: (u64, Vec<u8>),
        #[cfg(verus_keep_ghost)] state: &Tracked<CacheState>,
    ) -> &(u64, Vec<u8>) {
        self.cells[index].get_or_init(move || block)
    }

    #[cfg(kani)]
    pub(crate) fn fill(&self, index: usize, block: (u64, Vec<u8>)) -> Result<(), (u64, Vec<u8>)> {
        self.cells[index].set(block)
    }
}

#[cfg(not(verus_keep_ghost))]
impl CacheSlots {
    pub(crate) const fn vacant() -> Self {
        Self::new()
    }

    #[cfg(kani)]
    pub(crate) fn peek(&self, index: usize) -> Option<&(u64, Vec<u8>)> {
        self.stored(index)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CacheSlots {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.identity() == state@@.owner, index < SLOTS,
        ensures match r {
            Some(block) => index < state@@.blocks.len()
                && *block == state@@.blocks[index as int]
                && located(state@@.image,block.0 as int,block.1@),
            None => index >= state@@.blocks.len(),
        },
    ))]
    pub(super) fn block(
        &self,
        index: usize,
        #[cfg(verus_keep_ghost)] state: &Tracked<CacheState>,
    ) -> Option<&(u64, Vec<u8>)> {
        proof! { use_type_invariant(state.borrow()); }
        self.stored(
            index,            #[cfg(verus_keep_ghost)]
            state,
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.identity() == old(state)@@.owner, index < SLOTS, index == old(state)@@.blocks.len(),
            located(old(state)@@.image,block.0 as int,block.1@),
        ensures *r == block,
            final(state)@@ == (CacheView { blocks:old(state)@@.blocks.push(block), ..old(state)@@ }),
    ))]
    pub(super) fn store(
        &self,
        index: usize,
        block: (u64, Vec<u8>),
        #[cfg(verus_keep_ghost)] state: &mut Tracked<CacheState>,
    ) -> &(u64, Vec<u8>) {
        proof! { use_type_invariant(state.borrow()); }
        let saved = self.install(
            index,            block,
            #[cfg(verus_keep_ghost)]
            state,
        );
        proof! {
            let previous = state@@;
            let next = previous.blocks.push(*saved);
            assert forall|i:int| 0 <= i < next.len() implies
                located(previous.image,next[i].0 as int,#[trigger] next[i].1@) by {
                if i < previous.blocks.len() { assert(next[i] == previous.blocks[i]); }
            }
            state.borrow_mut().inner = CacheView { blocks:next, ..previous };
        }
        saved
    }
}

verus! {

impl CacheState {
    #[verifier::type_invariant]
    spec fn consistent(self) -> bool {
        &&& self.inner.blocks.len() <= SLOTS
        &&& self.authority.id() == self.inner.owner
        &&& forall|i:int| 0 <= i < self.inner.blocks.len() ==>
            located(self.inner.image,self.inner.blocks[i].0 as int,#[trigger] self.inner.blocks[i].1@)
    }
}

pub(crate) fn empty(Ghost(image): Ghost<Seq<u8>>)
    -> (r: (CacheSlots,Tracked<CacheState>))
    ensures owns(&r.0,r.1@@), r.1@@.image == image, r.1@@.blocks.len() == 0,
{
    let tracked (authority, _) = GhostVarAuth::new(());
    let ghost owner = authority.id();
    let slots = CacheSlots::new(Ghost(owner));
    let tracked cache = CacheState {
        inner: CacheView { owner, image, blocks: Seq::empty() },
        authority,
    };
    (slots,Tracked(cache))
}

}
