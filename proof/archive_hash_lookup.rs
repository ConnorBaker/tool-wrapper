//! Vacant coordinate chosen by the pinned allocated hashbrown probe.

use super::Key;
use vstd::{arithmetic::power2::pow2, bits::lemma_usize_low_bits_mask_is_mod, prelude::*};

#[path = "archive_hash_probe_math.rs"]
mod walk;
use walk::{Probe, empty_lane, probe_pos};

verus! {

pub(in crate::archive_api::thin_api) trait Table {
    type Block;
    spec fn new_slots(&self, block:&Self::Block) -> Map<usize,Key>;
    spec fn block_mask(&self, block:&Self::Block) -> usize;
    spec fn block_width(&self, block:&Self::Block) -> usize;
    spec fn pending(&self, block:&Self::Block) -> Option<usize>;
    spec fn empty_room(&self, block:&Self::Block) -> usize;

    fn geometry(&self, block:&Self::Block) -> (r:(usize,usize,Ghost<(nat,nat)>))
        requires self.pending(block) is None,
        ensures r.0 == self.block_mask(block), r.1 == self.block_width(block), r.1 == 8 || r.1 == 16, r.2@.0 < usize::BITS,
            r.0 + 1 == pow2(r.2@.0), 2 * r.0 + r.1 <= usize::MAX,
            r.0 + 1 >= r.1 ==> r.0 + 1 == pow2(r.2@.1) * r.1,
            self.empty_room(block) <= r.0 + 1,
            forall|i:usize| #[trigger] self.new_slots(block).dom().contains(i) ==> i <= r.0;

    // These observations select a lane in one initialized group. The group
    // shares the allocated block's occupied positions and mirrored controls.
    fn first_vacant_lane(&self, block:&Self::Block, at:usize, count:usize, width:usize) -> (r:Option<usize>)
        requires count == self.block_mask(block) + 1, width == self.block_width(block),
            self.pending(block) is None, at < count, width == 8 || width == 16,
        ensures match r {
            Some(i) => i < width && empty_lane(count,width,at,i,self.new_slots(block).dom())
                && forall|j:usize| j < i ==> !(#[trigger] empty_lane(count,width,at,j,self.new_slots(block).dom())),
            None => forall|i:usize| i < width ==> !(#[trigger] empty_lane(count,width,at,i,self.new_slots(block).dom())),
        };

    fn full(&self, block:&Self::Block, at:usize) -> (r:bool)
        requires at <= self.block_mask(block), self.pending(block) is None,
        ensures r == self.new_slots(block).dom().contains(at);
}

proof fn free_bucket(used:Set<usize>, count:usize) -> (i:usize)
    requires used.len() < count, forall|j:usize| #[trigger] used.contains(j) ==> j < count,
    ensures i < count, !used.contains(i),
    decreases count,
{
    let top = (count - 1) as usize;
    if used.contains(top) {
        vstd::set::lemma_set_remove_len(used,top);
        let smaller = used.remove(top);
        assert forall|j:usize| #[trigger] smaller.contains(j) implies j < top by {}
        let earlier = free_bucket(smaller,top);
        assert(earlier != top);
        earlier
    } else { top }
}

fn index_in_group<T:Table>(io:&T, block:&T::Block, at:usize, probe:&Probe, bucket_mask:usize,
    width:usize, Ghost(level):Ghost<nat>, witness:Ghost<Option<usize>>) -> (r:Option<usize>)
    requires level < usize::BITS, bucket_mask + 1 == pow2(level),
        bucket_mask == io.block_mask(block), width == io.block_width(block), io.pending(block) is None,
        width == 8 || width == 16, 2 * bucket_mask + width <= usize::MAX,
        at == probe.pos, probe.pos <= bucket_mask, witness@ matches Some(i) ==> i < width &&
            empty_lane((bucket_mask+1) as usize,width,probe.pos,i,io.new_slots(block).dom()),
    ensures r is None ==> witness@ is None,
        r matches Some(i) ==> i <= bucket_mask &&
            (bucket_mask+1 >= width ==> !io.new_slots(block).dom().contains(i)),
{ native!("probe_index") }

fn fix_insert_index<T:Table>(io:&T, block:&T::Block, mut index:usize, count:usize,
    width:usize, Ghost(free):Ghost<usize>) -> (r:usize)
    requires index < count, width == 8 || width == 16, free < count,
        count == io.block_mask(block) + 1, width == io.block_width(block), io.pending(block) is None,
        !io.new_slots(block).dom().contains(free),
        count >= width ==> !io.new_slots(block).dom().contains(index),
    ensures r < count, !io.new_slots(block).dom().contains(r),
{ native!("probe_fix") }

pub(super) fn find_insert_index<T:Table>(io:&T, block:&T::Block, hash:u64) -> (r:usize)
    requires io.pending(block) is None, io.new_slots(block).dom().len() < io.empty_room(block),
    ensures r <= io.block_mask(block), !io.new_slots(block).dom().contains(r),
{
    let (bucket_mask,width,geometry) = io.geometry(block);
    let ghost (level,groups) = geometry@;
    let count = bucket_mask + 1;
    let ghost free = free_bucket(io.new_slots(block).dom(),count);
    native!("probe_find")
}

}
