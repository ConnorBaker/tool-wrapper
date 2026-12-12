//! Move the old table's occupied typed buckets into an allocated table.

use super::control;
use super::provider::{Seed, field_hash, invoke_rehash};
use super::{Buckets, Failure, Key, max_keys};
use std::collections::HashSet;
#[path = "archive_hash_cursor.rs"]
mod cursor;
#[path = "archive_hash_duplicate.rs"]
pub(super) mod duplicate;
#[path = "archive_hash_lookup.rs"]
pub(super) mod lookup;
pub(in crate::archive_api::thin_api) use lookup::Table;
use vstd::{prelude::*, std_specs::hash};

verus! {

pub(in crate::archive_api::thin_api) open spec fn keys(slots:Map<usize,Key>) -> Set<Key> {
    slots.dom().map(|index:usize| slots[index])
}

pub(in crate::archive_api::thin_api) open spec fn placed(count:usize, width:usize, slots:Map<usize,Key>,
    hashes:spec_fn(Key)->u64) -> bool {
    forall|i:usize| #[trigger] slots.dom().contains(i) ==>
        lookup::reaches(count,width,slots.dom(),hashes(slots[i]),i)
}

pub(super) proof fn preserve_placement(count:usize, width:usize, slots:Map<usize,Key>,
    hashes:spec_fn(Key)->u64, i:usize, key:Key)
    requires placed(count,width,slots,hashes), !slots.dom().contains(i),
        lookup::reaches(count,width,slots.dom(),hashes(key),i),
    ensures placed(count,width,slots.insert(i,key),hashes),
{
    let new = slots.insert(i,key);
    assert(new.dom() =~= slots.dom().insert(i));
    assert forall|j:usize| #[trigger] new.dom().contains(j) implies
        lookup::reaches(count,width,new.dom(),hashes(new[j]),j) by {
        if j != i { assert(slots.dom().contains(j) && new[j] == slots[j]); }
        lookup::reaches_after_insert(count,width,slots.dom(),hashes(new[j]),j,i);
    }
}

pub(in crate::archive_api::thin_api) open spec fn keys_placed<B:Storage>(buckets:&B, data:&HashSet<Key>) -> bool {
    placed((buckets.mask(data)+1) as usize,buckets.lane_width(),buckets.slots(data),
        |key:Key| field_hash(buckets,buckets.seed(data),key))
}

spec fn block_placed<B:Storage>(buckets:&B, block:&B::Block) -> bool {
    placed((buckets.block_mask(block)+1) as usize,buckets.block_width(block),buckets.new_slots(block),
        |key:Key| field_hash(buckets,buckets.block_seed(block),key))
}

pub(in crate::archive_api::thin_api) open spec fn block_controls<B:Table>(buckets:&B, block:&B::Block) -> Seq<u8> {
    control::controls((buckets.block_mask(block)+1) as usize,buckets.block_width(block),buckets.new_slots(block),
        |key:Key| field_hash(buckets,buckets.block_seed(block),key))
}

pub(super) open spec fn copied(slots:Map<usize,Key>, left:Set<usize>) -> Set<Key> {
    keys(slots.remove_keys(left))
}

pub(in crate::archive_api::thin_api) struct NewTable<B> {
    pub(in crate::archive_api::thin_api) block: B,
    pub(in crate::archive_api::thin_api) growth_left: usize,
    pub(in crate::archive_api::thin_api) items: usize,
}

pub(in crate::archive_api::thin_api) trait Storage: Table {
    type Layout;

    spec fn seed(&self, set:&HashSet<Key>) -> Seed;

    // The hash builder is a field of the map, outside the allocation that moves.
    fn builder(&self, set:&HashSet<Key>) -> (r:Seed)
        ensures r == self.seed(set);

    spec fn owner(&self, set:&HashSet<Key>) -> int;
    spec fn block_owner(&self, block:&Self::Block) -> int;

    spec fn room(&self, set:&HashSet<Key>) -> nat;
    spec fn live_control_bytes(&self, set:&HashSet<Key>) -> Seq<u8>;
    spec fn raw_items(&self, set:&HashSet<Key>) -> nat;
    spec fn tombstones(&self, set:&HashSet<Key>) -> Set<usize>;
    spec fn pending_slot(&self, set:&HashSet<Key>) -> Option<(usize,u8)>;
    // A lower bound on feasible key capacity for this invocation. Larger
    // layouts can fail, including an unrepresentable capacity request.
    spec fn key_limit(&self) -> nat;
    spec fn separate(&self, set:&HashSet<Key>, block:&Self::Block) -> bool;

    proof fn observe_slots(&self, set:&HashSet<Key>)
        ensures self.slots(set).dom().len() == set@.len(),
            keys(self.slots(set)) == set@,
            forall|i:usize| #[trigger] self.slots(set).dom().contains(i) ==> i <= self.mask(set);

    fn allocate(&self, source:&HashSet<Key>, capacity:usize) -> (r:Result<NewTable<Self::Block>,Failure<Self::Layout>>)
        requires capacity > 0,
        ensures capacity <= self.key_limit() ==> r is Ok,
            r matches Ok(table) ==> table.items == 0 && capacity <= table.growth_left
                && table.growth_left == self.empty_room(&table.block)
                && table.growth_left == max_keys(self.block_mask(&table.block))
                && self.deleted(&table.block).is_empty()
                && self.block_width(&table.block) == self.lane_width()
                && self.block_seed(&table.block) == self.seed(source)
                && self.new_slots(&table.block) == Map::<usize,Key>::empty()
                && self.pending(&table.block) is None
                && self.control_bytes(&table.block) == block_controls(self,&table.block)
                && self.separate(source,&table.block);

    fn read_occupied(&self, set:&HashSet<Key>, index:usize) -> (r:(Key,()))
        requires self.slots(set).dom().contains(index),
        ensures r.0 == self.slots(set)[index];

    // Reborrow the initialized control region of this raw allocation. The
    // outstanding primary tag becomes pending until its key bytes are copied.
    fn block_control_mut<'a>(&self, source:&HashSet<Key>, block:&'a mut Self::Block,
        Ghost(index):Ghost<usize>) -> (r:&'a mut [u8])
        requires self.pending(old(block)) is None, self.separate(source,old(block)),
            index <= self.block_mask(old(block)), !self.new_slots(old(block)).dom().contains(index),
        ensures r@ == self.control_bytes(old(block)), final(r)@ == self.control_bytes(final(block)),
            final(r)@[index as int] < 128 ==> self.pending(final(block)) == Some(index),
            self.new_slots(final(block)) == self.new_slots(old(block)),
            self.empty_room(final(block)) == self.empty_room(old(block)), self.separate(source,final(block)),
            self.deleted(final(block)) == self.deleted(old(block)),
            self.block_mask(final(block)) == self.block_mask(old(block)),
            self.block_width(final(block)) == self.block_width(old(block)),
            self.block_seed(final(block)) == self.block_seed(old(block));

    fn copy_key(&self, set:&HashSet<Key>, from:usize, block:&mut Self::Block, to:usize, count:usize)
        requires count == 16, self.separate(set,old(block)), self.slots(set).dom().contains(from), self.pending(old(block)) == Some(to),
            !self.new_slots(old(block)).dom().contains(to),
        ensures self.new_slots(final(block)) == self.new_slots(old(block)).insert(to,self.slots(set)[from]),
            self.empty_room(final(block)) == self.empty_room(old(block)),
            self.pending(final(block)) is None, self.separate(set,final(block)),
            self.deleted(final(block)) == self.deleted(old(block)),
            self.block_mask(final(block)) == self.block_mask(old(block)),
            self.block_width(final(block)) == self.block_width(old(block)),
            self.block_seed(final(block)) == self.block_seed(old(block)),
            self.control_bytes(final(block)) == self.control_bytes(old(block));

    // Swap the two raw owners and retire the outgoing allocation. Only a
    // complete table with initialized keys and counters can become a set.
    fn publish(&self, set:&mut HashSet<Key>, table:NewTable<Self::Block>)
        requires self.pending(&table.block) is None, self.separate(old(set),&table.block),
            self.new_slots(&table.block).dom().len() == table.items, table.items == old(set)@.len(),
            table.items + table.growth_left == self.empty_room(&table.block),
            keys(self.new_slots(&table.block)) == old(set)@,
        ensures self.owner(final(set)) == self.block_owner(&table.block),
            self.seed(final(set)) == self.seed(old(set)),
            self.slots(final(set)) == self.new_slots(&table.block),
            self.live_control_bytes(final(set)) == self.control_bytes(&table.block),
            self.mask(final(set)) == self.block_mask(&table.block),
            final(set)@ == keys(self.new_slots(&table.block)),
            self.room(final(set)) == table.growth_left,
            self.raw_items(final(set)) == table.items,
            self.tombstones(final(set)) == self.deleted(&table.block), self.pending_slot(final(set)) is None,
            hash::hash_set_wf(old(set)) ==> hash::hash_set_wf(final(set));
}

proof fn clear_one(slots:Map<usize,Key>, left:Set<usize>, i:usize)
    requires left.contains(i), slots.dom().contains(i),
    ensures copied(slots,left.remove(i)) == copied(slots,left).insert(slots[i]),
{
    assert(slots.remove_keys(left.remove(i)) =~= slots.remove_keys(left).insert(i,slots[i]));
    moved_key(slots.remove_keys(left),i,slots[i]);
}

pub(super) proof fn moved_key(slots:Map<usize,Key>, i:usize, key:Key)
    requires !slots.dom().contains(i),
    ensures keys(slots.insert(i,key)) == keys(slots).insert(key),
{
    assert forall|k:Key| #[trigger] keys(slots.insert(i,key)).contains(k)
        <==> keys(slots).insert(key).contains(k) by {
        if keys(slots.insert(i,key)).contains(k) {
            let j = choose|j:usize| #[trigger] slots.insert(i,key).dom().contains(j)
                && slots.insert(i,key)[j] == k;
            if j != i { assert(slots.dom().contains(j) && slots[j] == k); }
        }
        if k == key {
            assert(slots.insert(i,key).dom().contains(i));
        } else if keys(slots).contains(k) {
            let j = choose|j:usize| #[trigger] slots.dom().contains(j) && slots[j] == k;
            assert(slots.insert(i,key).dom().contains(j));
        }
    }
    assert(keys(slots.insert(i,key)) =~= keys(slots).insert(key));
}

fn write_block_ctrl<B:Buckets>(buckets:&B, data:&HashSet<Key>, block:&mut B::Block, index:usize, hash:u64)
    requires buckets.pending(old(block)) is None, buckets.separate(data,old(block)),
        !buckets.new_slots(old(block)).dom().contains(index), index <= buckets.block_mask(old(block)),
        buckets.control_bytes(old(block)) == block_controls(buckets,old(block)),
    ensures buckets.pending(final(block)) == Some(index),
        buckets.block_mask(old(block)) < usize::MAX,
        buckets.new_slots(final(block)) == buckets.new_slots(old(block)),
        buckets.empty_room(final(block)) == buckets.empty_room(old(block)), buckets.separate(data,final(block)),
        buckets.deleted(final(block)) == buckets.deleted(old(block)),
        buckets.block_mask(final(block)) == buckets.block_mask(old(block)),
        buckets.block_width(final(block)) == buckets.block_width(old(block)),
        buckets.block_seed(final(block)) == buckets.block_seed(old(block)),
        buckets.control_bytes(final(block)) == updated_block_controls(buckets,old(block),index,lookup::tag_of(hash)),
{
    let (mask,width,geometry) = buckets.geometry(block);
    let level = Ghost(geometry@.0);
    let bytes = buckets.block_control_mut(data,block,Ghost(index));
    native!("control_block_hash");
    assert(bytes@[index as int] == lookup::tag_of(hash));
}

spec fn updated_block_controls<B:Storage>(buckets:&B, block:&B::Block, index:usize, tag:u8) -> Seq<u8> {
    let n = buckets.block_mask(block) as int + 1;
    control::written(n,buckets.block_width(block) as int,buckets.control_bytes(block),index,tag)
}

fn prepare_slot<B:Buckets>(buckets:&B, data:&HashSet<Key>, block:&mut B::Block, hash:u64) -> (index:usize)
    requires buckets.pending(old(block)) is None, buckets.separate(data,old(block)),
        buckets.new_slots(old(block)).dom().len() < buckets.empty_room(old(block)),
        buckets.control_bytes(old(block)) == block_controls(buckets,old(block)),
    ensures !buckets.new_slots(old(block)).dom().contains(index),
        index <= buckets.block_mask(old(block)) < usize::MAX,
        lookup::reaches((buckets.block_mask(old(block))+1) as usize,buckets.block_width(old(block)),
            buckets.new_slots(old(block)).dom(),hash,index),
        buckets.deleted(final(block)) == buckets.deleted(old(block)),
        buckets.block_mask(final(block)) == buckets.block_mask(old(block)),
        buckets.block_width(final(block)) == buckets.block_width(old(block)),
        buckets.block_seed(final(block)) == buckets.block_seed(old(block)),
        buckets.pending(final(block)) == Some(index),
        buckets.control_bytes(final(block)) == updated_block_controls(buckets,old(block),index,lookup::tag_of(hash)),
        buckets.new_slots(final(block)) == buckets.new_slots(old(block)),
        buckets.empty_room(final(block)) == buckets.empty_room(old(block)), buckets.separate(data,final(block)),
{ native!("prepare_slot") }

fn rehash_key<B:Buckets>(buckets:&B, data:&HashSet<Key>, index:usize, builder:Seed) -> (r:u64)
    requires buckets.slots(data).dom().contains(index),
    ensures r == field_hash(buckets,builder,buckets.slots(data)[index]),
{ native!("hash_rehash_key") }

pub(super) fn resize<B:Buckets>(buckets:&B, data:&mut HashSet<Key>, refusal:&mut super::Refusal<B::Layout>,
    capacity:usize, builder:Seed)
    -> (r:Result<(),Failure<B::Layout>>)
    requires 0 < capacity, old(data)@.len() <= capacity, builder == buckets.seed(old(data)), super::ready(buckets,old(data)),
    ensures final(refusal)@ == r.err(), final(data)@ == old(data)@, buckets.seed(final(data)) == buckets.seed(old(data)),
        hash::hash_set_wf(old(data)) ==> hash::hash_set_wf(final(data)),
        capacity <= buckets.key_limit() ==> r is Ok,
        r is Ok ==> buckets.room(final(data)) + old(data)@.len() >= capacity,
        r is Ok ==> keys_placed(buckets,final(data)) && super::live::controls_ready(buckets,final(data)),
        r is Ok ==> buckets.raw_items(final(data)) == final(data)@.len()
            && buckets.tombstones(final(data)).is_empty() && buckets.pending_slot(final(data)) is None
            && final(data)@.len() + buckets.room(final(data)) == max_keys(buckets.mask(final(data))),
        r is Err ==> *final(data) == *old(data),
{
    let (items, _, _) = buckets.counters(data);
    let ghost original = buckets.slots(data);
    proof { buckets.observe_slots(data); }
    let size = 16usize;
    native!("resize_buckets")
}

}
