//! The pinned raw write commits one selected bucket in an insert-only archive set.

use super::{Buckets, Key, insertion_grows, max_keys, transfer};
use super::provider::{Seed, default_builder, field_hash, make_hash};
use std::collections::HashSet;
use transfer::Storage;
use transfer::{duplicate, lookup};
use vstd::{prelude::*, std_specs::hash};

verus! {

pub(in crate::archive_api::thin_api) struct Image {
    pub(in crate::archive_api::thin_api) owner:int,
    pub(in crate::archive_api::thin_api) seed:Seed,
    pub(in crate::archive_api::thin_api) mask:usize,
    pub(in crate::archive_api::thin_api) items:nat,
    pub(in crate::archive_api::thin_api) room:nat,
    pub(in crate::archive_api::thin_api) deleted:Set<usize>,
    pub(in crate::archive_api::thin_api) pending:Option<(usize,u8)>,
    pub(in crate::archive_api::thin_api) slots:Map<usize,Key>,
}

pub(in crate::archive_api::thin_api) open spec fn image<T:Storage>(io:&T, data:&HashSet<Key>) -> Image {
    Image {owner:io.owner(data), seed:io.seed(data), mask:io.mask(data), items:io.raw_items(data), room:io.room(data),
        deleted:io.tombstones(data), pending:io.pending_slot(data), slots:io.slots(data)}
}

pub(in crate::archive_api::thin_api) open spec fn ready<T:Storage>(io:&T, data:&HashSet<Key>) -> bool {
    &&& io.pending_slot(data) is None
    &&& io.tombstones(data).is_empty()
    &&& io.raw_items(data) == data@.len()
    &&& io.raw_items(data) + io.room(data) == max_keys(io.mask(data))
    &&& transfer::keys_placed(io,data)
    &&& hash::hash_set_wf(data)
}

pub(in crate::archive_api::thin_api) struct Bucket {
    pub(in crate::archive_api::thin_api) index:usize,
    pub(in crate::archive_api::thin_api) owner:Ghost<int>,
}

pub(in crate::archive_api::thin_api) struct Initial {
    pub(in crate::archive_api::thin_api) ctrl:u8,
    pub(in crate::archive_api::thin_api) bucket_mask:usize,
    pub(in crate::archive_api::thin_api) items:usize,
    pub(in crate::archive_api::thin_api) growth_left:usize,
}

pub(in crate::archive_api::thin_api) trait Live: Storage + Sized {
    // Observe the native wrapper built from the same initial raw table.
    fn new_table(&self, initial:Initial, builder:Seed) -> (r:HashSet<Key>)
        requires initial.ctrl == 255,
        ensures self.seed(&r) == builder, self.raw_items(&r) == initial.items, self.room(&r) == initial.growth_left,
            self.mask(&r) == initial.bucket_mask, self.tombstones(&r).is_empty(),
            self.pending_slot(&r) is None, self.slots(&r) == Map::<usize,Key>::empty(),
            r@ == Set::<Key>::empty(), hash::hash_set_wf(&r);

    fn table<'a>(&self, data:&'a HashSet<Key>) -> (r:&'a Self::Block)
        requires ready(self,data),
        ensures self.block_owner(r) == self.owner(data), self.block_seed(r) == self.seed(data), self.new_slots(r) == self.slots(data),
            self.block_mask(r) == self.mask(data), self.block_width(r) == self.lane_width(),
            self.deleted(r) == self.tombstones(data), self.pending(r) is None,
            self.empty_room(r) == self.room(data) + self.raw_items(data);

    fn read_empty(&self, set:&HashSet<Key>, index:usize) -> (r:u8)
        requires index <= self.mask(set), self.pending_slot(set) is None,
            !self.slots(set).dom().contains(index), !self.tombstones(set).contains(index),
        ensures r == 255;

    fn store_room(&self, data:&mut HashSet<Key>, room:usize)
        ensures image(self,final(data)) == (Image {room:room as nat,..image(self,old(data))}),
            final(data)@ == old(data)@, hash::hash_set_wf(old(data)) ==> hash::hash_set_wf(final(data));

    fn store_full_tag(&self, data:&mut HashSet<Key>, index:usize, tag:u8)
        requires index <= self.mask(old(data)), self.pending_slot(old(data)) is None, tag < 128,
            !self.slots(old(data)).dom().contains(index), !self.tombstones(old(data)).contains(index),
        ensures image(self,final(data)) == (Image {pending:Some((index,tag)),..image(self,old(data))}),
            final(data)@ == old(data)@, hash::hash_set_wf(old(data)) ==> hash::hash_set_wf(final(data));

    fn store_items(&self, data:&mut HashSet<Key>, items:usize)
        ensures image(self,final(data)) == (Image {items:items as nat,..image(self,old(data))}),
            final(data)@ == old(data)@, hash::hash_set_wf(old(data)) ==> hash::hash_set_wf(final(data));

    fn bucket(&self, data:&HashSet<Key>, index:usize) -> (r:Bucket)
        requires index <= self.mask(data),
        ensures r.index == index, r.owner@ == self.owner(data);

    fn store_key(&self, data:&mut HashSet<Key>, bucket:&Bucket, value:Key)
        requires bucket.owner@ == self.owner(old(data)),
            self.pending_slot(old(data)) == Some((bucket.index,transfer::lookup::tag_of(field_hash(self,self.seed(old(data)),value)))),
            !self.slots(old(data)).dom().contains(bucket.index),
        ensures image(self,final(data)) == (Image {
            slots:self.slots(old(data)).insert(bucket.index,value), pending:None,..image(self,old(data))
        }), final(data)@ == transfer::keys(self.slots(final(data))),
            hash::hash_set_wf(old(data)) ==> hash::hash_set_wf(final(data));
}


fn empty_tag() -> (tag:u8)
    ensures tag == 255,
{ native!("live_empty_tag") }

pub(in crate::archive_api::thin_api) fn new_set<B:Buckets>(io:&B) -> (r:HashSet<Key>)
    ensures ready(io,&r), r@ == Set::<Key>::empty(),
{
    let initial = native!("live_raw_new");
    native!("hash_new_map")
}

fn special_is_empty(ctrl:u8) -> (r:bool)
    requires ctrl == 255,
    ensures r,
{
    let r = native!("live_special_empty");
    assert(ctrl == 255 ==> ctrl & 0x01 != 0) by(bit_vector);
    r
}

fn record<B:Buckets>(io:&B, data:&mut HashSet<Key>, index:usize, old_ctrl:u8, tag:u8)
    requires ready(io,old(data)), io.room(old(data)) > 0,
        index <= io.mask(old(data)), !io.slots(old(data)).dom().contains(index), old_ctrl == 255, tag < 128,
    ensures image(io,final(data)) == (Image {
            items:io.raw_items(old(data))+1, room:(io.room(old(data))-1) as nat, pending:Some((index,tag)),
            ..image(io,old(data))
        }), final(data)@ == old(data)@, hash::hash_set_wf(final(data)),
{
    let (mut items,mut growth_left,_) = io.counters(data);
    assert(items + growth_left <= usize::MAX);
    native!("live_record")
}

fn insert_tagged<B:Buckets>(io:&B, data:&mut HashSet<Key>, tag:u8, index:usize, value:Key) -> (r:Bucket)
    requires ready(io,old(data)), io.room(old(data)) > 0,
        index <= io.mask(old(data)), !io.slots(old(data)).dom().contains(index),
        tag == lookup::tag_of(field_hash(io,io.seed(old(data)),value)), tag < 128,
    ensures image(io,final(data)) == (Image {
            items:io.raw_items(old(data))+1, room:(io.room(old(data))-1) as nat,
            slots:io.slots(old(data)).insert(index,value), ..image(io,old(data))
        }), final(data)@ == transfer::keys(io.slots(final(data))), hash::hash_set_wf(final(data)),
        r.index == index, r.owner@ == io.owner(old(data)),
{ native!("live_insert_tagged") }

fn insert_at<B:Buckets>(io:&B, data:&mut HashSet<Key>, hash:u64, index:usize, value:Key) -> (r:Bucket)
    requires ready(io,old(data)), io.room(old(data)) > 0, usize::BITS == 64, hash == field_hash(io,io.seed(old(data)),value),
        index <= io.mask(old(data)), !io.slots(old(data)).dom().contains(index),
    ensures image(io,final(data)) == (Image {
            items:io.raw_items(old(data))+1, room:(io.room(old(data))-1) as nat,
            slots:io.slots(old(data)).insert(index,value), ..image(io,old(data))
        }), final(data)@ == transfer::keys(io.slots(final(data))), hash::hash_set_wf(final(data)),
        r.index == index, r.owner@ == io.owner(old(data)),
{ native!("live_insert_at") }

fn find_raw<B:Buckets>(io:&B, data:&HashSet<Key>, key:Key, hash:u64) -> (r:Result<usize,usize>)
    requires ready(io,data), io.room(data) > 0, hash == field_hash(io,io.seed(data),key),
    ensures usize::BITS == 64,
        match r {
            Ok(i) => io.slots(data).dom().contains(i) && io.slots(data)[i] == key,
            Err(i) => !transfer::keys(io.slots(data)).contains(key) && i <= io.mask(data)
                && !io.slots(data).dom().contains(i)
                && lookup::reaches((io.mask(data)+1) as usize,io.lane_width(),io.slots(data).dom(),hash,i),
        },
{
    proof { io.observe_slots(data); }
    native!("live_find_raw")
}

pub(super) fn insert<B:Buckets>(io:&B, data:&mut HashSet<Key>, key:Key) -> (r:bool)
    requires ready(io,old(data)), io.room(old(data)) > 0,
    ensures ready(io,final(data)), io.owner(final(data)) == io.owner(old(data)),
        io.seed(final(data)) == io.seed(old(data)),
        r == !old(data)@.contains(key), final(data)@ == old(data)@.insert(key),
        !r ==> *final(data) == *old(data),
{
    proof { io.observe_slots(data); }
    native!("live_brown_set_insert")
}

fn insert_map<B:Buckets>(io:&B, data:&mut HashSet<Key>, k:Key) -> (r:Option<()>)
    requires ready(io,old(data)), io.room(old(data)) > 0,
    ensures ready(io,final(data)), io.owner(final(data)) == io.owner(old(data)),
        io.seed(final(data)) == io.seed(old(data)),
        r is None <==> !old(data)@.contains(k), final(data)@ == old(data)@.insert(k),
        r is Some ==> *final(data) == *old(data),
{
    proof { io.observe_slots(data); }
    let ghost initial = image(io,data);
    native!("live_insert_map")
}

}
