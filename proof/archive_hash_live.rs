//! The pinned raw write commits one selected bucket in an insert-only archive set.

use super::control;
use super::provider::{Seed, default_builder, field_hash, make_hash};
use super::{Buckets, Key, insertion_grows, max_keys, transfer};
use std::collections::HashSet;
use transfer::Storage;
use transfer::{duplicate, lookup};
use vstd::{arithmetic::power2::pow2, prelude::*, std_specs::hash};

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
    pub(in crate::archive_api::thin_api) controls:Seq<u8>,
}

pub(in crate::archive_api::thin_api) open spec fn image<T:Storage>(io:&T, data:&HashSet<Key>) -> Image {
    Image {owner:io.owner(data), seed:io.seed(data), mask:io.mask(data), items:io.raw_items(data), room:io.room(data),
        deleted:io.tombstones(data), pending:io.pending_slot(data), slots:io.slots(data),
        controls:io.live_control_bytes(data)}
}

pub(in crate::archive_api::thin_api) open spec fn controls_ready<T:Storage>(io:&T, data:&HashSet<Key>) -> bool {
    if io.mask(data) == 0 { io.live_control_bytes(data) == Seq::new(io.lane_width() as nat,|_:int| 255u8) }
    else { io.live_control_bytes(data) ==
        control::controls((io.mask(data)+1) as usize,io.lane_width(),io.slots(data),
            |key:Key| field_hash(io,io.seed(data),key)) }
}

pub(in crate::archive_api::thin_api) open spec fn ready<T:Storage>(io:&T, data:&HashSet<Key>) -> bool {
    &&& io.pending_slot(data) is None
    &&& io.tombstones(data).is_empty()
    &&& io.raw_items(data) == data@.len()
    &&& io.raw_items(data) + io.room(data) == max_keys(io.mask(data))
    &&& transfer::keys_placed(io,data)
    &&& controls_ready(io,data)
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
        requires initial.ctrl == 255, initial.bucket_mask == 0, initial.items == 0, initial.growth_left == 0,
        ensures self.seed(&r) == builder, self.raw_items(&r) == initial.items, self.room(&r) == initial.growth_left,
            self.mask(&r) == initial.bucket_mask, self.tombstones(&r).is_empty(),
            self.pending_slot(&r) is None, self.slots(&r) == Map::<usize,Key>::empty(),
            self.live_control_bytes(&r) == Seq::new(self.lane_width() as nat,|_:int| initial.ctrl),
            r@ == Set::<Key>::empty(), hash::hash_set_wf(&r);

    fn table<'a>(&self, data:&'a HashSet<Key>) -> (r:&'a Self::Block)
        requires ready(self,data),
        ensures self.block_owner(r) == self.owner(data), self.block_seed(r) == self.seed(data), self.new_slots(r) == self.slots(data),
            self.block_mask(r) == self.mask(data), self.block_width(r) == self.lane_width(),
            self.deleted(r) == self.tombstones(data), self.pending(r) is None,
            self.empty_room(r) == self.room(data) + self.raw_items(data),
            self.control_bytes(r) == self.live_control_bytes(data);

    fn load_control(&self, set:&HashSet<Key>, index:usize) -> (r:u8)
        requires index < self.live_control_bytes(set).len(),
        ensures r == self.live_control_bytes(set)[index as int];

    fn store_room(&self, data:&mut HashSet<Key>, room:usize)
        requires ready(self,old(data)), self.room(old(data)) == room + 1,
        ensures image(self,final(data)) == (Image {room:room as nat,..image(self,old(data))}),
            final(data)@ == old(data)@, hash::hash_set_wf(old(data)) ==> hash::hash_set_wf(final(data));

    // Reborrow the same initialized control region as the shared raw table.
    fn live_control_mut<'a>(&self, data:&'a mut HashSet<Key>, Ghost(index):Ghost<usize>) -> (r:&'a mut [u8])
        requires self.pending_slot(old(data)) is None, index <= self.mask(old(data)),
            !self.slots(old(data)).dom().contains(index),
        ensures r@ == self.live_control_bytes(old(data)), final(r)@ == self.live_control_bytes(final(data)),
            image(self,final(data)) == (Image {
                pending: if final(r)@[index as int] < 128 { Some((index,final(r)@[index as int])) } else { None },
                controls:final(r)@, ..image(self,old(data))
            }), final(data)@ == old(data)@, hash::hash_set_wf(old(data)) ==> hash::hash_set_wf(final(data));

    fn store_items(&self, data:&mut HashSet<Key>, items:usize)
        requires self.pending_slot(old(data)) is Some, items == self.raw_items(old(data)) + 1,
        ensures image(self,final(data)) == (Image {items:items as nat,..image(self,old(data))}),
            final(data)@ == old(data)@, hash::hash_set_wf(old(data)) ==> hash::hash_set_wf(final(data));

    fn bucket(&self, data:&HashSet<Key>, index:usize) -> (r:Bucket)
        requires index <= self.mask(data),
        ensures r.index == index, r.owner@ == self.owner(data);

    fn store_key(&self, data:&mut HashSet<Key>, bucket:&Bucket, value:Key)
        requires bucket.owner@ == self.owner(old(data)), !old(data)@.contains(value),
            self.pending_slot(old(data)) == Some((bucket.index,transfer::lookup::tag_of(field_hash(self,self.seed(old(data)),value)))),
            !self.slots(old(data)).dom().contains(bucket.index),
        ensures image(self,final(data)) == (Image {
            slots:self.slots(old(data)).insert(bucket.index,value), pending:None,..image(self,old(data))
        }), final(data)@ == transfer::keys(self.slots(final(data))),
            hash::hash_set_wf(old(data)) ==> hash::hash_set_wf(final(data));
}


pub(super) fn empty_tag() -> (tag:u8)
    ensures tag == 255,
{ native!("live_empty_tag") }

pub(in crate::archive_api::thin_api) fn new_set<B:Buckets>(io:&B) -> (r:HashSet<Key>)
    ensures ready(io,&r), r@ == Set::<Key>::empty(),
{
    let initial = native!("live_raw_new");
    native!("hash_new_map")
}

fn read_empty<B:Buckets>(io:&B, data:&HashSet<Key>, index:usize) -> (r:u8)
    requires ready(io,data), io.room(data) > 0,
        index <= io.mask(data), !io.slots(data).dom().contains(index),
    ensures r == 255,
{
    let (_,_,mask) = io.counters(data);
    assert(mask > 0);
    io.load_control(data,index)
}

fn special_is_empty(ctrl:u8) -> (r:bool)
    requires ctrl == 255,
    ensures r,
{
    let r = native!("live_special_empty");
    assert(ctrl == 255 ==> ctrl & 0x01 != 0) by(bit_vector);
    r
}

fn write_live_ctrl<B:Buckets>(io:&B, data:&mut HashSet<Key>, index:usize, tag:u8, mask:usize,
    width:usize, level:Ghost<nat>)
    requires io.pending_slot(old(data)) is None, index <= mask == io.mask(old(data)),
        !io.slots(old(data)).dom().contains(index), tag < 128, usize::BITS == 64,
        level@ < 64, mask+1 == pow2(level@), 0 < width, mask+1+width <= usize::MAX,
        mask+1 < width ==> width % (mask+1) as usize == 0,
        io.live_control_bytes(old(data)).len() == mask+1+width,
    ensures image(io,final(data)) == (Image {
            pending:Some((index,tag)),
            controls:control::written(mask as int+1,width as int,io.live_control_bytes(old(data)),index,tag),
            ..image(io,old(data))
        }), final(data)@ == old(data)@, hash::hash_set_wf(old(data)) ==> hash::hash_set_wf(final(data)),
{
    let bytes = io.live_control_mut(data,Ghost(index));
    control::set(bytes,index,tag,mask,width,level);
    assert(bytes@[index as int] == tag);
}

fn record<B:Buckets>(io:&B, data:&mut HashSet<Key>, index:usize, old_ctrl:u8, tag:u8)
    requires ready(io,old(data)), io.room(old(data)) > 0,
        index <= io.mask(old(data)), !io.slots(old(data)).dom().contains(index), old_ctrl == 255, tag < 128,
    ensures io.mask(old(data)) < usize::MAX, 0 < io.lane_width(),
        image(io,final(data)) == (Image {
            items:io.raw_items(old(data))+1, room:(io.room(old(data))-1) as nat, pending:Some((index,tag)),
            controls:control::written(io.mask(old(data)) as int+1,io.lane_width() as int,
                io.live_control_bytes(old(data)),index,tag),
            ..image(io,old(data))
        }), final(data)@ == old(data)@, hash::hash_set_wf(final(data)),
{
    let (mut items,mut growth_left,_) = io.counters(data);
    let raw = io.table(data);
    let (mask,width,geometry) = io.geometry(raw);
    let level = Ghost(geometry@.0);
    assert(items + growth_left <= usize::MAX);
    assert(io.mask(data) > 0);
    native!("live_record")
}

spec fn inserted<B:Buckets>(io:&B, before:&HashSet<Key>, index:usize, value:Key) -> Image {
    let img = image(io,before);
    let slots = img.slots.insert(index,value);
    Image {
        items:img.items+1, room:(img.room-1) as nat, slots,
        controls:control::controls((img.mask+1) as usize,io.lane_width(),slots,|key:Key| field_hash(io,img.seed,key)),
        ..img
    }
}

fn insert_tagged<B:Buckets>(io:&B, data:&mut HashSet<Key>, tag:u8, index:usize, value:Key) -> (r:Bucket)
    requires ready(io,old(data)), io.room(old(data)) > 0,
        index <= io.mask(old(data)), !io.slots(old(data)).dom().contains(index),
        tag == lookup::tag_of(field_hash(io,io.seed(old(data)),value)), tag < 128,
        !old(data)@.contains(value),
    ensures image(io,final(data)) == inserted(io,old(data),index,value),
        final(data)@ == transfer::keys(io.slots(final(data))), hash::hash_set_wf(final(data)),
        r.index == index, r.owner@ == io.owner(old(data)),
{
    let ghost before = image(io,data);
    let inserted_bucket = native!("live_insert_tagged");
    assert(before.mask > 0);
    proof {
        control::inserted((before.mask+1) as usize,io.lane_width(),before.slots,
            |key:Key| field_hash(io,before.seed,key),index,value);
    }
    inserted_bucket
}

fn insert_at<B:Buckets>(io:&B, data:&mut HashSet<Key>, hash:u64, index:usize, value:Key) -> (r:Bucket)
    requires ready(io,old(data)), io.room(old(data)) > 0, usize::BITS == 64, hash == field_hash(io,io.seed(old(data)),value),
        index <= io.mask(old(data)), !io.slots(old(data)).dom().contains(index),
        !old(data)@.contains(value),
    ensures image(io,final(data)) == inserted(io,old(data),index,value),
        final(data)@ == transfer::keys(io.slots(final(data))), hash::hash_set_wf(final(data)),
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
    assert(io.room(data) > 0 ==> io.mask(data) > 0);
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
