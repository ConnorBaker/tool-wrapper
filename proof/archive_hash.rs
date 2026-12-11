//! Returning reservation for the thin collector's pinned standard set.

use std::collections::HashSet;
use vstd::{
    prelude::*,
    std_specs::{cmp::PartialEqSpec, hash},
};

verus! {

pub(super) type Key = [u8; 16];

// The allocation payload is the requested layout. Both libraries preserve it.
pub(super) enum Failure<L> { CapacityOverflow, AllocError { layout:L } }

pub(super) open spec fn max_keys(mask:usize) -> nat {
    if mask < 8 { mask as nat } else { ((mask as nat + 1) / 8) * 7 }
}

pub(super) trait Buckets {
    type Layout;
    spec fn room(&self, set:&HashSet<Key>) -> nat;
    spec fn mask(&self, set:&HashSet<Key>) -> usize;
    spec fn layouts_and_memory_available(&self) -> bool;

    // Expose the three counters on the same set whose contents the collector
    // sees. Rehash and resize perform the raw occupied-bucket transfers.
    fn counters(&self, set:&HashSet<Key>) -> (r:(usize,usize,usize))
        ensures r.0 == set@.len(), r.1 == self.room(set), r.2 == self.mask(set), r.2 < usize::MAX,
            set@.len() + self.room(set) <= max_keys(r.2);

    fn rehash(&self, set:&mut HashSet<Key>)
        ensures final(set)@ == old(set)@,
            hash::hash_set_wf(old(set)) ==> hash::hash_set_wf(final(set)),
            self.room(final(set)) + old(set)@.len() == max_keys(self.mask(old(set)));

    fn resize_buckets(&self, set:&mut HashSet<Key>, capacity:usize) -> (r:Result<(),Failure<Self::Layout>>)
        requires old(set)@.len() <= capacity,
        ensures final(set)@ == old(set)@,
            hash::hash_set_wf(old(set)) ==> hash::hash_set_wf(final(set)),
            self.layouts_and_memory_available() ==> r is Ok,
            r is Ok ==> self.room(final(set)) + old(set)@.len() >= capacity,
            r is Err ==> *final(set) == *old(set);
}

fn bucket_mask_to_capacity(bucket_mask:usize) -> (r:usize)
    requires bucket_mask < usize::MAX,
    ensures r == max_keys(bucket_mask), r < usize::MAX,
{ native!("bucket_capacity") }

fn reserve_rehash<B:Buckets>(buckets:&B, data:&mut HashSet<Key>, additional:usize,
    items:usize, room:usize, bucket_mask:usize)
    -> (r:Result<(),Failure<B::Layout>>)
    requires additional <= 1, additional > room, items == old(data)@.len(),
        room == buckets.room(old(data)), bucket_mask == buckets.mask(old(data)), bucket_mask < usize::MAX,
        items + room <= max_keys(bucket_mask),
    ensures final(data)@ == old(data)@,
        hash::hash_set_wf(old(data)) ==> hash::hash_set_wf(final(data)),
        r is Ok ==> buckets.room(final(data)) >= additional,
        r is Err ==> *final(data) == *old(data),
        buckets.layouts_and_memory_available() ==> r is Ok,
{
    // This request is reachable only when one more item does not fit. The
    // backend still has a representable item count before layout selection.
    assert(max_keys(bucket_mask) < usize::MAX);
    native!("raw_rehash")
}

pub(super) open spec fn reserved<B:Buckets>(buckets:&B, before:&HashSet<Key>, after:&HashSet<Key>,
    additional:usize, r:Result<(),Failure<B::Layout>>) -> bool {
    &&& after@ == before@
    &&& hash::hash_set_wf(before) ==> hash::hash_set_wf(after)
    &&& r is Ok ==> buckets.room(after) >= additional
    &&& r is Err ==> *after == *before
    &&& additional <= buckets.room(before) ==> r is Ok && *after == *before
    &&& buckets.layouts_and_memory_available() ==> r is Ok
}

fn raw_reserve<B:Buckets>(buckets:&B, data:&mut HashSet<Key>, additional:usize)
    -> (r:Result<(),Failure<B::Layout>>)
    requires additional <= 1,
    ensures reserved(buckets,old(data),final(data),additional,r),
{
    let (items, room, bucket_mask) = buckets.counters(data);
    native!("raw_reserve")
}

fn map_reserve<B:Buckets>(buckets:&B, data:&mut HashSet<Key>, additional:usize)
    -> (r:Result<(),Failure<B::Layout>>)
    requires additional <= 1,
    ensures reserved(buckets,old(data),final(data),additional,r),
{ native!("brown_map_reserve") }

fn set_reserve<B:Buckets>(buckets:&B, data:&mut HashSet<Key>, additional:usize)
    -> (r:Result<(),Failure<B::Layout>>)
    requires additional <= 1,
    ensures reserved(buckets,old(data),final(data),additional,r),
{ native!("brown_set_reserve") }

fn map_try_reserve_error<L>(err:Failure<L>) -> (r:Failure<L>)
    ensures r == err,
{ native!("std_reserve_error") }

pub(super) fn try_reserve<B:Buckets>(buckets:&B, data:&mut HashSet<Key>, additional:usize)
    -> (r:Result<(),Failure<B::Layout>>)
    requires additional <= 1,
    ensures reserved(buckets,old(data),final(data),additional,r),
{ native!("std_set_reserve") }

// This is the reserve request made by the actual insert's lookup, on the
// same table for which the returning fallible request established room.
fn insertion_grows<B:Buckets>(buckets:&B, data:&HashSet<Key>) -> (grows:bool)
    requires buckets.room(data) >= 1,
    ensures !grows,
{
    let (_, room, _) = buckets.counters(data);
    native!("insert_reserve")
}

pub(super) fn insert_reserved<B:Buckets>(buckets:&B, data:&mut HashSet<Key>, key:Key) -> (fresh:bool)
    requires buckets.room(old(data)) >= 1, hash::hash_set_wf(old(data)), hash::obeys_key_model::<Key>(),
    ensures final(data)@ == old(data)@.insert(key), fresh == !old(data)@.contains(key),
        hash::hash_set_wf(final(data)),
        forall|k:Key| k@ == key@ ==> #[trigger] final(data)@.contains(k),
{
    let grows = insertion_grows(buckets,data);
    assert(!grows);
    let ghost before = *data;
    let fresh = data.insert(key);
    proof { inserted(&before,data,key,fresh); }
    fresh
}

// The standard set's insertion relation uses Rust equality. Array equality
// examines all sixteen bytes, exactly the archive's physical-key relation.
proof fn inserted(before:&HashSet<[u8;16]>, after:&HashSet<[u8;16]>, key:[u8;16], fresh:bool)
    requires hash::obeys_key_model::<[u8;16]>(), hash::hash_set_wf(before),
        hash::hash_set_insert_ensures(before,after,key,fresh),
    ensures after@ == before@.insert(key), fresh == !before@.contains(key),
        forall|k:[u8;16]| k@ == key@ ==> #[trigger] after@.contains(k),
{
    broadcast use hash::group_hash_axioms;
    reveal(vstd::laws_eq::obeys_concrete_eq);
    assert forall|x:[u8;16], y:[u8;16]| #[trigger] x.eq_spec(&y) <==> x == y by {
        if x.eq_spec(&y) { assert(x@ =~= y@); assert(x =~= y); }
    }
    assert(vstd::laws_eq::obeys_concrete_eq::<[u8;16]>());
    assert(hash::hash_set_inv(before));
    assert(after@ == before@.insert(key));
    assert forall|k:[u8;16]| k@ == key@ implies #[trigger] after@.contains(k) by { assert(k =~= key); }
}

}
