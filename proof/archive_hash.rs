//! Returning reservation for the thin collector's pinned standard set.

use provider::Seed;
use std::collections::HashSet;
#[path = "archive_hash_control.rs"]
mod control;
#[path = "archive_hash_lanes.rs"]
mod lanes;
#[path = "archive_hash_live.rs"]
mod live;
#[path = "archive_hash_provider.rs"]
mod provider;
#[path = "archive_hash_transfer.rs"]
mod transfer;
pub(super) use live::{new_set, ready};
pub(super) use transfer::Storage;
use vstd::prelude::*;

verus! {

pub(super) type Key = [u8; 16];

// The allocation payload is the requested layout. Both libraries preserve it.
pub(super) enum Failure<L> { CapacityOverflow, AllocError { layout:L } }
type Refusal<L> = Ghost<Option<Failure<L>>>;

pub(super) open spec fn max_keys(mask:usize) -> nat {
    if mask < 8 { mask as nat } else { ((mask as nat + 1) / 8) * 7 }
}

pub(super) trait Buckets: live::Live {
    // Read the three counters on the same set whose contents the collector sees.
    fn counters(&self, set:&HashSet<Key>) -> (r:(usize,usize,usize))
        requires ready(self,set),
        ensures r.0 == set@.len(), r.1 == self.room(set), r.2 == self.mask(set), r.2 < usize::MAX,
            set@.len() + self.room(set) <= max_keys(r.2);
}

fn bucket_mask_to_capacity(bucket_mask:usize) -> (r:usize)
    requires bucket_mask < usize::MAX,
    ensures r == max_keys(bucket_mask), r < usize::MAX,
{ native!("bucket_capacity") }

fn insert_only_rehash<B:Buckets>(buckets:&B, data:&mut HashSet<Key>)
    requires false,
{}

fn reserve_rehash<B:Buckets>(buckets:&B, data:&mut HashSet<Key>, refusal:&mut Refusal<B::Layout>, additional:usize,
    items:usize, room:usize, bucket_mask:usize, builder:Seed)
    -> (r:Result<(),Failure<B::Layout>>)
    requires old(refusal)@ is None, additional <= 1, additional > room, items == old(data)@.len(),
        room == buckets.room(old(data)), bucket_mask == buckets.mask(old(data)), bucket_mask < usize::MAX,
        items + room == max_keys(bucket_mask), ready(buckets,old(data)), builder == buckets.seed(old(data)),
    ensures final(refusal)@ == r.err(), final(data)@ == old(data)@, buckets.seed(final(data)) == buckets.seed(old(data)),
        ready(buckets,final(data)),
        r is Ok ==> buckets.room(final(data)) >= additional,
        r is Err ==> *final(data) == *old(data),
        items + additional <= buckets.key_limit() ==> r is Ok,
{
    // This request is reachable only when one more item does not fit. The
    // backend still has a representable item count before layout selection.
    assert(max_keys(bucket_mask) < usize::MAX);
    native!("raw_rehash")
}

pub(super) open spec fn reserved<B:Buckets>(buckets:&B, before:&HashSet<Key>, after:&HashSet<Key>,
    additional:usize, r:Result<(),Failure<B::Layout>>) -> bool {
    &&& after@ == before@
    &&& buckets.seed(after) == buckets.seed(before)
    &&& ready(buckets,after)
    &&& r is Ok ==> buckets.room(after) >= additional
    &&& r is Err ==> *after == *before
    &&& additional <= buckets.room(before) ==> r is Ok && *after == *before
    &&& before@.len() + additional <= buckets.key_limit() ==> r is Ok
}

fn raw_reserve<B:Buckets>(buckets:&B, data:&mut HashSet<Key>, refusal:&mut Refusal<B::Layout>, additional:usize, builder:Seed)
    -> (r:Result<(),Failure<B::Layout>>)
    requires old(refusal)@ is None, additional <= 1, ready(buckets,old(data)), builder == buckets.seed(old(data)),
    ensures final(refusal)@ == r.err(), reserved(buckets,old(data),final(data),additional,r),
{
    let (items, room, bucket_mask) = buckets.counters(data);
    native!("raw_reserve")
}

fn map_reserve<B:Buckets>(buckets:&B, data:&mut HashSet<Key>, refusal:&mut Refusal<B::Layout>, additional:usize)
    -> (r:Result<(),Failure<B::Layout>>)
    requires old(refusal)@ is None, additional <= 1, ready(buckets,old(data)),
    ensures final(refusal)@ == r.err(), reserved(buckets,old(data),final(data),additional,r),
{ native!("brown_map_reserve") }

fn set_reserve<B:Buckets>(buckets:&B, data:&mut HashSet<Key>, refusal:&mut Refusal<B::Layout>, additional:usize)
    -> (r:Result<(),Failure<B::Layout>>)
    requires old(refusal)@ is None, additional <= 1, ready(buckets,old(data)),
    ensures final(refusal)@ == r.err(), reserved(buckets,old(data),final(data),additional,r),
{ native!("brown_set_reserve") }

fn map_try_reserve_error<L>(err:Failure<L>) -> (r:Failure<L>)
    ensures r == err,
{ native!("std_reserve_error") }

pub(super) fn try_reserve<B:Buckets>(buckets:&B, data:&mut HashSet<Key>, refusal:&mut Refusal<B::Layout>, additional:usize)
    -> (r:Result<(),Failure<B::Layout>>)
    requires old(refusal)@ is None, additional <= 1, ready(buckets,old(data)),
    ensures final(refusal)@ == r.err(), reserved(buckets,old(data),final(data),additional,r),
{ native!("std_set_reserve") }

// This is the reserve request made by the actual insert's lookup, on the
// same table for which the returning fallible request established room.
fn insertion_grows<B:Buckets>(buckets:&B, data:&HashSet<Key>) -> (grows:bool)
    requires ready(buckets,data), buckets.room(data) >= 1,
    ensures !grows,
{
    let (_, room, _) = buckets.counters(data);
    native!("insert_reserve")
}

pub(super) fn insert_reserved<B:Buckets>(buckets:&B, data:&mut HashSet<Key>, key:Key) -> (fresh:bool)
    requires buckets.room(old(data)) >= 1, ready(buckets,old(data)),
    ensures final(data)@ == old(data)@.insert(key), fresh == !old(data)@.contains(key),
        ready(buckets,final(data)), buckets.seed(final(data)) == buckets.seed(old(data)),
        forall|k:Key| k@ == key@ ==> #[trigger] final(data)@.contains(k),
{
    let fresh = native!("live_std_set_insert");
    assert forall|k:Key| k@ == key@ implies #[trigger] data@.contains(k) by { assert(k =~= key); }
    fresh
}

}
