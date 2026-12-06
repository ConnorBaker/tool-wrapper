//! Consecutive file-backed reads share one cache. Only a first miss for a
//! region can occupy another cell. Stop at the first actual read error.

use super::{Interval, covers, misses};
use vstd::prelude::*;

verus! {
#[derive(Copy, Clone, PartialEq, Eq)]
pub(crate) enum ReadFailure { Os(i32), UnexpectedEof, Allocation, AddressRange }

pub(crate) proof fn room(keys:Seq<Interval>, allowed:Set<Interval>, at:u64, n:u64)
    requires keys.no_duplicates(), keys.to_set().subset_of(allowed), allowed.contains((at,n)),
        misses(keys,keys.len() as int,at,n),
    ensures keys.len() < allowed.len(), !keys.contains((at,n)),
{
    keys.unique_seq_to_set();
    if keys.contains((at,n)) {
        let i = choose|i:int| 0 <= i < keys.len() && keys[i] == (at,n);
        assert(covers(keys[i],at,n));
    }
    keys.to_set().lemma_subset_not_in_lt(allowed,(at,n));
}

// The retained intervals are the successful, nonempty in-bounds misses.
pub(crate) open spec fn collected(size: nat, calls: Seq<Interval>) -> Seq<Interval>
    decreases calls.len(),
{
    if calls.len() == 0 { Seq::empty() }
    else {
        let (at,n) = calls.last();
        let kept = collected(size,calls.drop_last());
        if n > 0 && at + n <= size && misses(kept,kept.len() as int,at,n) {
            kept.push((at,n))
        } else { kept }
    }
}

pub(crate) open spec fn may_fail(size: nat, calls: Seq<Interval>) -> bool {
    calls.len() > 0 && {
        let (at,n) = calls.last();
        let kept = collected(size,calls.drop_last());
        n > 0 && at + n <= size && misses(kept,kept.len() as int,at,n)
    }
}

pub(crate) open spec fn retained(size: nat, calls: Seq<Interval>, failed: bool) -> Seq<Interval> {
    collected(size,if failed { calls.drop_last() } else { calls })
}

pub(crate) open spec fn load_requests(kept:Seq<Interval>, terminal:Option<(Interval,ReadFailure)>) -> Seq<Interval> {
    match terminal { None => kept, Some((last,_)) => kept.push(last) }
}

}
