//! Consecutive file-backed reads share one cache. Only a first miss for a
//! region can occupy another cell. Stop at the first actual read error.

use super::{Interval, covers, misses};
use vstd::prelude::*;

verus! {
#[derive(Copy, Clone, PartialEq, Eq)]
pub(crate) enum ReadFailure { Os(i32), UnexpectedEof, Allocation, AddressRange }

pub(crate) open spec fn valid(keys:Seq<Interval>, allowed:Set<Interval>) -> bool {
    &&& keys.no_duplicates()
    &&& forall|i:int| 0 <= i < keys.len() ==> allowed.contains(#[trigger] keys[i])
}

pub(crate) proof fn room(keys:Seq<Interval>, allowed:Set<Interval>, at:u64, n:u64)
    requires valid(keys,allowed), allowed.contains((at,n)), misses(keys,keys.len() as int,at,n),
    ensures keys.len() < allowed.len(), !keys.contains((at,n)),
{
    keys.unique_seq_to_set();
    assert forall|q:Interval| #[trigger] keys.to_set().contains(q) implies allowed.contains(q) by {
        let i = choose|i:int| 0 <= i < keys.len() && keys[i] == q;
        assert(allowed.contains(keys[i]));
    }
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

pub(crate) proof fn bounded_prefix(size: nat, allowed: Set<Interval>, calls: Seq<Interval>, failed: bool)
    requires
        forall|i:int| 0 <= i < calls.len() ==> allowed.contains(#[trigger] calls[i]),
        failed ==> may_fail(size,calls),
    ensures
        valid(retained(size,calls,failed),allowed),
        retained(size,calls,failed).len() + (if failed { 1int } else { 0int }) <= allowed.len(),
    decreases calls.len(),
{
    if calls.len() == 0 { return; }
    let prior = calls.drop_last();
    assert forall|i:int| 0 <= i < prior.len() implies allowed.contains(#[trigger] prior[i]) by {
        assert(prior[i] == calls[i]);
    }
    bounded_prefix(size,allowed,prior,false);
    let kept = collected(size,prior);
    let (at,n) = calls.last();
    if n > 0 && at+n <= size && misses(kept,kept.len() as int,at,n) {
        assert(allowed.contains(calls[calls.len()-1]));
        room(kept,allowed,at,n);
        if !failed {
            let next = kept.push((at,n));
            assert forall|i:int| 0 <= i < next.len() implies allowed.contains(#[trigger] next[i]) by {
                if i < kept.len() { assert(next[i] == kept[i]); }
            }
        }
    }
}
}
