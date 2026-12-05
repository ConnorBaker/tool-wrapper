//! Consecutive file-backed reads share one cache. Only a first miss for a
//! region can occupy another cell. Stop at the first actual read error.

use super::{Block, covers, misses};
use crate::file_bytes::located;
use vstd::prelude::*;

verus! {
#[derive(Copy, Clone, PartialEq, Eq)]
pub(crate) enum ReadFailure { Os(i32), UnexpectedEof, Allocation, AddressRange }

pub(crate) type Interval = (u64,u64);

pub(crate) open spec fn key(block:Block) -> Interval { (block.0,block.1.len() as u64) }

pub(crate) open spec fn keys(blocks:Seq<Block>) -> Seq<Interval> { blocks.map_values(|b| key(b)) }

pub(crate) open spec fn valid(image:Seq<u8>, blocks:Seq<Block>, allowed:Set<Interval>) -> bool {
    &&& keys(blocks).no_duplicates()
    &&& forall|i:int| 0 <= i < blocks.len() ==> {
        let b = #[trigger] blocks[i];
        &&& b.1.len() <= u64::MAX && allowed.contains(key(b))
        &&& located(image,b.0 as int,b.1)
    }
}

pub(crate) proof fn room(image:Seq<u8>, blocks:Seq<Block>, allowed:Set<Interval>, at:u64, n:u64)
    requires valid(image,blocks,allowed), allowed.contains((at,n)), misses(blocks,blocks.len() as int,at,n),
    ensures blocks.len() < allowed.len(), !keys(blocks).contains((at,n)),
{
    let k = keys(blocks);
    k.unique_seq_to_set();
    assert forall|q:Interval| #[trigger] k.to_set().contains(q) implies allowed.contains(q) by {
        let i = choose|i:int| 0 <= i < k.len() && k[i] == q;
        assert(key(blocks[i]) == q);
    }
    if k.contains((at,n)) {
        let i = choose|i:int| 0 <= i < k.len() && k[i] == (at,n);
        assert(covers(blocks[i], at, n));
    }
    k.to_set().lemma_subset_not_in_lt(allowed,(at,n));
}

pub(crate) proof fn keep(image:Seq<u8>, blocks:Seq<Block>, allowed:Set<Interval>, at:u64, n:u64, bytes:Seq<u8>)
    requires valid(image,blocks,allowed), allowed.contains((at,n)), misses(blocks,blocks.len() as int,at,n),
        bytes.len() == n, located(image,at as int,bytes),
    ensures valid(image,blocks.push((at,bytes)),allowed),
{
    room(image,blocks,allowed,at,n);
    let next = blocks.push((at,bytes));
    assert(keys(next) =~= keys(blocks).push((at,n)));
    assert forall|i:int| 0 <= i < next.len() implies {
        let b = #[trigger] next[i];
        b.1.len() <= u64::MAX && allowed.contains(key(b)) && located(image,b.0 as int,b.1)
    } by {
        if i < blocks.len() { assert(next[i] == blocks[i]); }
    }
}

// Successful earlier demands determine which blocks are present when the
// final demand is issued. Only that demand can supply a terminal failure.
pub(crate) open spec fn schedule(image: Seq<u8>, calls: Seq<Interval>, failed: bool)
    -> (Seq<Block>, Seq<Interval>)
    decreases calls.len(),
{
    if calls.len() == 0 { (Seq::empty(), Seq::empty()) }
    else {
        let (at,n) = calls.last();
        let (kept,loads) = schedule(image,calls.drop_last(),false);
        if n > 0 && at + n <= image.len() && misses(kept,kept.len() as int,at,n) {
            let after = if !failed {
                kept.push((at,image.subrange(at as int, at+n)))
            } else { kept };
            (after, loads.push((at,n)))
        } else { (kept,loads) }
    }
}

pub(crate) open spec fn may_fail(image: Seq<u8>, calls: Seq<Interval>) -> bool {
    &&& calls.len() > 0
    &&& ({
        let (at,n) = calls.last();
        let (kept,_) = schedule(image,calls.drop_last(),false);
        n > 0 && at + n <= image.len() && misses(kept,kept.len() as int,at,n)
    })
}

pub(crate) proof fn bounded_prefix(image: Seq<u8>, allowed: Set<Interval>, calls: Seq<Interval>, failed: bool)
    requires
        forall|i:int| 0 <= i < calls.len() ==> allowed.contains(#[trigger] calls[i]),
        failed ==> may_fail(image,calls),
    ensures ({
        let (kept,loads) = schedule(image,calls,failed);
        &&& valid(image,kept,allowed)
        &&& loads.len() <= allowed.len()
        &&& if failed {
            &&& loads.len() > 0 && loads.last() == calls.last()
            &&& keys(kept) == loads.drop_last()
            &&& misses(kept,kept.len() as int,calls.last().0,calls.last().1)
        } else { keys(kept) == loads }
    }),
    decreases calls.len(),
{
    if calls.len() == 0 {
        assert(keys(Seq::<Block>::empty()) =~= Seq::<Interval>::empty());
        return;
    }
    let prior = calls.drop_last();
    assert forall|i:int| 0 <= i < prior.len() implies allowed.contains(#[trigger] prior[i]) by {
        assert(prior[i] == calls[i]);
    }
    bounded_prefix(image,allowed,prior,false);
    let (kept,loads) = schedule(image,prior,false);
    let (at,n) = calls.last();
    if n > 0 && at + n <= image.len() && misses(kept,kept.len() as int,at,n) {
        assert(allowed.contains(calls[calls.len()-1]));
        room(image,kept,allowed,at,n);
        if failed {
            assert(loads.push((at,n)).drop_last() =~= loads);
        } else {
            let part = image.subrange(at as int,at+n);
            keep(image,kept,allowed,at,n,part);
            assert(keys(kept.push((at,part))) =~= loads.push((at,n)));
        }
    }
}
}
