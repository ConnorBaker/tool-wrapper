//! Consecutive file-backed reads share one cache. Only a first miss for a
//! region can occupy another cell. Stop at the first actual read error.

use super::{Block, CacheState, Slot, covers, misses, read};
use crate::file_bytes::located;
use vstd::prelude::*;

verus! {
pub(crate) type Interval = (u64,u64);
pub(crate) type Request = (u64,u64,Option<i32>);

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

pub(crate) open spec fn schedule(image:Seq<u8>, blocks:Seq<Block>, requests:Seq<Request>)
    -> (Seq<Block>, Seq<Interval>, Option<i32>)
    decreases requests.len(),
{
    if requests.len() == 0 { (blocks,Seq::empty(),None) }
    else {
        let (at,n,error) = requests.first();
        if misses(blocks,blocks.len() as int,at,n) {
            match error {
                Some(e) => (blocks,seq![(at,n)],Some(e)),
                None => {
                    let (after,loads,e) = schedule(image,blocks.push((at,image.subrange(at as int,at as int+n))),requests.drop_first());
                    (after,seq![(at,n)] + loads,e)
                },
            }
        } else { schedule(image,blocks,requests.drop_first()) }
    }
}

pub(crate) open spec fn permitted(image:Seq<u8>, allowed:Set<Interval>, requests:Seq<Request>) -> bool {
    forall|i:int| 0 <= i < requests.len() ==> {
        let (at,n,_) = #[trigger] requests[i]; allowed.contains((at,n)) && at as int+n <= image.len()
    }
}

/// Each successful load retains another distinct interval. A terminal failed
/// load occurs at the end of the physical prefix and occupies no cell.
pub(crate) proof fn admitted_prefix(image:Seq<u8>, blocks:Seq<Block>, allowed:Set<Interval>, requests:Seq<Request>)
    requires valid(image,blocks,allowed), permitted(image,allowed,requests),
    ensures ({
        let (after,loads,e) = schedule(image,blocks,requests);
        &&& valid(image,after,allowed) && after.len() >= blocks.len() && after.take(blocks.len() as int) == blocks
        &&& loads.len() + blocks.len() <= allowed.len()
        &&& e is Some ==> loads.len() > 0
        &&& keys(after) == keys(blocks) + (if e is Some { loads.drop_last() } else { loads })
    }),
    decreases requests.len(),
{
    let k = keys(blocks);
    k.unique_seq_to_set();
    assert forall|q:Interval| #[trigger] k.to_set().contains(q) implies allowed.contains(q) by {
        let i = choose|i:int| 0 <= i < k.len() && k[i] == q;
        assert(key(blocks[i]) == q);
    }
    vstd::set_lib::lemma_len_subset(k.to_set(),allowed);
    assert(blocks.take(blocks.len() as int) =~= blocks);
    if requests.len() == 0 {
        assert(k + Seq::<Interval>::empty() =~= k);
        return;
    }
    let (at,n,errno) = requests[0];
    let tail = requests.drop_first();
    assert forall|i:int| 0 <= i < tail.len() implies tail[i] == #[trigger] requests[i+1] by {};
    if !misses(blocks,blocks.len() as int,at,n) {
        admitted_prefix(image,blocks,allowed,tail);
    } else {
        room(image,blocks,allowed,at,n);
        if errno is None {
            let next = blocks.push((at,image.subrange(at as int,at as int+n)));
            assert(keys(next) =~= k.push((at,n)));
            admitted_prefix(image,next,allowed,tail);
            let (after,loads,e) = schedule(image,next,tail);
            assert forall|i:int| 0 <= i < blocks.len() implies #[trigger] after[i] == blocks[i] by {
                assert(after.take(next.len() as int)[i] == next[i]);
            }
            assert(after.take(blocks.len() as int) =~= blocks);
            let all = seq![(at,n)] + loads;
            if e is Some {
                assert(all.drop_last() =~= seq![(at,n)] + loads.drop_last());
                assert(keys(after) =~= k + all.drop_last());
            } else { assert(keys(after) =~= k + all); }
        } else {
            assert(k + seq![(at,n)].drop_last() =~= k);
        }
    }
}

pub(crate) fn history<C:Slot>(slots:&[C], image:&[u8], requests:&[Request],
    Ghost(allowed):Ghost<Set<Interval>>, state:&mut Tracked<CacheState>) -> (error:Option<i32>)
    requires
        old(state)@@.blocks.len() <= slots.len(), allowed.len() <= slots.len(),
        forall|i:int| 0 <= i < slots.len() ==> (#[trigger] slots@[i]).address() == (old(state)@@.owner,i),
        valid(image@,old(state)@@.blocks,allowed),
        permitted(image@,allowed,requests@),
    ensures ({
        let (after,loads,e) = schedule(image@,old(state)@@.blocks,requests@);
        &&& error == e && final(state)@@.owner == old(state)@@.owner
        &&& final(state)@@.blocks == after && valid(image@,after,allowed)
        &&& final(state)@@.loads == old(state)@@.loads + loads
    }),
    decreases requests.len(),
{
    if requests.is_empty() { return None; }
    let (at,n,error) = requests[0];
    assert(at as int + n <= image.len());
    let ghost before = state@@.blocks;
    let ghost cold = misses(before,before.len() as int,at,n);
    proof { if cold { room(image@,before,allowed,at,n); } }
    let result = read(slots,at,n,
        |p:u64,count:u64| -> (r:Result<Vec<u8>,i32>)
            requires cold, p == at, count == n,
            ensures match error {
                Some(e) => r == Err(e),
                None => r matches Ok(bytes) && bytes@ == image@.subrange(at as int,at as int+n),
            },
        {
            if let Some(e) = error { return Err(e); }
            let mut bytes = Vec::new();
            bytes.extend_from_slice(&image[p as usize..(p+count) as usize]);
            assert(bytes@ =~= image@.subrange(at as int,at as int+n));
            Ok(bytes)
        }, state);
    match result {
        Err(Some(e)) => { return Some(e); }
        Err(None) => { unreached() }
        Ok(part) => { proof {
            if cold {
                assert(keys(state@@.blocks) =~= keys(before).push((at,n)));
            } else {
                let i = choose|i:int| 0 <= i < before.len() && misses(before,i,at,n) && covers(#[trigger] before[i],at,n)
                    && part@ == before[i].1.subrange(at - before[i].0,at - before[i].0 + n)
                    && forall|im:Seq<u8>| #[trigger] located(im,before[i].0 as int,before[i].1) ==>
                        located(im,at as int,part@);
                assert(located(image@,before[i].0 as int,before[i].1));
            }
            assert(located(image@,at as int,part@) && part.len() == n);
            }
        }
    }
    let rest = &requests[1..];
    assert(rest@ =~= requests@.drop_first());
    history(slots,image,rest,Ghost(allowed),state)
}
}

verus! {
pub(crate) open spec fn frozen(requests:Seq<Request>, fault:Option<(Interval,i32)>) -> Seq<Request> {
    requests.map_values(|r:Request| (r.0,r.1,match fault {
        Some((q,e)) if q == (r.0,r.1) => Some(e), _ => None,
    }))
}

/// Only the terminal cold interval needs a failing errno in the static oracle.
pub(crate) proof fn static_errno(image:Seq<u8>, blocks:Seq<Block>, allowed:Set<Interval>, requests:Seq<Request>) -> (consumed:nat)
    requires permitted(image,allowed,requests),
    ensures ({
        let (after,loads,e) = schedule(image,blocks,requests);
        let fault = match e { Some(v) => Some((loads.last(),v)), None => None };
        &&& consumed <= requests.len() && (e is None ==> consumed == requests.len())
        &&& schedule(image,blocks,requests.take(consumed as int)) == (after,loads,e)
        &&& schedule(image,blocks,frozen(requests,fault)) == (after,loads,e)
        &&& e is Some ==> consumed > 0 && requests[consumed-1] == (loads.last().0,loads.last().1,e)
            && forall|i:int| 0 <= i < consumed-1 ==> ((#[trigger] requests[i]).0,requests[i].1) != loads.last()
        &&& e is Some ==> loads.len() > 0 && misses(blocks,blocks.len() as int,loads.last().0,loads.last().1)
    }),
    decreases requests.len(),
{
    if requests.len() == 0 { return 0; }
    let (a,n,err) = requests.first();
    let cold = misses(blocks,blocks.len() as int,a,n);
    let tail = requests.drop_first();
    let (after,loads,e) = schedule(image,blocks,requests);
    let fault = match e { Some(v) => Some((loads.last(),v)), None => None };
    assert(frozen(requests,fault).drop_first() =~= frozen(tail,fault));
    if !cold || err is None {
        let next = if cold { blocks.push((a,image.subrange(a as int,a as int+n))) } else { blocks };
        let j = static_errno(image,next,allowed,tail);
        assert(requests.take(j as int+1).drop_first() =~= tail.take(j as int));
        let (_,later,ending) = schedule(image,next,tail);
        if let Some(v) = ending {
            let q = loads.last();
            assert forall|i:int| 0 <= i < blocks.len() implies !covers(#[trigger] blocks[i],q.0,q.1) by {
                assert(blocks[i] == next[i]);
            }
            if cold { assert(!covers(next[blocks.len() as int],q.0,q.1)); }
            assert(q != (a,n));
            assert forall|i:int| 0 <= i < j implies ((#[trigger] requests[i]).0,requests[i].1) != q by {
                if i > 0 { assert(requests[i] == tail[i-1]); }
            }
        }
        j+1
    } else { 1 }
}
}
