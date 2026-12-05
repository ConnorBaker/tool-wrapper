//! Select the first containing block or load the first vacant cell.

#[cfg(verus_keep_ghost)]
use crate::file_bytes::located;
use crate::file_bytes::{range_end, within};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "../../proof/elf_metadata_cache.rs"]
pub(crate) mod history;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const SLOTS: usize = 5;

verus! {
    pub(crate) type Block = (u64, Seq<u8>);

    pub(crate) struct CacheView {
        pub(crate) owner: int,
        pub(crate) blocks: Seq<Block>,
        pub(crate) loads: Seq<(u64,u64)>,
    }

    /// Authority for one native cache, issued at the fresh-array boundary.
    pub(crate) tracked struct CacheState { ghost inner: CacheView }

    impl View for CacheState {
        type V = CacheView;
        closed spec fn view(&self) -> CacheView { self.inner }
    }

    pub(crate) open spec fn covers(b:Block, at:u64, len:u64) -> bool {
        b.0 <= at && at as int + len <= b.0 as int + b.1.len()
    }

    pub(crate) open spec fn misses(blocks:Seq<Block>, n:int, at:u64,len:u64) -> bool {
        forall|i:int| 0 <= i < n ==> !covers(#[trigger] blocks[i],at,len)
    }
}

// Each get reads the cell identified by (array, index). A successful
// get_or_init appends exactly its input; the positioned reader cannot reenter
// this private cache. Both operations borrow from the actual OnceCell.
proof_trait! {
    trait Slot {
        spec { spec fn address(&self) -> (int,int); }
        fn block<'a>(&'a self, #[cfg(verus_keep_ghost)] state:&Tracked<CacheState>)
            -> (r: Option<&'a (u64,Vec<u8>)>) {
            requires self.address().0 == state@@.owner, self.address().1 >= 0,
            ensures match r {
                Some(block) => self.address().1 < state@@.blocks.len()
                    && (block.0,block.1@) == state@@.blocks[self.address().1],
                None => self.address().1 >= state@@.blocks.len(),
            },
        }
        fn store<'a>(&'a self, block:(u64,Vec<u8>), #[cfg(verus_keep_ghost)] state:&mut Tracked<CacheState>)
            -> (retained: &'a (u64,Vec<u8>)) {
            requires self.address() == (old(state)@@.owner,old(state)@@.blocks.len() as int),
            ensures *retained == block, final(state)@@.owner == old(state)@@.owner,
                final(state)@@.loads == old(state)@@.loads,
                final(state)@@.blocks == old(state)@@.blocks.push((block.0,block.1@)),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Slot for std::cell::OnceCell<(u64, Vec<u8>)> {
    fn block(&self) -> Option<&(u64, Vec<u8>)> {
        self.get()
    }
    fn store(&self, block: (u64, Vec<u8>)) -> &(u64, Vec<u8>) {
        self.get_or_init(|| block)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        old(state)@@.blocks.len() <= slots.len(),
        forall|i:int| 0 <= i < slots.len() ==> (#[trigger] slots@[i]).address() == (old(state)@@.owner,i),
        old(state)@@.blocks.len() < slots.len() && misses(old(state)@@.blocks,old(state)@@.blocks.len() as int,at,len)
            ==> load.requires((at,len)),
    ensures ({
        let before = old(state)@@.blocks;
        let after = final(state)@@.blocks;
        &&& final(state)@@.owner == old(state)@@.owner
        &&& final(state)@@.loads == if before.len() < slots.len() && misses(before,before.len() as int,at,len) {
            old(state)@@.loads.push((at,len))
        } else { old(state)@@.loads }
        &&& if misses(before,before.len() as int,at,len) {
            if before.len() == slots.len() { result == Err(None) && after == before }
            else { match result {
                Ok(part) => after == before.push((at,part@)) &&
                    exists|bytes:Vec<u8>| #[trigger] load.ensures((at,len),Ok(bytes)) && part@ == bytes@,
                Err(Some(e)) => after == before && load.ensures((at,len), Err(e)),
                Err(None) => false,
            } }
        } else {
            &&& after == before
            &&& result matches Ok(part) && part.len() == len
            &&& exists|i:int| 0 <= i < before.len() && misses(before,i,at,len) && covers(#[trigger] before[i],at,len)
                && result->Ok_0@ == before[i].1.subrange(at - before[i].0,at - before[i].0 + len)
                && forall|image:Seq<u8>| #[trigger] located(image,before[i].0 as int,before[i].1) ==>
                    located(image,at as int,result->Ok_0@)
        }
    }),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::needless_lifetimes,
        reason = "Verus also borrows the cache token"
    )
)]
pub(super) fn read<'a, C: Slot, E, L: FnOnce(u64, u64) -> Result<Vec<u8>, E>>(
    slots: &'a [C],
    at: u64,
    len: u64,
    load: L,
    #[cfg(verus_keep_ghost)] state: &mut Tracked<CacheState>,
) -> Result<&'a [u8], Option<E>> {
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant state@ == old(state)@, iter.index() <= state@@.blocks.len(),
            misses(state@@.blocks,iter.index(),at,len),
    ))]
    for cell in slots {
        if let Some((base, block)) = cell.block(
            #[cfg(verus_keep_ghost)]
            state,
        ) {
            if let Some(part) = within(block, *base, at, len) {
                return Ok(part);
            }
        } else {
            proof! {
                let tracked cache = state.borrow_mut();
                cache.inner.loads = cache.inner.loads.push((at,len));
            }
            return match load(at, len) {
                Ok(bytes) => {
                    let retained = cell.store(
                        (at, bytes),
                        #[cfg(verus_keep_ghost)]
                        state,
                    );
                    Ok(&retained.1)
                }
                Err(error) => Err(Some(error)),
            };
        }
    }
    Err(None)
}

/// Enforce the object's recorded size before serving memory or positioned reads.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        image is None && len > 0 && at as int + len <= size ==> positioned.requires((at,len)),
    ensures
        if at as int + len > size { r is Err }
        else if len == 0 { r matches Ok(part) && part.len() == 0 }
        else { match image {
            Some(bytes) => if at as int + len <= bytes.len() {
                r matches Ok(part) && part.len() == len && located(bytes@,at as int,part@)
            } else { r is Err },
            None => positioned.ensures((at,len),r),
        } },
))]
pub(super) fn bytes_at<'a, F: FnOnce(u64, u64) -> Result<&'a [u8], ()>>(
    size: u64,
    image: Option<&'a [u8]>,
    at: u64,
    len: u64,
    positioned: F,
) -> Result<&'a [u8], ()> {
    range_end(at, len, size).ok_or(())?;
    if len == 0 {
        return Ok(&[]);
    }
    match image {
        Some(bytes) => within(bytes, 0, at, len).ok_or(()),
        None => positioned(at, len),
    }
}

// Check the OnceCell adapter, including borrow retention, retry, and exhaustion.
#[test]
fn five_slot_read_prefix() {
    use std::cell::OnceCell;

    let cells: [OnceCell<(u64, Vec<u8>)>; SLOTS] = Default::default();
    let mut observed = Vec::new();
    let mut request = |at, n, reply| {
        read(&cells, at, n, |p, len| {
            observed.push((p, len));
            reply
        })
    };

    let first = request(100, 4, Ok(vec![1, 2, 3, 4])).unwrap();
    assert_eq!(request(102, 4, Err(37)), Err(Some(37)));
    for i in 1..5 {
        request(100 + 2 * i, 4, Ok(vec![i as u8; 4])).unwrap();
    }
    assert_eq!(
        request(102, 2, Err(1)).unwrap().as_ptr(),
        first[2..].as_ptr()
    );
    assert_eq!(request(120, 1, Err(2)), Err(None));
    assert_eq!(
        observed,
        [(100, 4), (102, 4), (102, 4), (104, 4), (106, 4), (108, 4)]
    );
}
