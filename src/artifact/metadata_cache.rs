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

verus! {
    pub(crate) open spec fn snapshot(image:Seq<u8>, blocks:Seq<Block>) -> bool {
        forall|i:int| 0 <= i < blocks.len() ==> located(image,(#[trigger] blocks[i]).0 as int,blocks[i].1)
    }

    pub(crate) open spec fn retained(before:Seq<Block>, after:Seq<Block>, at:u64, n:u64, bytes:Seq<u8>) -> bool {
        exists|i:int| 0 <= i < after.len() && misses(before,i,at,n) &&
            covers(#[trigger] after[i],at,n) && bytes == after[i].1.subrange(at-after[i].0,at-after[i].0+n)
    }

    pub(crate) open spec fn owns<C:Slot>(slots:Seq<C>, cache:CacheView) -> bool {
        &&& cache.blocks.len() <= slots.len()
        &&& forall|i:int| 0 <= i < slots.len() ==> (#[trigger] slots[i]).address() == (cache.owner,i)
    }
}

verus! {
    pub(crate) open spec fn needs_load(before:CacheView, capacity:nat, at:u64,len:u64) -> bool {
        before.blocks.len() < capacity && misses(before.blocks,before.blocks.len() as int,at,len)
    }

    #[verifier::prophetic]
    pub(crate) open spec fn positioned<E,F:FnOnce(u64,u64)->Result<Vec<u8>,E>>(load:F, image:Seq<u8>,at:u64,len:u64) -> bool {
        &&& load.requires((at,len))
        &&& forall|bytes:Vec<u8>| #[trigger] load.ensures((at,len),Ok(bytes)) ==>
            at as int + len <= image.len() && bytes@ == image.subrange(at as int,at as int+len)
    }

    #[verifier::prophetic]
    pub(crate) open spec fn file_reply<E,F:FnOnce(u64,u64)->Result<Vec<u8>,E>>(image:Seq<u8>,at:u64,len:u64,
        capacity:nat, before:CacheView, after:CacheView, prior:Option<E>, error:Option<E>, load:F, r:Result<&[u8],()>) -> bool {
        let fetch = prior is None && needs_load(before,capacity,at,len);
        &&& after.owner == before.owner
        &&& snapshot(image,before.blocks) ==> snapshot(image,after.blocks)
        &&& after.loads == if fetch { before.loads.push((at,len)) } else { before.loads }
        &&& (r matches Ok(part) ==> part.len() == len && located(image,at as int,part@)
                && retained(before.blocks,after.blocks,at,len,part@))
        &&& if fetch {
            match r {
                Ok(part) => after.blocks == before.blocks.push((at,part@)) && error is None &&
                    exists|bytes:Vec<u8>| #[trigger] load.ensures((at,len),Ok(bytes)) && bytes@ == part@,
                Err(()) => after.blocks == before.blocks && (error matches Some(e) && load.ensures((at,len),Err(e))),
            }
        } else {
            &&& after.blocks == before.blocks && error == prior
            &&& r.is_ok() == (prior is None && !misses(before.blocks,before.blocks.len() as int,at,len))
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires (*old(pending)) is None ==> owns(slots@,old(state)@@) && snapshot(source@,old(state)@@.blocks),
        (*old(pending)) is None && needs_load(old(state)@@,slots.len() as nat,at,len) ==>
            positioned(load,source@,at,len),
    ensures file_reply(source@,at,len,slots.len() as nat,old(state)@@,final(state)@@,
        *old(pending),*final(pending),load,r),
))]
pub(super) fn file_at<'a, C: Slot, E, F: FnOnce(u64, u64) -> Result<Vec<u8>, E>>(
    slots: &'a [C],
    at: u64,
    len: u64,
    pending: &mut Option<E>,
    load: F,
    #[cfg(verus_keep_ghost)] source: Ghost<Seq<u8>>,
    #[cfg(verus_keep_ghost)] state: &mut Tracked<CacheState>,
) -> Result<&'a [u8], ()> {
    if pending.is_some() {
        return Err(());
    }
    proof_decl! { let ghost before = state@@.blocks; }
    match read(
        slots,
        at,
        len,
        load,
        #[cfg(verus_keep_ghost)]
        state,
    ) {
        Ok(part) => {
            proof! {
                let after = state@@.blocks;
                if misses(before,before.len() as int,at,len) {
                    assert(covers(after[before.len() as int],at,len));
                    assert(part@.subrange(0,len as int) =~= part@);
                }
            }
            Ok(part)
        }
        Err(error) => {
            *pending = error;
            Err(())
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() == (at as int + len <= image.len()),
        r matches Ok(part) ==> part.len() == len && located(image@, at as int, part@),
))]
pub(super) fn memory_at(image: &[u8], at: u64, len: u64) -> Result<&[u8], ()> {
    range_end(at, len, image.len() as u64).ok_or(())?;
    if len == 0 {
        let empty: &[u8] = &[];
        proof! { assert(empty@ =~= image@.subrange(at as int,at as int)); }
        return Ok(empty);
    }
    within(image, 0, at, len).ok_or(())
}

/// Check the recorded size before serving memory or reading a retained file block.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        source@.len() == size,
        image is None && len > 0 && at as int+len <= size && (*old(pending)) is None ==>
            owns(slots@,old(state)@@) && snapshot(source@,old(state)@@.blocks),
        image matches Some(bytes) ==> bytes@ == source@,
        image is None && len > 0 && at as int+len <= size && (*old(pending)) is None &&
            needs_load(old(state)@@,slots.len() as nat,at,len) ==> positioned(load,source@,at,len),
    ensures
        r matches Ok(part) ==> part.len() == len && located(source@,at as int,part@),
        if at as int+len <= size && len > 0 && image is None {
            file_reply(source@,at,len,slots.len() as nat,old(state)@@,final(state)@@,
                *old(pending),*final(pending),load,r)
        } else {
            *final(pending) == *old(pending) && final(state)@@ == old(state)@@ &&
                r.is_ok() == (at as int+len <= size)
        },
))]
pub(super) fn bytes_at<'a, C: Slot, E, F: FnOnce(u64, u64) -> Result<Vec<u8>, E>>(
    size: u64,
    image: Option<&'a [u8]>,
    at: u64,
    len: u64,
    slots: &'a [C],
    pending: &mut Option<E>,
    load: F,
    #[cfg(verus_keep_ghost)] source: Ghost<Seq<u8>>,
    #[cfg(verus_keep_ghost)] state: &mut Tracked<CacheState>,
) -> Result<&'a [u8], ()> {
    if let Some(bytes) = image {
        return memory_at(bytes, at, len);
    }
    range_end(at, len, size).ok_or(())?;
    if len == 0 {
        let empty: &[u8] = &[];
        proof! { assert(empty@ =~= source@.subrange(at as int,at as int)); }
        return Ok(empty);
    }
    file_at(
        slots,
        at,
        len,
        pending,
        load,
        #[cfg(verus_keep_ghost)]
        source,
        #[cfg(verus_keep_ghost)]
        state,
    )
}

/// Surface a positioned error even if the object reader recovered from it.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pending is None && parsed is Err ==> format_error.requires(()),
    ensures match pending {
        Some(error) => r == Err(error),
        None => match parsed {
            Ok(value) => r == Ok(value),
            Err(_) => r matches Err(error) && format_error.ensures((),error),
        },
    },
))]
pub(super) fn finish<T, D, E>(
    pending: Option<E>,
    parsed: Result<T, D>,
    format_error: impl FnOnce() -> E,
) -> Result<T, E> {
    if let Some(error) = pending {
        return Err(error);
    }
    match parsed {
        Ok(value) => Ok(value),
        Err(_) => Err(format_error()),
    }
}

// Check the OnceCell adapter, including borrow retention, retry, and exhaustion.
#[test]
fn five_slot_read_prefix() {
    use std::cell::OnceCell;

    let cells: [OnceCell<(u64, Vec<u8>)>; SLOTS] = Default::default();
    let mut observed = Vec::new();
    let mut request = |at, n, reply| {
        let mut pending = None;
        bytes_at(256, None, at, n, &cells, &mut pending, |p, len| {
            observed.push((p, len));
            reply
        })
        .map_err(|()| pending)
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
    let memory = [9, 8, 7, 6];
    let mut pending = Some(37);
    let forbidden = |_, _| -> Result<Vec<u8>, i32> { panic!("unexpected positioned read") };
    assert!(
        bytes_at(4, None, 4, 0, &cells, &mut pending, forbidden)
            .unwrap()
            .is_empty()
    );
    assert!(bytes_at(4, None, 5, 0, &cells, &mut pending, forbidden).is_err());
    assert_eq!(
        bytes_at(4, Some(&memory), 1, 2, &cells, &mut pending, forbidden)
            .unwrap()
            .as_ptr(),
        memory[1..].as_ptr()
    );
    assert!(bytes_at(256, None, 102, 2, &cells, &mut pending, forbidden).is_err());
    assert_eq!(pending, Some(37));
    assert_eq!(
        observed,
        [(100, 4), (102, 4), (102, 4), (104, 4), (106, 4), (108, 4)]
    );
}
