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
    pub(crate) trait Slot {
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
    pub(crate) open spec fn loaded<S,E,F:FnOnce(&mut S,u64,u64)->Result<Vec<u8>,E>>(
        load:F, before:S, after:S, at:u64, n:u64, reply:Result<Vec<u8>,E>,
    ) -> bool {
        exists|used:&mut S| *used == before && *final(used) == after &&
            #[trigger] load.ensures((used,at,n),reply)
    }

    #[verifier::prophetic]
    pub(crate) open spec fn positioned<S,E,F:FnOnce(&mut S,u64,u64)->Result<Vec<u8>,E>>(
        load:F,before:S,image:Seq<u8>,at:u64,n:u64,
    ) -> bool {
        &&& forall|used:&mut S| *used == before ==> #[trigger] load.requires((used,at,n))
        &&& forall|after:S,bytes:Vec<u8>| #[trigger] loaded(load,before,after,at,n,Ok(bytes)) ==>
            at as int + n <= image.len() && bytes@ == image.subrange(at as int,at as int+n)
    }

    #[verifier::prophetic]
    pub(crate) open spec fn file_reply<S,E,F:FnOnce(&mut S,u64,u64)->Result<Vec<u8>,E>>(image:Seq<u8>,at:u64,len:u64,
        initial:S, final_io:S,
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
                    exists|bytes:Vec<u8>| #[trigger] loaded(load,initial,final_io,at,len,Ok(bytes)) && bytes@ == part@,
                Err(()) => after.blocks == before.blocks && (error matches Some(e) && loaded(load,initial,final_io,at,len,Err(e))),
            }
        } else {
            &&& final_io == initial && after.blocks == before.blocks && error == prior
            &&& r.is_ok() == (prior is None && !misses(before.blocks,before.blocks.len() as int,at,len))
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires (*old(pending)) is None ==> owns(slots@,old(state)@@) && snapshot(source@,old(state)@@.blocks),
        (*old(pending)) is None && needs_load(old(state)@@,slots.len() as nat,at,len) ==>
            positioned(load,*old(io),source@,at,len),
    ensures file_reply(source@,at,len,*old(io),*final(io),slots.len() as nat,old(state)@@,final(state)@@,
        *old(pending),*final(pending),load,r),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
pub(super) fn file_at<'a, C: Slot, S, E, F: FnOnce(&mut S, u64, u64) -> Result<Vec<u8>, E>>(
    slots: &'a [C],
    at: u64,
    len: u64,
    pending: &mut Option<E>,
    io: &mut S,
    load: F,
    #[cfg(verus_keep_ghost)] source: Ghost<Seq<u8>>,
    #[cfg(verus_keep_ghost)] state: &mut Tracked<CacheState>,
) -> Result<&'a [u8], ()> {
    if pending.is_some() {
        return Err(());
    }
    proof_decl! { let ghost before = state@@.blocks; }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant state@ == old(state)@, iter.index() <= state@@.blocks.len(),
            misses(before,iter.index(),at,len), *io == *old(io), *pending == *old(pending),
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
            let reply = load(io, at, len);
            proof! {
                assert(loaded(load,*old(io),*io,at,len,reply));
            }
            return match reply {
                Ok(bytes) => {
                    let block = cell.store(
                        (at, bytes),
                        #[cfg(verus_keep_ghost)]
                        state,
                    );
                    proof! {
                        let after = state@@.blocks;
                        assert(covers(after[before.len() as int],at,len));
                        assert(block.1@.subrange(0,len as int) =~= block.1@);
                    }
                    Ok(&block.1)
                }
                Err(error) => {
                    *pending = Some(error);
                    Err(())
                }
            };
        }
    }
    Err(())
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

/// Check the recorded size before returning or loading file bytes.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        source@.len() == size,
        len > 0 && at as int+len <= size && (*old(pending)) is None ==>
            owns(slots@,old(state)@@) && snapshot(source@,old(state)@@.blocks),
        len > 0 && at as int+len <= size && (*old(pending)) is None &&
            needs_load(old(state)@@,slots.len() as nat,at,len) ==> positioned(load,*old(io),source@,at,len),
    ensures
        r matches Ok(part) ==> part.len() == len && located(source@,at as int,part@),
        if at as int+len <= size && len > 0 {
            file_reply(source@,at,len,*old(io),*final(io),slots.len() as nat,old(state)@@,final(state)@@,
                *old(pending),*final(pending),load,r)
        } else {
            *final(io) == *old(io) && *final(pending) == *old(pending) && final(state)@@ == old(state)@@ &&
                r.is_ok() == (at as int+len <= size)
        },
))]
pub(super) fn bytes_at<'a, C: Slot, S, E, F: FnOnce(&mut S, u64, u64) -> Result<Vec<u8>, E>>(
    size: u64,
    at: u64,
    len: u64,
    slots: &'a [C],
    pending: &mut Option<E>,
    io: &mut S,
    load: F,
    #[cfg(verus_keep_ghost)] source: Ghost<Seq<u8>>,
    #[cfg(verus_keep_ghost)] state: &mut Tracked<CacheState>,
) -> Result<&'a [u8], ()> {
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
        io,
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
        bytes_at(256, at, n, &cells, &mut pending, &mut (), |_, p, len| {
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
    let forbidden =
        |_: &mut (), _, _| -> Result<Vec<u8>, i32> { panic!("unexpected positioned read") };
    assert!(
        bytes_at(4, 4, 0, &cells, &mut pending, &mut (), forbidden)
            .unwrap()
            .is_empty()
    );
    assert!(bytes_at(4, 5, 0, &cells, &mut pending, &mut (), forbidden).is_err());
    assert_eq!(
        memory_at(&memory, 1, 2).unwrap().as_ptr(),
        memory[1..].as_ptr()
    );
    assert!(bytes_at(256, 102, 2, &cells, &mut pending, &mut (), forbidden).is_err());
    assert_eq!(pending, Some(37));
    assert_eq!(
        observed,
        [(100, 4), (102, 4), (102, 4), (104, 4), (106, 4), (108, 4)]
    );
}
