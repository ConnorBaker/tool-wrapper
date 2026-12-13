//! Select the first containing block or load the first vacant cell.

#[cfg(verus_keep_ghost)]
use crate::file_bytes::located;
use crate::file_bytes::{range_end, window};
use std::ops::Range;
#[cfg(verus_keep_ghost)]
use vstd::{cell::CellId, prelude::*};

#[cfg(verus_keep_ghost)]
#[path = "../../proof/elf_metadata_cache.rs"]
pub(crate) mod history;

#[cfg(verus_keep_ghost)]
#[path = "../../proof/once/index.rs"]
pub(crate) mod once;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const SLOTS: usize = 4;

// Two equal shared slices need not share an allocation. Keep the pointer
// of this borrow, including provenance, until the native API needs the bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
mod borrowed {
    #[cfg(verus_keep_ghost)]
    use vstd::prelude::*;

    #[cfg_attr(not(verus_keep_ghost), repr(transparent))]
    #[derive(Clone, Copy)]
    pub(crate) struct Slice<'a> {
        bytes: &'a [u8],
        #[cfg(verus_keep_ghost)]
        start: Ghost<*const u8>,
    }

    verus! {
        impl View for Slice<'_> {
            type V = Seq<u8>;
            closed spec fn view(&self) -> Seq<u8> { self.bytes@ }
        }

        impl Slice<'_> {
            pub(crate) closed spec fn pointer(&self) -> *const u8 { self.start@ }
        }
    }

    impl<'a> Slice<'a> {
        #[cfg(verus_keep_ghost)]
        #[verus_spec(r => ensures r == self@.len(),)]
        pub(crate) fn len(self) -> usize {
            self.bytes.len()
        }

        #[cfg(not(verus_keep_ghost))]
        pub(super) fn native(bytes: &'a [u8]) -> Self {
            Self { bytes }
        }

        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@ == self@, r.len() == self@.len()))]
        pub(crate) fn bytes(self) -> &'a [u8] {
            self.bytes
        }
    }
}

pub(crate) use borrowed::Slice;

verus! {
    pub(crate) type Interval = (u64, u64);

    pub(crate) type Retained = (u64, Vec<u8>);

    pub(crate) trait Placement {
        // Vec::as_ptr() on this owner, including a reserved empty Vec.
        spec fn allocation(bytes: &Vec<u8>) -> *const u8;
    }

    pub(crate) open spec fn displaced(p:*const u8, base:*const u8, offset:int) -> bool {
        p@.provenance == base@.provenance && p@.addr == base@.addr + offset
    }

    pub(crate) open spec fn interval(block: Retained) -> Interval {
        (block.0,block.1.len() as u64)
    }

    pub(crate) struct CacheView {
        pub(crate) owner: Seq<CellId>,
        pub(crate) image: Seq<u8>,
        pub(crate) blocks: Seq<Retained>,
    }

    impl CacheView {
        pub(crate) open spec fn keys(self) -> Seq<Interval> { self.blocks.map_values(|block:Retained| interval(block)) }
    }

    /// Authority for one native cache, issued at the fresh-array boundary.
    pub(crate) tracked struct CacheState {
        ghost inner: CacheView,
        tracked caps: Map<int, once::State>,
    }

    impl View for CacheState {
        type V = CacheView;
        closed spec fn view(&self) -> CacheView { self.inner }
    }

    pub(crate) open spec fn covers(key:Interval, at:u64, len:u64) -> bool {
        key.0 <= at && at as int + len <= key.0 as int + key.1
    }

    pub(crate) open spec fn misses(keys:Seq<Interval>, n:int, at:u64,len:u64) -> bool {
        forall|i:int| 0 <= i < n ==> !covers(#[trigger] keys[i],at,len)
    }
}

// Each get reads the cell identified by (array, index). A successful
// get_or_init appends exactly its input; the positioned reader cannot reenter
// this private cache. Both operations borrow from the actual OnceCell.
// Indexing a retained Vec borrows its storage at the requested byte address.
proof_trait! {
    pub(crate) trait Slot {
        spec {
            spec fn address(&self) -> (CellId,int);
            type Placement: Placement;
        }
        fn empty<'a>() -> (r: Slice<'a>) {
            ensures r@.len() == 0,
        }
        fn slice<'a>(block:&'a (u64,Vec<u8>), range:Range<usize>) -> (r: Slice<'a>) {
            requires range.start <= range.end <= block.1.len(),
            ensures r@ == block.1@.subrange(range.start as int, range.end as int),
                r@.len() > 0 ==> displaced(r.pointer(),Self::Placement::allocation(&block.1),range.start as int),
        }
        fn block<'a>(&'a self, #[cfg(verus_keep_ghost)] state:&Tracked<CacheState>)
            -> (r: Option<&'a (u64,Vec<u8>)>) {
            requires bound(self.address(),state@@.owner),
            ensures match r {
                Some(block) => self.address().1 < state@@.blocks.len()
                    && *block == state@@.blocks[self.address().1]
                    && located(state@@.image,block.0 as int,block.1@),
                None => self.address().1 >= state@@.blocks.len(),
            },
        }
        fn store<'a>(&'a self, block:(u64,Vec<u8>), #[cfg(verus_keep_ghost)] state:&mut Tracked<CacheState>)
            -> (retained: &'a (u64,Vec<u8>)) {
            requires bound(self.address(),old(state)@@.owner), self.address().1 == old(state)@@.blocks.len(),
                located(old(state)@@.image,block.0 as int,block.1@),
            ensures *retained == block,
                final(state)@@ == (CacheView {
                    owner:old(state)@@.owner, image:old(state)@@.image,
                    blocks:old(state)@@.blocks.push(block),
                }),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Slot for std::cell::OnceCell<(u64, Vec<u8>)> {
    fn empty<'a>() -> Slice<'a> {
        Slice::native(&[])
    }
    fn slice(block: &(u64, Vec<u8>), range: Range<usize>) -> Slice<'_> {
        Slice::native(&block.1[range])
    }
    fn block(&self) -> Option<&(u64, Vec<u8>)> {
        self.get()
    }
    fn store(&self, block: (u64, Vec<u8>)) -> &(u64, Vec<u8>) {
        self.get_or_init(|| block)
    }
}

verus! {
    pub(crate) open spec fn retained<C:Slot>(cache:CacheView, at:u64, n:u64, ptr:*const u8) -> bool {
        exists|i:int| 0 <= i < cache.blocks.len() && misses(cache.keys(),i,at,n) &&
            covers(interval(#[trigger] cache.blocks[i]),at,n) &&
            (n > 0 ==> displaced(ptr,C::Placement::allocation(&cache.blocks[i].1),at - cache.blocks[i].0))
    }

    pub(crate) open spec fn bound(address:(CellId,int), owner:Seq<CellId>) -> bool {
        0 <= address.1 < owner.len() && address.0 == owner[address.1]
    }

    pub(crate) open spec fn owns<C:Slot>(slots:Seq<C>, cache:CacheView) -> bool {
        &&& cache.blocks.len() <= slots.len()
        &&& cache.owner.len() == slots.len()
        &&& forall|i:int| 0 <= i < slots.len() ==> (#[trigger] slots[i]).address() == (cache.owner[i],i)
    }
}

verus! {
    pub(crate) open spec fn needs_load(before:CacheView, capacity:nat, at:u64,len:u64) -> bool {
        before.blocks.len() < capacity && misses(before.keys(),before.blocks.len() as int,at,len)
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
    pub(crate) open spec fn file_reply<C:Slot,S,E,F:FnOnce(&mut S,u64,u64)->Result<Vec<u8>,E>>(at:u64,len:u64,
        initial:S, final_io:S,
        capacity:nat, before:CacheView, after:CacheView, prior:Option<E>, error:Option<E>, load:F, r:Result<Slice<'_>,()>) -> bool {
        let fetch = prior is None && needs_load(before,capacity,at,len);
        &&& after.owner == before.owner
        &&& after.image == before.image
        &&& (r matches Ok(part) ==> part@.len() == len && located(before.image,at as int,part@)
                && retained::<C>(after,at,len,part.pointer()))
        &&& if fetch {
            match r {
                Ok(part) => {
                    let block = after.blocks.last();
                    error is None && block.0 == at && block.1@ == part@ &&
                        after.blocks == before.blocks.push(block) &&
                        loaded(load,initial,final_io,at,len,Ok(block.1))
                },
                Err(()) => after.blocks == before.blocks && (error matches Some(e) && loaded(load,initial,final_io,at,len,Err(e))),
            }
        } else {
            &&& final_io == initial && after.blocks == before.blocks && error == prior
            &&& r.is_ok() == (prior is None && !misses(before.keys(),before.blocks.len() as int,at,len))
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires (*old(pending)) is None ==> owns(slots@,old(state)@@),
        (*old(pending)) is None && needs_load(old(state)@@,slots.len() as nat,at,len) ==>
            positioned(load,*old(io),old(state)@@.image,at,len),
    ensures file_reply::<C,S,E,F>(at,len,*old(io),*final(io),slots.len() as nat,old(state)@@,final(state)@@,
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
    #[cfg(verus_keep_ghost)] state: &mut Tracked<CacheState>,
) -> Result<Slice<'a>, ()> {
    if pending.is_some() {
        return Err(());
    }
    proof_decl! { let ghost before = state@@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant state@ == old(state)@, iter.index() <= state@@.blocks.len(),
            misses(before.keys(),iter.index(),at,len), *io == *old(io), *pending == *old(pending),
    ))]
    for cell in slots {
        if let Some(block) = cell.block(
            #[cfg(verus_keep_ghost)]
            state,
        ) {
            if let Some(range) = window(block.1.len(), block.0, at, len) {
                let part = C::slice(block, range);
                proof! {
                    crate::file_bytes::subregion(before.image,block.0 as int,block.1@,at - block.0,part@);
                    let i = iter.index();
                    assert(covers(state@@.keys()[i],at,len));
                    assert(!misses(before.keys(),before.blocks.len() as int,at,len));
                    assert(retained::<C>(state@@,at,len,part.pointer()));
                }
                return Ok(part);
            }
        } else {
            let reply = load(io, at, len);
            proof! {
                assert(loaded(load,*old(io),*io,at,len,reply));
                assert(needs_load(before,slots.len() as nat,at,len));
            }
            return match reply {
                Ok(bytes) => {
                    proof_decl! { let ghost input = bytes; }
                    let block = cell.store(
                        (at, bytes),
                        #[cfg(verus_keep_ghost)]
                        state,
                    );
                    let part = C::slice(block, 0..block.1.len());
                    proof! {
                        let i = before.blocks.len() as int;
                        let after = state@@;
                        let keys = after.keys();
                        let previous = before.keys();
                        assert forall|j:int| 0 <= j < i implies !covers(#[trigger] keys[j],at,len) by {
                            assert(keys[j] == previous[j]);
                            assert(!covers(previous[j],at,len));
                        }
                        assert(misses(keys,i,at,len));
                        assert(interval(state@@.blocks[i]) == (at,len));
                        assert(retained::<C>(state@@,at,len,part.pointer()));
                        assert(loaded(load,*old(io),*io,at,len,Ok(input)));
                        assert(part@ == input@);
                        assert(located(before.image,at as int,part@));
                        assert(after.blocks.last() == (at,input));
                    }
                    Ok(part)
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

/// Check the recorded size before returning or loading file bytes.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(state)@@.image.len() == size,
        len > 0 && at as int+len <= size && (*old(pending)) is None ==> owns(slots@,old(state)@@),
        len > 0 && at as int+len <= size && (*old(pending)) is None &&
            needs_load(old(state)@@,slots.len() as nat,at,len) ==> positioned(load,*old(io),old(state)@@.image,at,len),
    ensures
        r matches Ok(part) ==> part@.len() == len && located(old(state)@@.image,at as int,part@),
        if at as int+len <= size && len > 0 {
            file_reply::<C,S,E,F>(at,len,*old(io),*final(io),slots.len() as nat,old(state)@@,final(state)@@,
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
    #[cfg(verus_keep_ghost)] state: &mut Tracked<CacheState>,
) -> Result<Slice<'a>, ()> {
    range_end(at, len, size).ok_or(())?;
    if len == 0 {
        let empty = C::empty();
        proof! { assert(empty@ =~= state@@.image.subrange(at as int,at as int)); }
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
fn retained_read_prefix() {
    use std::cell::OnceCell;

    let cells: [OnceCell<(u64, Vec<u8>)>; SLOTS] = Default::default();
    let mut observed = Vec::new();
    let mut request = |at, n, reply| {
        let mut pending = None;
        bytes_at(256, at, n, &cells, &mut pending, &mut (), |_, p, len| {
            observed.push((p, len));
            reply
        })
        .map(Slice::bytes)
        .map_err(|()| pending)
    };

    let first = request(100, 4, Ok(vec![1, 2, 3, 4])).unwrap();
    assert_eq!(request(102, 4, Err(37)), Err(Some(37)));
    for i in 1..SLOTS as u64 {
        request(100 + 2 * i, 4, Ok(vec![i as u8; 4])).unwrap();
    }
    assert_eq!(
        request(102, 2, Err(1)).unwrap().as_ptr(),
        first[2..].as_ptr()
    );
    assert_eq!(request(120, 1, Err(2)), Err(None));
    let mut pending = Some(37);
    let forbidden =
        |_: &mut (), _, _| -> Result<Vec<u8>, i32> { panic!("unexpected positioned read") };
    assert!(
        bytes_at(4, 4, 0, &cells, &mut pending, &mut (), forbidden)
            .unwrap()
            .bytes()
            .is_empty()
    );
    assert!(bytes_at(4, 5, 0, &cells, &mut pending, &mut (), forbidden).is_err());
    assert!(bytes_at(256, 102, 2, &cells, &mut pending, &mut (), forbidden).is_err());
    assert_eq!(pending, Some(37));
    assert!(
        observed.into_iter().eq([(100, 4), (102, 4)]
            .into_iter()
            .chain((1..SLOTS as u64).map(|i| (100 + 2 * i, 4))))
    );
}
