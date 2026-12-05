//! Select the first containing block or load the first vacant cell.

#[cfg(verus_keep_ghost)]
use crate::file_bytes::located;
use crate::file_bytes::{range_end, within};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "../../proof/elf_metadata_cache.rs"]
mod checks;

// The positioned reader leaves the chosen empty cell alone until store returns.
// OnceCell owns the buffer for the lifetime of slices borrowed by object.
proof_trait! {
    trait Slot {
        spec { spec fn contents(&self) -> Option<(u64,Vec<u8>)>; }
        fn block(&self) -> (r: Option<&(u64,Vec<u8>)>) {
            ensures match (self.contents(), r) {
                (Some(expected),Some(block)) => expected == *block,
                (None,None) => true, _ => false,
            },
        }
        fn store(&self, block:(u64,Vec<u8>)) -> (retained: &(u64,Vec<u8>)) {
            requires self.contents() is None,
            ensures *retained == block,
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
    pub(super) open spec fn skips<C: Slot>(cell: C, at:u64, len:u64) -> bool {
        cell.contents() matches Some((base,bytes)) && !(base <= at && at as int + len <= base as int + bytes.len())
    }

    pub(super) open spec fn skipped<C: Slot>(slots: Seq<C>, end:int, at:u64, len:u64) -> bool {
        forall|j:int| 0 <= j < end ==> skips(#[trigger] slots[j], at, len)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        forall|i:usize| i < slots.len() && skipped(slots@,i as int,at,len) &&
            (#[trigger] slots@[i as int]).contents() is None ==> load.requires((at,len)),
    ensures
        skipped(slots@,slots.len() as int,at,len) ==> result == Err(None),
        forall|i:usize| i < slots.len() && skipped(slots@,i as int,at,len) ==>
            match (#[trigger] slots@[i as int]).contents() {
                Some((base,bytes)) => base <= at && at as int + len <= base as int + bytes.len() ==>
                    (result matches Ok(part) && part@ == bytes@.subrange(at-base,at-base+len) &&
                     forall|image: Seq<u8>| #[trigger] located(image,base as int,bytes@) ==> located(image,at as int,part@)),
                None => match result {
                    Ok(part) => exists|bytes:Vec<u8>| #[trigger] load.ensures((at,len),Ok(bytes)) &&
                        part@ == bytes@,
                    Err(Some(e)) => load.ensures((at,len), Err(e)),
                    Err(None) => false,
                },
            },
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
pub(super) fn read<C: Slot, E, L: FnOnce(u64, u64) -> Result<Vec<u8>, E>>(
    slots: &[C],
    at: u64,
    len: u64,
    load: L,
) -> Result<&[u8], Option<E>> {
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant skipped(slots@,iter.index(),at,len),
    ))]
    for cell in slots {
        if let Some((base, block)) = cell.block() {
            if let Some(part) = within(block, *base, at, len) {
                return Ok(part);
            }
        } else {
            return match load(at, len) {
                Ok(bytes) => {
                    let retained = cell.store((at, bytes));
                    proof! { assert(retained.0 == at); }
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

    let cells: [OnceCell<(u64, Vec<u8>)>; 5] = Default::default();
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
