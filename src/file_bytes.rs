//! Bounds and byte effects in file coordinates.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures match result {
        Some(end) => end as int == offset as int + count as int && end <= size,
        None => offset as int + count as int > size as int,
    },
))]
pub(crate) fn range_end(offset: u64, count: u64, size: u64) -> Option<u64> {
    let end = offset.checked_add(count)?;
    if end <= size { Some(end) } else { None }
}

verus! {
    pub(crate) open spec fn located(image: Seq<u8>, start: int, bytes: Seq<u8>) -> bool {
        0 <= start && start + bytes.len() <= image.len() &&
            image.subrange(start, start + bytes.len()) == bytes
    }

    pub(crate) proof fn subregion(image: Seq<u8>, base: int, region: Seq<u8>, at: int, bytes: Seq<u8>)
        requires located(image, base, region), located(region, at, bytes),
        ensures located(image, base + at, bytes),
    {
        broadcast use vstd::seq::lemma_seq_subrange_composition;
    }

    pub(crate) open spec fn overwrite(before: Seq<u8>, at: int, bytes: Seq<u8>) -> Seq<u8> {
        before.take(at) + bytes + before.skip(at + bytes.len())
    }

    /// A failed buffered write can commit a prefix. A failed direct write can
    /// change bytes anywhere within its attempted interval.
    pub(crate) open spec fn positioned_write<E>(before: Seq<u8>, at: u64, bytes: Seq<u8>,
        after: Seq<u8>, buffered: bool, result: Result<(), E>) -> bool {
        &&& at as int + bytes.len() <= before.len()
        &&& before.len() == after.len()
        &&& forall|i:int| 0 <= i < before.len() && (i < at || at + bytes.len() <= i)
                ==> #[trigger] after[i] == before[i]
        &&& if result is Ok { after == overwrite(before, at as int, bytes) }
            else if buffered {
                exists|n:int| 0 <= n <= bytes.len() &&
                    after == #[trigger] overwrite(before, at as int, bytes.take(n))
            } else { true }
    }
}
