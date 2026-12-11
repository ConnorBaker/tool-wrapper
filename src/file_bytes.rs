//! Translate an absolute read into a slice of a region with a known file offset.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use std::ops::Range;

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
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() == (start <= offset && offset as int + len <= start as int + size),
        r matches Some(range) ==> range.start as int == offset - start
            && range.end as int == offset - start + len && range.end <= size,
))]
pub(crate) fn window(size: usize, start: u64, offset: u64, len: u64) -> Option<Range<usize>> {
    let first = offset.checked_sub(start)?;
    let end = range_end(first, len, size as u64)?;
    Some(first as usize..end as usize)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() == (start <= offset && offset as int + len <= start as int + region.len()),
        r matches Some(bytes) ==> bytes@ == region@.subrange(offset - start, offset - start + len)
        && forall|image:Seq<u8>| #[trigger] located(image,start as int,region@) ==> located(image,offset as int,bytes@),
))]
pub(crate) fn within(region: &[u8], start: u64, offset: u64, len: u64) -> Option<&[u8]> {
    let range = window(region.len(), start, offset, len)?;
    proof_decl! { let ghost first = range.start; }
    let bytes = &region[range];
    proof! {
        assert forall|image:Seq<u8>| #[trigger] located(image,start as int,region@) implies located(image,offset as int,bytes@)
            by { subregion(image,start as int,region@,first as int,bytes@); }
    }
    Some(bytes)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() == (start <= end <= bytes.len() &&
            bytes@.subrange(start as int, end as int).contains(delimiter)),
        r matches Some(prefix) ==> located(bytes@, start as int, prefix@) &&
            start + prefix.len() < end && bytes@[start + prefix.len()] == delimiter &&
            !prefix@.contains(delimiter),
))]
pub(crate) fn read_until(bytes: &[u8], start: u64, end: u64, delimiter: u8) -> Option<&[u8]> {
    let region = within(bytes, 0, start, end.checked_sub(start)?)?;
    let n = crate::bytes::first(region, delimiter);
    if n == region.len() {
        return None;
    }
    let prefix = &region[..n];
    proof! {
        assert(region@.subrange(0, n as int) =~= prefix@);
        subregion(bytes@, start as int, region@, 0, prefix@);
    }
    Some(prefix)
}

verus! {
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

/// Replace the requested range only when the complete replacement fits.
#[cfg_attr(verus_keep_ghost, verus_spec(applied =>
    ensures applied == (offset as int + bytes.len() <= old(output).len()),
        final(output)@ == if applied {
            overwrite(old(output)@, offset as int, bytes@)
        } else { old(output)@ },
))]
pub(crate) fn write_at(output: &mut [u8], offset: u64, bytes: &[u8]) -> bool {
    let Some(end) = range_end(offset, bytes.len() as u64, output.len() as u64) else {
        return false;
    };
    output[offset as usize..end as usize].copy_from_slice(bytes);
    proof! {
        assert(output@ =~= old(output)@.take(offset as int) + bytes@ + old(output)@.skip(end as int));
    }
    true
}
