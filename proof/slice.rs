//! Shared slice observations for the archive, ELF and byte-search adapters.
use crate::metadata_cache::{Placement, Slice, displaced};
use std::ops::Range;
use vstd::prelude::*;

verus! {

pub(super) trait VecViews: Placement + for<'a> MemoryViews<'a> {
    fn shared_vec<'a>(v:&'a Vec<u8>) -> (r:Slice<'a>)
        ensures r@ == v@, r.pointer() == Self::allocation(v);
}

pub(super) trait MemoryViews<'a> {
    // Capture the live borrow once. In Verus equality of &[u8] is extensional.
    fn observe(bytes: &'a [u8]) -> (r: Slice<'a>)
        ensures r@ == bytes@;

    // A shared reborrow of a mutable input keeps that particular pointer.
    spec fn destination(loan:&mut [u8]) -> *const u8;
    fn input(bytes:&'a &mut [u8]) -> (r:Slice<'a>)
        ensures r@ == old(*bytes)@, r.pointer() == Self::destination(old(*bytes));

    // A valid shared byte range, including an empty range at the end,
    // is a reborrow with the source lifetime and allocation.
    fn subslice(bytes: Slice<'a>, range: Range<usize>) -> (r: Slice<'a>)
        requires range.start <= range.end <= bytes@.len(),
        ensures r@ == bytes@.subrange(range.start as int,range.end as int),
            displaced(r.pointer(),bytes.pointer(),range.start as int);

    // A shared slice-to-pointer cast retains the data pointer.
    fn thin(bytes: Slice<'a>) -> (p: *const u8)
        ensures p == bytes.pointer(), p@.addr != 0,
            bytes@.len() <= isize::MAX, p@.addr + bytes@.len() <= usize::MAX;

    // Pointer addition within the allocation can reach one past its last byte.
    fn advance(bytes: Slice<'a>, p: *const u8, offset: usize) -> (r: *const u8)
        requires p == bytes.pointer(), offset <= bytes@.len(),
            offset <= isize::MAX, p@.addr + offset <= usize::MAX,
        ensures r@.addr == p@.addr + offset, r@.provenance == p@.provenance;

    // A raw slice pointer pairs its data pointer and size. Reborrowing
    // uses initialized bytes and the lifetime of the original allocation.
    fn shared(bytes: Slice<'a>, p: *const u8, len: usize) -> (r: Slice<'a>)
        requires p@.provenance == bytes.pointer()@.provenance,
            0 < bytes.pointer()@.addr <= p@.addr,
            p@.addr + len <= bytes.pointer()@.addr + bytes@.len(),
            len <= isize::MAX, p@.addr + len <= usize::MAX,
        ensures r@ == bytes@.subrange(
                p@.addr - bytes.pointer()@.addr,
                p@.addr - bytes.pointer()@.addr + len),
            r.pointer() == p;
}

}
