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

    // The shared slice-to-pointer cast loses length but retains the live data pointer.
    fn thin(bytes: Slice<'a>) -> (p: *const u8)
        ensures p == bytes.pointer(), p@.addr != 0,
            bytes@.len() <= isize::MAX, p@.addr + bytes@.len() <= usize::MAX;

    // Rust's offset intrinsic for u8, with an in-allocation displacement
    // that may point one past the last byte.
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

fn offset_len<'a,V:MemoryViews<'a>>(slice: Slice<'a>, offset: usize, len: usize)
    -> (r: (*const u8, usize))
    requires offset + len <= slice@.len(),
    ensures r.0@.addr == slice.pointer()@.addr + offset,
        r.0@.provenance == slice.pointer()@.provenance, r.1 == len,
        slice.pointer()@.addr > 0, slice@.len() <= isize::MAX,
        slice.pointer()@.addr + slice@.len() <= usize::MAX,
{ include!(concat!(env!("NATIVE_ELF_EDITOR"),"/rust_offset_len.rs")) }

fn slice_index_fail<'a>(_start: usize, _end: usize, _len: usize) -> Option<Slice<'a>>
    requires false,
{ None }

pub(super) fn slice_index<'a,V:MemoryViews<'a>>(slice: Slice<'a>, range: Range<usize>)
    -> (r: Option<Slice<'a>>)
    requires range.start <= range.end <= slice@.len(),
    ensures r matches Some(bytes) ==> bytes@ == slice@.subrange(range.start as int,range.end as int)
            && displaced(bytes.pointer(),slice.pointer(),range.start as int),
        r is Some,
{ include!(concat!(env!("NATIVE_ELF_EDITOR"),"/rust_slice_index.rs")) }

}
