//! Exact byte loans and their erased allocation observations.

#[cfg(verus_keep_ghost)]
use std::alloc::Allocator;
use std::ops::Range;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(not(verus_keep_ghost), repr(transparent))]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[derive(Clone, Copy)]
pub(crate) struct Slice<'a> {
    bytes: &'a [u8],
    #[cfg(verus_keep_ghost)]
    start: Ghost<*const u8>,
}

verus! {
    #[verus::trusted]
    pub(crate) open spec fn displaced(p:*const u8, base:*const u8, offset:int) -> bool {
        p@.provenance == base@.provenance && p@.addr == base@.addr + offset
    }

    #[verus::trusted]
    pub(crate) uninterp spec fn destination(bytes: &mut [u8]) -> *const u8;

    #[verus::trusted]
    pub uninterp spec fn allocation<T, A: Allocator>(bytes: &Vec<T, A>) -> *const T;

    #[verus::trusted]
    #[verifier::when_used_as_spec(allocation)]
    pub assume_specification<T, A: Allocator>[Vec::<T, A>::as_ptr](bytes: &Vec<T, A>) -> (p: *const T)
        ensures p == allocation(bytes),
    ;

    impl View for Slice<'_> {
        type V = Seq<u8>;
        #[verus::trusted]
        closed spec fn view(&self) -> Seq<u8> { self.bytes@ }
    }

    impl Slice<'_> {
        #[verus::trusted]
        pub(crate) closed spec fn pointer(&self) -> *const u8 { self.start@ }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Slice<'a> {
    #[cfg(verus_keep_ghost)]
    #[verus_spec(r => ensures r == self@.len(),)]
    pub(crate) fn len(self) -> usize {
        self.bytes.len()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@.len() == 0,))]
    pub(crate) fn empty() -> Self {
        Self {
            bytes: &[],
            #[cfg(verus_keep_ghost)]
            start: verus_exec_expr!(Ghost(arbitrary())),
        }
    }

    // std indexing reborrows the vector at the selected offset. Verus's
    // slice view omits the address, so carry it with this particular loan.
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus::trusted)]
    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires range.start <= range.end <= bytes.len(),
        ensures r@ == bytes@.subrange(range.start as int,range.end as int),
            displaced(r.pointer(),allocation(bytes),range.start as int),
    ))]
    pub(crate) fn from_vec_range(bytes: &'a Vec<u8>, range: Range<usize>) -> Self {
        Self {
            bytes: &bytes.as_slice()[range],
            #[cfg(verus_keep_ghost)]
            start: verus_exec_expr!(Ghost(arbitrary())),
        }
    }

    #[cfg(verus_keep_ghost)]
    #[verus::trusted]
    #[verifier::external_body]
    #[verus_spec(r => ensures r@ == old(*bytes)@, r.pointer() == destination(old(*bytes)),)]
    pub(crate) fn from_mut(bytes: &'a &mut [u8]) -> Self {
        Self { bytes: &**bytes, start: verus_exec_expr!(Ghost(arbitrary())) }
    }

    #[cfg(verus_keep_ghost)]
    #[verus::trusted]
    #[verifier::external_body]
    #[verus_spec(r =>
        requires range.start <= range.end <= self@.len(),
        ensures r@ == self@.subrange(range.start as int,range.end as int),
            displaced(r.pointer(),self.pointer(),range.start as int),
    )]
    pub(crate) fn subslice(self, range: Range<usize>) -> Self {
        Self { bytes: &self.bytes[range], start: verus_exec_expr!(Ghost(arbitrary())) }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@ == self@, r.len() == self@.len()))]
    pub(crate) fn bytes(self) -> &'a [u8] {
        self.bytes
    }
}
