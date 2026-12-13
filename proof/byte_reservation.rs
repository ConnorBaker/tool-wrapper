//! Pinned Vec<u8> reservation for the fresh backing used by positioned reads.

use super::{Allocator, Placement, Reservation};
use vstd::prelude::*;

verus! {

pub(crate) struct Layout { pub(crate) size: usize, pub(crate) align: usize }
pub(crate) enum Error { LayoutError, Allocator }
use Error::LayoutError;

fn max_size(alignment: usize) -> (n: usize)
    requires alignment == 1, ensures n == isize::MAX,
{ include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/layout_max.rs")) }

fn sized_layout(size: usize, alignment: usize) -> (r: Result<Layout, Error>)
    requires alignment == 1,
    ensures r == if size <= isize::MAX { Ok(Layout { size, align: alignment }) } else { Err(LayoutError) },
{ include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/layout_validate.rs")) }

fn byte_layout(n: usize) -> (r: Result<Layout, Error>)
    ensures r == if n <= isize::MAX { Ok(Layout { size: n, align: 1 }) } else { Err(LayoutError) },
{ include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/layout_repeat.rs")) }

pub(crate) trait Memory: Placement {
    type Block;
    spec fn block_address(block: &Self::Block) -> *const u8;
    spec fn block_size(block: &Self::Block) -> usize;
    spec fn capacity_view(bytes: &Vec<u8>) -> usize;
    spec fn spare(bytes: &Vec<u8>) -> Map<usize,u8>;
    spec fn requests(&self) -> Seq<Reservation>;

    proof fn bounded(bytes: &Vec<u8>) ensures Self::capacity_view(bytes) <= isize::MAX;
    fn empty() -> (bytes: Vec<u8>)
        ensures bytes.len() == 0, Self::capacity_view(&bytes) == 0;
    fn capacity(bytes: &Vec<u8>) -> (n: usize)
        ensures n == Self::capacity_view(bytes);
    fn allocate(&mut self, layout: Layout) -> (r: Result<Self::Block, ()>)
        requires 0 < layout.size <= isize::MAX, layout.align == 1,
        ensures final(self).requests() == old(self).requests().push((layout.size,
            match r { Ok(block) => Some(Self::block_address(&block)), Err(_) => None })),
            r matches Ok(block) ==> Self::block_size(&block) == layout.size &&
                0 < Self::block_address(&block)@.addr <= usize::MAX - layout.size;
    fn attach(bytes: &mut Vec<u8>, block: Self::Block, capacity: usize)
        requires old(bytes).len() == 0, Self::capacity_view(old(bytes)) == 0, 0 < capacity <= isize::MAX,
            Self::block_size(&block) == capacity,
        ensures final(bytes)@ == old(bytes)@, Self::capacity_view(final(bytes)) == capacity,
            Self::allocation(final(bytes)) == Self::block_address(&block);
    fn write_spare(bytes: &mut Vec<u8>, at: usize, value: u8)
        requires old(bytes).len() == 0, at < Self::capacity_view(old(bytes)) <= isize::MAX,
        ensures final(bytes)@ == old(bytes)@,
            Self::spare(final(bytes)) == Self::spare(old(bytes)).insert(at,value),
            Self::capacity_view(final(bytes)) == Self::capacity_view(old(bytes)),
            Self::allocation(final(bytes)) == Self::allocation(old(bytes));
    fn publish_length(bytes: &mut Vec<u8>, size: usize)
        requires old(bytes).len() == 0, size <= Self::capacity_view(old(bytes)),
            forall|i:usize| i < size ==> #[trigger] Self::spare(old(bytes)).dom().contains(i),
        ensures final(bytes).len() == size,
            forall|i:usize| i < size ==> #[trigger] final(bytes)@[i as int] == Self::spare(old(bytes))[i],
            Self::allocation(final(bytes)) == Self::allocation(old(bytes));
    fn destination(bytes: &mut Vec<u8>) -> (r: &mut [u8])
        ensures r@ == old(bytes)@, final(r)@ == final(bytes)@,
            Self::allocation(final(bytes)) == Self::allocation(old(bytes));
}

fn allocator_error(_: ()) -> (r: Error) ensures r == Error::Allocator { Error::Allocator }

fn checked_count(len: usize, additional: usize) -> (r: Result<usize, Error>)
    requires len == 0, ensures r == Ok(additional),
{ len.checked_add(additional).ok_or(LayoutError) }

fn needs_to_grow(capacity: usize, len: usize, additional: usize) -> (yes: bool)
    requires len == 0, ensures yes == (additional > capacity),
{ include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/capacity_test.rs")) }

spec fn requests(before: Seq<Reservation>, after: Seq<Reservation>, size: usize, address: Option<*const u8>) -> bool {
    after == if 0 < size <= isize::MAX { before.push((size,address)) } else { before }
}

fn finish_fresh<M:Memory>(memory: &mut M, cap: usize) -> (r: Result<M::Block, Error>)
    requires cap > 0,
    ensures requests(old(memory).requests(),final(memory).requests(),cap,
        match r { Ok(block) => Some(M::block_address(&block)), Err(_) => None }),
        (r == Err(LayoutError)) == (cap > isize::MAX),
        r matches Ok(block) ==> M::block_size(&block) == cap,
{ include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/finish_fresh.rs")) }

fn grow_fresh<M:Memory>(memory: &mut M, bytes: &mut Vec<u8>, len: usize, additional: usize)
    -> (r: Result<(), Error>)
    requires len == 0, old(bytes).len() == 0, M::capacity_view(old(bytes)) == 0, additional > 0,
    ensures requests(old(memory).requests(),final(memory).requests(),additional,
        if r is Ok { Some(M::allocation(final(bytes))) } else { None }),
        (r == Err(LayoutError)) == (additional > isize::MAX), final(bytes)@ == old(bytes)@,
        if r is Ok { M::capacity_view(final(bytes)) == additional }
        else { M::allocation(final(bytes)) == M::allocation(old(bytes)) },
{ include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/grow_fresh.rs")) }

spec fn reserved<M:Memory>(before: &M, after: &M,
    old_bytes: &Vec<u8>, new_bytes: &Vec<u8>, additional: usize, r: Result<(),Error>) -> bool {
    &&& requests(before.requests(),after.requests(),additional,
        if r is Ok { Some(M::allocation(new_bytes)) } else { None })
    &&& (r == Err(LayoutError)) == (additional > isize::MAX)
    &&& new_bytes@ == old_bytes@
    &&& r is Ok ==> M::capacity_view(new_bytes) == additional
    &&& (r is Err || additional == 0) ==> M::allocation(new_bytes) == M::allocation(old_bytes)
}

fn filled<M:Memory>(bytes: &mut Vec<u8>, n: usize, value: u8)
    requires old(bytes).len() == 0, 0 < n <= M::capacity_view(old(bytes)) <= isize::MAX,
    ensures final(bytes)@ == Seq::new(n as nat, |i:int| value),
        M::allocation(final(bytes)) == M::allocation(old(bytes)),
{
    let available = M::capacity(bytes);
    let grow = needs_to_grow(available,bytes.len(),n);
    assert(!grow);
    let mut ptr = 0usize;
    let mut local_len = 0usize;
    for i in 1..n
        invariant bytes.len() == 0, n > 0, n <= M::capacity_view(bytes) <= isize::MAX,
            M::allocation(bytes) == M::allocation(old(bytes)),
            ptr + 1 == i, ptr == local_len,
            forall|j:usize| j < ptr ==> #[trigger] M::spare(bytes).dom().contains(j),
            forall|j:usize| j < ptr ==> #[trigger] M::spare(bytes)[j] == value,
    {
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/extend_write.rs"));
    }
    include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/extend_last.rs"));
    assert(local_len == n);
    M::publish_length(bytes, local_len);
    assert(final(bytes)@ =~= Seq::new(n as nat, |i:int| value));
}

fn resized<M:Memory>(bytes: &mut Vec<u8>, new_len: usize, value: u8)
    requires old(bytes).len() == 0, new_len <= M::capacity_view(old(bytes)) <= isize::MAX,
    ensures final(bytes)@ == Seq::new(new_len as nat, |i:int| value),
        M::allocation(final(bytes)) == M::allocation(old(bytes)),
{ include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/resize_empty.rs")) }

fn raw_exact<M:Memory>(memory: &mut M, bytes: &mut Vec<u8>, additional: usize) -> (r: Result<(), Error>)
    requires old(bytes).len() == 0, M::capacity_view(old(bytes)) == 0,
    ensures reserved(old(memory),final(memory),old(bytes),final(bytes),additional,r),
{
    let len = bytes.len();
    include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/raw_exact.rs"))
}

fn typed_exact<M:Memory>(memory: &mut M, bytes: &mut Vec<u8>, additional: usize) -> (r: Result<(), Error>)
    requires old(bytes).len() == 0, M::capacity_view(old(bytes)) == 0,
    ensures reserved(old(memory),final(memory),old(bytes),final(bytes),additional,r),
{ include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/typed_vec_exact.rs")) }

fn vec_exact<M:Memory>(memory: &mut M, bytes: &mut Vec<u8>, additional: usize) -> (r: Result<(), Error>)
    requires old(bytes).len() == 0, M::capacity_view(old(bytes)) == 0,
    ensures reserved(old(memory),final(memory),old(bytes),final(bytes),additional,r),
{ include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/vec_exact.rs")) }

pub(crate) struct Native<M> { pub(crate) memory: M, pub(crate) reservations: Ghost<Seq<Reservation>> }

impl<M:Memory> Allocator for Native<M> {
    type Failure = Error;
    type Placement = M;
    closed spec fn capacity(bytes: &Vec<u8>) -> usize { M::capacity_view(bytes) }
    closed spec fn is_fresh(bytes: &Vec<u8>) -> bool { bytes.len() == 0 && M::capacity_view(bytes) == 0 }
    closed spec fn reservations(&self) -> Seq<Reservation> { self.reservations@ }

    fn fresh() -> Vec<u8> { M::empty() }

    fn try_reserve_exact(&mut self, bytes: &mut Vec<u8>, count: usize) -> Result<(),Error> {
        let result = vec_exact(&mut self.memory, bytes, count);
        self.reservations = Ghost(self.reservations@.push((count,
            if result is Ok { Some(M::allocation(bytes)) } else { None })));
        result
    }

    fn resize(bytes: &mut Vec<u8>, count: usize) {
        proof { M::bounded(bytes); }
        resized::<M>(bytes, count, 0)
    }
    fn destination(bytes: &mut Vec<u8>) -> &mut [u8] { M::destination(bytes) }
}

}
