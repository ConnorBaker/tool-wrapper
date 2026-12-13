//! The pinned OnceCell initialization logic over typed UnsafeCell permissions.
include!("once.rs");

use super::{
    CacheState, CacheView, Placement, SLOTS, Slice, Slot, bound, bytes_at, covers, needs_load, owns,
};
use crate::{
    file_bytes::located,
    slice::{MemoryViews, VecViews, slice_index},
};
use std::{marker::PhantomData, ops::Range};
use vstd::cell::CellId;

verus! {

pub(crate) struct Indexed<C> {
    cell: Once,
    index: Ghost<int>,
    primitive: PhantomData<C>,
}

spec fn reports(old: CacheView, i: int, state: State) -> bool {
    match value(state) {
        Some(block) => 0 <= i < old.blocks.len() && old.blocks[i] == block && located(old.image,block.0 as int,block.1@),
        None => old.blocks.len() <= i,
    }
}

// The input capability names every underlying cell. Updates maintain the
// domain history and retain the permission to borrow every preceding value.
impl CacheState {
#[verifier::type_invariant]
spec fn consistent(self) -> bool {
    &&& self.inner.blocks.len() <= self.inner.owner.len()
    &&& forall|i:int| 0 <= i < self.inner.owner.len() ==> {
        let cap = #[trigger] self.caps[i];
        &&& self.caps.dom().contains(i) && cap is Some
        &&& cap.unwrap().token().id() == self.inner.owner[i]
        &&& value(cap).is_some() == (cap.unwrap() is Full)
        &&& reports(self.inner,i,cap)
    }
}
}

proof fn empty_state(image: Seq<u8>) -> (tracked state: CacheState)
    ensures state@.image == image, state@.blocks.len() == 0, state@.owner.len() == 0, state.consistent(),
{
    CacheState {
        inner: CacheView { owner: Seq::empty(), image, blocks: Seq::empty() },
        caps: Map::tracked_empty(),
    }
}

impl<C:VecViews> Slot for Indexed<C> {
    closed spec fn address(&self) -> (CellId,int) { (self.cell.inner.id(), self.index@) }
    type Placement = C;
    fn empty<'a>() -> Slice<'a> {
        include!(concat!(env!("NATIVE_ELF_EDITOR"),"/cache_empty.rs"))
    }
    fn slice<'a>(block: &'a Block, range: Range<usize>) -> Slice<'a> {
        include!(concat!(env!("NATIVE_ELF_EDITOR"),"/cache_slice.rs"))
    }
    fn block<'a>(&'a self, state: &Tracked<CacheState>) -> (r: Option<&'a Block>) {
        proof { use_type_invariant(state.borrow()); }
        let tracked cap = state.borrow().caps.tracked_borrow(self.index@);
        block(&self.cell.inner,Tracked(cap.tracked_borrow()))
    }
    fn store<'a>(&'a self, b: Block, state: &mut Tracked<CacheState>) -> &'a Block {
        proof { use_type_invariant(state.borrow()); }
        let ghost i = self.index@;
        let tracked mut detached = empty_state(state@@.image);
        proof { vstd::modes::tracked_swap(state.borrow_mut(), &mut detached); }
        let tracked CacheState { inner, mut caps } = detached;
        let mut cap = Tracked(caps.tracked_remove(i));
        let ghost input = b;
        let r = self.cell.get_or_init(|| -> (v:Block) ensures v == input { b }, Ghost(input), &mut cap);
        proof {
            caps.tracked_insert(i,cap.get());
            let blocks = inner.blocks.push(*r);
            let next = CacheView { blocks, ..inner };
            assert forall|j:int| 0 <= j < next.owner.len() implies reports(next,j,#[trigger] caps[j]) by {
                if i != j {
                    assert(reports(inner,j,caps[j]));
                }
            }
            *state.borrow_mut() = CacheState { inner:next, caps };
        }
        r
    }
}

fn fresh_index<C:VecViews>(i: Ghost<int>) -> (r:(Indexed<C>,Tracked<State>))
    ensures r.0.address().1 == i@, r.1@ is Some, r.1@.unwrap().token().id() == r.0.address().0,
        value(r.1@) == None, r.1@.unwrap() is Empty,
{
    let (cell, cap) = Once::empty();
    (Indexed { cell, index:i, primitive:PhantomData },cap)
}


pub(crate) fn empty<C:VecViews>(Ghost(image): Ghost<Seq<u8>>)
    -> (r: ([Indexed<C>; SLOTS],Tracked<CacheState>))
    ensures owns(r.0@,r.1@@), r.1@@.image == image, r.1@@.blocks.len() == 0,
{
    let [(a,Tracked(pa)), (b,Tracked(pb)), (c,Tracked(pc)), (d,Tracked(pd))] =
        include!(concat!(env!("RUST_ONCE_CELL"), "/fresh_array.inc"));
    let slots = [a,b,c,d];
    let ghost owner = Seq::new(SLOTS as nat, |i:int| slots@[i].address().0);
    let tracked mut caps = Map::tracked_empty();
    proof {
        caps.tracked_insert(0,pa);
        caps.tracked_insert(1,pb);
        caps.tracked_insert(2,pc);
        caps.tracked_insert(3,pd);
        assert forall|i:int| 0 <= i < SLOTS implies (#[trigger] slots@[i]).address() == (owner[i],i) by {};
    }
    let tracked cache = CacheState {
        inner: CacheView { owner, image, blocks: Seq::empty() },
        caps,
    };
    (slots,Tracked(cache))
}

fn from_fresh<C:VecViews>(image:&[u8], at:u64, input:Vec<u8>, next:u64, later:Vec<u8>, relative:u64, n:u64)
    requires input.len() > 0, later.len() > 0, n > 0,
        located(image@,at as int,input@), relative + n <= input.len(),
        at + input.len() <= next, located(image@,next as int,later@),
{
    let (slots,mut state) = empty::<C>(Ghost(image@));
    let ghost original = input;
    let ghost expected_base = C::allocation(&input);
    let len = input.len() as u64;
    let mut pending = None;
    let mut io = ();

    let load = |_:&mut (),p:u64,count:u64| -> (r:Result<Vec<u8>,()>)
        requires p == at, count == len,
        ensures r == Ok(original),
    { Ok(input) };
    let first = bytes_at(image.len() as u64,at,len,&slots,&mut pending,&mut io,load,&mut state).unwrap();
    assert(state@@.blocks =~= seq![(at,original)]);
    assert(crate::metadata_cache::displaced(first.pointer(),expected_base,0));

    let ghost second_input = later;
    let next_len = later.len() as u64;
    let load_next = |_:&mut (),p:u64,count:u64| -> (r:Result<Vec<u8>,()>)
        requires p == next, count == next_len,
        ensures r == Ok(second_input),
    { Ok(later) };
    let second = bytes_at(image.len() as u64,next,next_len,&slots,&mut pending,&mut io,load_next,&mut state).unwrap();
    assert(crate::metadata_cache::displaced(second.pointer(),C::allocation(&second_input),0));
    assert(state@@.blocks =~= seq![(at,original),(next,second_input)]);
    assert(state@@.keys() =~= seq![(at,len),(next,next_len)]);
    assert(covers(state@@.keys()[0],(at+relative) as u64,n));
    assert(!needs_load(state@@,SLOTS as nat,(at+relative) as u64,n));
    let forbidden = |_:&mut (),_:u64,_:u64| -> (r:Result<Vec<u8>,()>)
        requires false, ensures false,
    { unreachable!() };
    let hit = bytes_at(image.len() as u64,at+relative,n,&slots,&mut pending,&mut io,forbidden,&mut state).unwrap();
    assert(state@@.blocks =~= seq![(at,original),(next,second_input)]);
    assert(crate::metadata_cache::displaced(hit.pointer(),expected_base,relative as int));
    assert(crate::metadata_cache::displaced(first.pointer(),expected_base,0));
}

proof fn foreign_cell(tracked fresh:&mut CacheState, tracked live:&CacheState, i:int,j:int)
    requires old(fresh)@.blocks.len() == 0, 0 <= i < old(fresh)@.owner.len(), 0 <= j < live@.owner.len(),
    ensures *final(fresh) == *old(fresh), final(fresh)@.owner[i] != live@.owner[j],
{
    use_type_invariant(&*fresh);
    use_type_invariant(live);
    assert(live.caps[j] is Some && live.caps.dom().contains(j));
    assert(fresh.caps[i] is Some && fresh.caps.dom().contains(i));
    let ghost original = fresh.caps;
    let tracked mut detached = empty_state(fresh@.image);
    vstd::modes::tracked_swap(fresh,&mut detached);
    let tracked CacheState { inner, mut caps } = detached;
    let tracked cap = caps.tracked_remove(i).tracked_unwrap();
    let tracked mut perm = match cap { Cap::Empty(p) => p, Cap::Full(_) => proof_from_false() };
    perm.is_exclusive(live.caps.tracked_borrow(j).tracked_borrow().permission());
    caps.tracked_insert(i,Some(Cap::Empty(perm)));
    assert(caps =~= original);
    *fresh = CacheState { inner, caps };
}

}
