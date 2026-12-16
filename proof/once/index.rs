//! A permission witness for the cache slot contract.
//!
//! A native OnceCell starts vacant, borrows its retained block, and installs
//! into a vacant slot exactly once. The cache depends only on that interface.

use super::{
    CacheState, CacheView, Placement, SLOTS, Slice, Slot, bound, bytes_at, covers, needs_load, owns,
};
use crate::{
    file_bytes::located,
    slice::{MemoryViews, VecViews},
};
use std::{marker::PhantomData, ops::Range};
use vstd::{
    cell::{
        CellId,
        pcell::{PCell, PointsTo},
    },
    modes::tracked_static_ref,
    prelude::*,
};

verus! {

type Block = (u64, Vec<u8>);
type Contents = PointsTo<Option<Block>>;

pub(super) tracked enum State {
    Vacant(Contents),
    Retained(&'static Contents),
}

impl State {
    spec fn permission(self) -> Contents {
        match self { Self::Vacant(p) => p, Self::Retained(p) => *p }
    }

    proof fn borrow(tracked &self) -> (tracked p: &Contents)
        ensures *p == self.permission(),
    {
        match self { Self::Vacant(p) => p, Self::Retained(p) => *p }
    }

    proof fn installed(tracked &self) -> (tracked p: &'static Contents)
        requires self is Retained,
        ensures *p == self.permission(),
    {
        match self { Self::Retained(p) => *p, Self::Vacant(_) => proof_from_false() }
    }
}

pub(crate) struct Indexed<C> {
    cell: PCell<Option<Block>>,
    index: Ghost<int>,
    primitive: PhantomData<C>,
}

spec fn reports(old: CacheView, i: int, state: State) -> bool {
    match *state.permission().value() {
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
        &&& self.caps.dom().contains(i)
        &&& cap.permission().id() == self.inner.owner[i]
        &&& cap.permission().value().is_some() == (cap is Retained)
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
    closed spec fn address(&self) -> (CellId,int) { (self.cell.id(), self.index@) }
    type Placement = C;
    fn empty<'a>() -> Slice<'a> {
        C::observe(&[])
    }
    fn slice<'a>(block: &'a Block, range: Range<usize>) -> Slice<'a> {
        C::subslice(C::shared_vec(&block.1),range)
    }
    fn block<'a>(&'a self, state: &Tracked<CacheState>) -> (r: Option<&'a Block>) {
        proof { use_type_invariant(state.borrow()); }
        let tracked cap = state.borrow().caps.tracked_borrow(self.index@);
        if self.cell.borrow(Tracked(cap.borrow())).is_some() {
            let tracked permission = cap.installed();
            self.cell.borrow(Tracked(permission)).as_ref()
        } else {
            None
        }
    }
    fn store<'a>(&'a self, b: Block, state: &mut Tracked<CacheState>) -> &'a Block {
        proof { use_type_invariant(state.borrow()); }
        let ghost i = self.index@;
        let tracked mut detached = empty_state(state@@.image);
        proof { vstd::modes::tracked_swap(state.borrow_mut(), &mut detached); }
        let tracked CacheState { inner, mut caps } = detached;
        let tracked mut permission = match caps.tracked_remove(i) {
            State::Vacant(p) => p,
            State::Retained(_) => proof_from_false(),
        };
        let _ = self.cell.borrow_mut(Tracked(&mut permission)).insert(b);
        let tracked permission = tracked_static_ref(permission);
        let r = self.cell.borrow(Tracked(permission)).as_ref().unwrap();
        proof {
            caps.tracked_insert(i,State::Retained(permission));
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
    ensures r.0.address().1 == i@, r.1@.permission().id() == r.0.address().0,
        *r.1@.permission().value() == None, r.1@ is Vacant,
{
    let (cell, Tracked(permission)) = PCell::new(None);
    (Indexed { cell, index:i, primitive:PhantomData },Tracked(State::Vacant(permission)))
}


pub(crate) fn empty<C:VecViews>(Ghost(image): Ghost<Seq<u8>>)
    -> (r: ([Indexed<C>; SLOTS],Tracked<CacheState>))
    ensures owns(r.0@,r.1@@), r.1@@.image == image, r.1@@.blocks.len() == 0,
{
    let (a,Tracked(pa)) = fresh_index::<C>(Ghost(0));
    let (b,Tracked(pb)) = fresh_index::<C>(Ghost(1));
    let (c,Tracked(pc)) = fresh_index::<C>(Ghost(2));
    let (d,Tracked(pd)) = fresh_index::<C>(Ghost(3));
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
    assert(live.caps[j].permission().id() == live@.owner[j] && live.caps.dom().contains(j));
    assert(fresh.caps[i].permission().id() == fresh@.owner[i] && fresh.caps.dom().contains(i));
    let ghost original = fresh.caps;
    let tracked mut detached = empty_state(fresh@.image);
    vstd::modes::tracked_swap(fresh,&mut detached);
    let tracked CacheState { inner, mut caps } = detached;
    let tracked cap = caps.tracked_remove(i);
    let tracked mut perm = match cap { State::Vacant(p) => p, State::Retained(_) => proof_from_false() };
    perm.is_exclusive(live.caps.tracked_borrow(j).borrow());
    caps.tracked_insert(i,State::Vacant(perm));
    assert(caps =~= original);
    *fresh = CacheState { inner, caps };
}

}
