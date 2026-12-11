//! Occupied coordinates from hashbrown's aligned control groups.

use super::Key;
use std::collections::HashSet;
use vstd::prelude::*;

verus! {

pub(in crate::archive_api::thin_api) trait Control {
    type Mask;
    spec fn slots(&self, set:&HashSet<Key>) -> Map<usize,Key>;
    spec fn mask(&self, set:&HashSet<Key>) -> usize;
    spec fn bits(&self, mask:&Self::Mask) -> Set<usize>;
    spec fn lane_width(&self) -> usize;

    fn width(&self) -> (r:usize)
        ensures r == self.lane_width(), r == 8 || r == 16;

    // Aligned load of the initialized control group, projected to its full
    // lanes after applying the architecture's bitmask iterator normalization.
    fn aligned(&self, set:&HashSet<Key>, at:usize, width:usize) -> (r:Self::Mask)
        requires at <= self.mask(set), width == 8 || width == 16, at % width == 0,
        ensures forall|i:usize| #[trigger] self.bits(&r).contains(i)
            == (i < width && at + i <= self.mask(set) && self.slots(set).dom().contains((at + i) as usize));

    fn next_bit(&self, mask:&mut Self::Mask) -> (r:Option<usize>)
        ensures match r {
            Some(i) => self.bits(old(mask)).contains(i) && self.bits(final(mask)) == self.bits(old(mask)).remove(i),
            None => self.bits(old(mask)).is_empty() && self.bits(final(mask)).is_empty(),
        };
}

pub(super) struct Cursor<M> {
    current_group: M,
    group_first_index: usize,
    ctrl: usize,
    items: usize,
    width: usize,
}

pub(super) closed spec fn left<K:Control>(io:&K, set:&HashSet<Key>, c:&Cursor<K::Mask>) -> Set<usize> {
    io.slots(set).dom().filter(|at:usize| at >= c.group_first_index + c.width ||
        at >= c.group_first_index && io.bits(&c.current_group).contains((at - c.group_first_index) as usize))
}

spec fn valid<K:Control>(io:&K, set:&HashSet<Key>, c:&Cursor<K::Mask>) -> bool {
    &&& c.width == 8 || c.width == 16
    &&& c.ctrl == c.group_first_index
    &&& c.group_first_index <= io.mask(set)
    &&& c.group_first_index % c.width == 0
    &&& forall|i:usize| #[trigger] io.bits(&c.current_group).contains(i)
        ==> i < c.width && c.group_first_index + i <= io.mask(set)
            && io.slots(set).dom().contains((c.group_first_index + i) as usize)
}

pub(super) closed spec fn ready<K:Control>(io:&K, set:&HashSet<Key>, c:&Cursor<K::Mask>) -> bool {
    &&& valid(io,set,c)
    &&& c.items == left(io,set,c).len()
}

pub(super) fn start<K:Control>(io:&K, set:&HashSet<Key>, items:usize) -> (r:Cursor<K::Mask>)
    requires items == io.slots(set).dom().len(),
        forall|i:usize| #[trigger] io.slots(set).dom().contains(i) ==> i <= io.mask(set),
    ensures ready(io,set,&r), left(io,set,&r) == io.slots(set).dom(),
{
    let width = io.width();
    let c = native!("full_cursor_init");
    assert(left(io,set,&c) =~= io.slots(set).dom());
    c
}

fn next_nonempty<K:Control>(io:&K, set:&HashSet<Key>, c:&mut Cursor<K::Mask>) -> (r:Option<usize>)
    requires ready(io,set,old(c)), old(c).items > 0,
        forall|i:usize| #[trigger] io.slots(set).dom().contains(i) ==> i <= io.mask(set),
    ensures valid(io,set,final(c)), final(c).items == old(c).items,
        r matches Some(i) && left(io,set,old(c)).contains(i)
            && left(io,set,final(c)) == left(io,set,old(c)).remove(i),
{ native!("full_cursor_nonempty") }

pub(super) fn next<K:Control>(io:&K, set:&HashSet<Key>, c:&mut Cursor<K::Mask>) -> (r:Option<usize>)
    requires ready(io,set,old(c)),
        forall|i:usize| #[trigger] io.slots(set).dom().contains(i) ==> i <= io.mask(set),
    ensures ready(io,set,final(c)),
        match r {
            Some(i) => left(io,set,old(c)).contains(i) && left(io,set,final(c)) == left(io,set,old(c)).remove(i),
            None => left(io,set,old(c)).is_empty() && left(io,set,final(c)).is_empty(),
        },
{
    broadcast use vstd::set::lemma_set_remove_len;
    native!("full_cursor_next")
}

}
