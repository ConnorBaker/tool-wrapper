//! Occupied coordinates from hashbrown's aligned control groups.

use super::super::{Buckets, lanes as simd, ready as table_ready};
use super::Key;
use std::collections::HashSet;
use vstd::prelude::*;

verus! {

proof fn aligned_extent(n:int, width:usize, groups:int, at:usize)
    requires width == 8 || width == 16, at < n, at % width == 0,
        n >= width ==> n == groups * width,
    ensures if n >= width { at + width <= n } else { at == 0 },
{
    if width == 8 {
        assert(at % 8 == 0);
    } else {
        assert(at % 16 == 0);
    }
}

fn aligned<K:Buckets>(io:&K, set:&HashSet<Key>, at:usize, width:usize) -> (word:u64)
    requires table_ready(io,set), width == io.lane_width(), width == 8 || width == 16,
        at <= io.mask(set), at % width == 0,
    ensures simd::normalized(word,width), forall|i:usize| #[trigger] simd::lane(word,width,i) ==
        (i < width && at + i <= io.mask(set) && io.slots(set).dom().contains((at + i) as usize)),
{
    let block = io.table(set);
    let (_,_,geometry) = io.geometry(block);
    proof {
        io.observe_slots(set);
        aligned_extent(io.mask(set) as int + 1,width,vstd::arithmetic::power2::pow2(geometry@.1) as int,at);
    }
    let word = simd::occupied(io,block,at,width);
    assert forall|i:usize| #[trigger] simd::lane(word,width,i) ==
        (i < width && at + i <= io.mask(set) && io.slots(set).dom().contains((at + i) as usize)) by {
        if i < width {
            let byte = io.control_bytes(block)[at+i];
            assert(simd::lane(word,width,i) == !simd::high(byte));
            if io.mask(set) == 0 {
                assert(io.slots(set).dom().is_empty());
                assert(byte == 255);
            } else {
                let count = (io.mask(set)+1) as usize;
                super::lookup::control_byte(io,block,count,width,at,i);
                if count >= width {
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(at+i,count as int,0,at+i);
                }
            }
            assert(simd::high(255u8)) by(bit_vector);
        }
    }
    word
}

pub(super) struct Cursor {
    current_group: u64,
    group_first_index: usize,
    ctrl: usize,
    items: usize,
    width: usize,
}

pub(super) closed spec fn left<K:Buckets>(io:&K, set:&HashSet<Key>, c:&Cursor) -> Set<usize> {
    io.slots(set).dom().filter(|at:usize| at >= c.group_first_index + c.width ||
        at >= c.group_first_index && simd::lane(c.current_group,c.width,(at - c.group_first_index) as usize))
}

spec fn valid<K:Buckets>(io:&K, set:&HashSet<Key>, c:&Cursor) -> bool {
    &&& c.width == 8 || c.width == 16
    &&& table_ready(io,set) && c.width == io.lane_width()
    &&& simd::normalized(c.current_group,c.width)
    &&& c.ctrl == c.group_first_index
    &&& c.group_first_index <= io.mask(set)
    &&& c.group_first_index % c.width == 0
    &&& forall|i:usize| #[trigger] simd::lane(c.current_group,c.width,i)
        ==> i < c.width && c.group_first_index + i <= io.mask(set)
            && io.slots(set).dom().contains((c.group_first_index + i) as usize)
}

pub(super) closed spec fn ready<K:Buckets>(io:&K, set:&HashSet<Key>, c:&Cursor) -> bool {
    &&& valid(io,set,c)
    &&& c.items == left(io,set,c).len()
}

pub(super) fn start<K:Buckets>(io:&K, set:&HashSet<Key>, items:usize) -> (r:Cursor)
    requires table_ready(io,set), items == io.slots(set).dom().len(),
        forall|i:usize| #[trigger] io.slots(set).dom().contains(i) ==> i <= io.mask(set),
    ensures ready(io,set,&r), left(io,set,&r) == io.slots(set).dom(),
{
    let width = io.width();
    let c = native!("full_cursor_init");
    assert(left(io,set,&c) =~= io.slots(set).dom());
    c
}

fn next_nonempty<K:Buckets>(io:&K, set:&HashSet<Key>, c:&mut Cursor) -> (r:Option<usize>)
    requires ready(io,set,old(c)), old(c).items > 0,
        forall|i:usize| #[trigger] io.slots(set).dom().contains(i) ==> i <= io.mask(set),
    ensures valid(io,set,final(c)), final(c).items == old(c).items,
        r matches Some(i) && left(io,set,old(c)).contains(i)
            && left(io,set,final(c)) == left(io,set,old(c)).remove(i),
{ native!("full_cursor_nonempty") }

pub(super) fn next<K:Buckets>(io:&K, set:&HashSet<Key>, c:&mut Cursor) -> (r:Option<usize>)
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
