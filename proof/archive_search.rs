//! First match in the locked memchr forward byte searches.

use crate::elf_wire_admission::MemoryViews;
use crate::metadata_cache::{Slice, displaced};
use vstd::arithmetic::div_mod::lemma_mod_multiples_vanish;
use vstd::bytes::{
    lemma_auto_spec_u64_to_from_le_bytes, spec_u64_to_le_bytes as bytes, spec_u64_to_le_bytes_open,
    spec_u64_to_le_bytes_to_open, u64_from_le_bytes,
};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

#[path = "archive_neon.rs"]
mod neon;

#[path = "archive_x86.rs"]
mod dense;

#[path = "archive_x86_features.rs"]
mod std_features;

verus! {

pub(super) open(super) spec fn hit(s:Seq<u8>, i:int, a:u8, b:u8) -> bool { s[i] == a || s[i] == b }

pub(super) open(super) spec fn clear(s:Seq<u8>, lo:int, hi:int, a:u8, b:u8) -> bool {
    forall|i:int| lo <= i < hi ==> !(#[trigger] hit(s,i,a,b))
}

pub(super) open(super) spec fn first(s:Seq<u8>, lo:int, hi:int, a:u8, b:u8, r:Option<usize>) -> bool {
    match r {
        Some(i) => lo <= i < hi && hit(s,i as int,a,b) && clear(s,lo,i as int,a,b),
        None => clear(s,lo,hi,a,b),
    }
}

spec fn marked(lanes:Seq<u8>) -> bool {
    forall|i:int| 0 <= i < lanes.len() ==> #[trigger] lanes[i] == 0 || lanes[i] == 255
}

// The instruction contracts supply one lane per byte. The loop checks
// the start address, alignment, bounds and lane selection over this view.
trait Mask: Copy {
    spec fn lanes(self) -> Seq<bool>;
    fn any(self) -> (r:bool)
        ensures r == self.lanes().contains(true);
    fn or(self, other:Self) -> (r:Self)
        requires self.lanes().len() == other.lanes().len(),
        ensures r.lanes() == Seq::new(self.lanes().len(),|i| self.lanes()[i] || other.lanes()[i]);
    fn first_offset(self) -> (r:usize)
        requires self.lanes().contains(true),
        ensures r < self.lanes().len(), r as int == self.lanes().index_of_first(true).unwrap();
}

trait Vector: Copy {
    type Mask: Mask;
    spec fn width() -> usize;
    spec fn lanes(self) -> Seq<u8>;
    fn load(s:Slice<'_>, at:usize, width:usize, aligned:bool) -> (r:Self)
        requires width == Self::width(), width <= 32, at as int + width <= s@.len(),
            aligned ==> width > 0 && (at as int + s.pointer()@.addr) % (width as int) == 0,
        ensures r.lanes() == s@.subrange(at as int,at+width);
    fn cmpeq(self, needle:u8) -> (r:Self)
        ensures marked(r.lanes()), r.lanes() == self.lanes().map_values(|v:u8| if v == needle {255u8} else {0u8});
    fn or(self, other:Self) -> (r:Self)
        requires self.lanes().len() == other.lanes().len(), marked(self.lanes()), marked(other.lanes()),
        ensures marked(r.lanes()), r.lanes() == Seq::new(self.lanes().len(),|i|
            if self.lanes()[i] != 0 || other.lanes()[i] != 0 {255u8} else {0u8});
    fn movemask(self) -> (r:Self::Mask)
        requires marked(self.lanes()),
        ensures r.lanes() == self.lanes().map_values(|v:u8| v != 0);
    fn movemask_will_have_non_zero(self) -> (r:bool)
        requires marked(self.lanes()),
        ensures r == (exists|i:int| 0 <= i < self.lanes().len() && #[trigger] self.lanes()[i] != 0);
}

proof fn mask_defines_hit(mask:Seq<bool>, s:Seq<u8>, lo:int, hi:int, a:u8, b:u8)
    requires mask.len() == hi-lo,
        forall|i:int| 0 <= i < mask.len() ==> #[trigger] mask[i] == hit(s,lo+i,a,b),
    ensures mask.contains(true) == !clear(s,lo,hi,a,b),
        mask.contains(true) ==> {
            let i = mask.index_of_first(true).unwrap();
            0 <= i < mask.len() && hit(s,lo+i,a,b) && clear(s,lo,lo+i,a,b)
        },
{
    mask.index_of_first_ensures(true);
    if !clear(s,lo,hi,a,b) {
        let j = choose|j:int| lo <= j < hi && hit(s,j,a,b);
        assert(mask[j-lo]);
    }
    if mask.contains(true) {
        let j = mask.index_of_first(true).unwrap();
        assert(hit(s,lo+j,a,b));
        assert forall|i:int| lo <= i < lo+j implies !(#[trigger] hit(s,i,a,b)) by { assert(!mask[i-lo]); }
    }
}

proof fn pair_defines_hit(lanes:Seq<u8>, s:Seq<u8>, lo:int, width:int, a:u8, b:u8)
    requires lanes.len() == width,
        forall|i:int| 0 <= i < width ==> (#[trigger] lanes[i] != 0)
            == (hit(s,lo+i,a,b) || hit(s,lo+width+i,a,b)),
    ensures (exists|i:int| 0 <= i < width && #[trigger] lanes[i] != 0) == !clear(s,lo,lo+2*width,a,b),
{
    if !clear(s,lo,lo+2*width,a,b) {
        let i = choose|i:int| lo <= i < lo+2*width && hit(s,i,a,b);
        if i < lo+width { assert(lanes[i-lo] != 0); } else { assert(lanes[i-lo-width] != 0); }
    }
}

fn chunk<V:Vector>(s:Slice<'_>, cur:usize, width:usize, n1:u8, n2:u8) -> (r:Option<usize>)
    requires width == V::width(), width <= 32, cur as int + width <= s@.len() <= usize::MAX,
    ensures first(s@,cur as int,cur+width,n1,n2,r),
{
    include!(concat!(env!("MEMCHR_SEARCH"),"/two_chunk.rs"))
}

fn pair<V:Vector>(s:Slice<'_>, cur:usize, width:usize, n1:u8, n2:u8) -> (r:Option<usize>)
    requires width == V::width(), width == 16 || width == 32, cur as int + 2*width <= s@.len() <= usize::MAX,
        (cur as int + s.pointer()@.addr) % (width as int) == 0,
    ensures first(s@,cur as int,cur+2*width,n1,n2,r),
{
    include!(concat!(env!("MEMCHR_SEARCH"),"/two_pair.rs"));
    None
}

// The first load is unaligned. The mask selects the next aligned address
// even when the first byte was already aligned.
fn aligned_step(base:usize,width:usize) -> (step:usize)
    requires width == 8 || width == 16 || width == 32,
    ensures 0 < step <= width, (base as int + step) % (width as int) == 0,
{
    let mask = width - 1;
    let low = base & mask;
    assert(low == base % width) by(bit_vector)
        requires low == base & mask, mask == width - 1, width == 8 || width == 16 || width == 32;
    let step = width - low;
    proof { vstd::arithmetic::div_mod::lemma_add_mod_noop(base as int,step as int,width as int); }
    step
}

fn two_vectors<V:Vector>(s:Slice<'_>, base:usize, width:usize, n1:u8, n2:u8) -> (r:Option<usize>)
    requires width == V::width(), width == 16 || width == 32, base == s.pointer()@.addr, width <= s@.len(),
    ensures first(s@,0,s@.len() as int,n1,n2,r),
{
    let end = s.len();
    include!(concat!(env!("MEMCHR_SEARCH"),"/two_head.rs"));
    let mut cur = include!(concat!(env!("MEMCHR_SEARCH"),"/two_align.rs"));
    // The initial unaligned load may overlap the later aligned loads. A
    // miss through `cur` is sufficient even when it covered more bytes.
    proof { assert(clear(s@,0,cur as int,n1,n2)); }
    if include!(concat!(env!("MEMCHR_SEARCH"),"/two_unroll.rs")) {
        while include!(concat!(env!("MEMCHR_SEARCH"),"/two_has_pair.rs"))
            invariant cur <= end, end == s@.len(), width == V::width(), width == 16 || width == 32,
                clear(s@,0,cur as int,n1,n2),
                (s.pointer()@.addr as int + cur) % (width as int) == 0, end >= 2 * width,
            decreases end-cur,
        {
            if let Some(r) = pair::<V>(s,cur,width,n1,n2) { return Some(r); }
            let ghost before = cur;
            include!(concat!(env!("MEMCHR_SEARCH"),"/two_step.rs"));
            proof { lemma_mod_multiples_vanish(2,s.pointer()@.addr as int+before,width as int); }
        }
    }
    while include!(concat!(env!("MEMCHR_SEARCH"),"/two_has_vector.rs"))
        invariant cur <= end, end == s@.len(), width == V::width(), width == 16 || width == 32,
            width <= end, clear(s@,0,cur as int,n1,n2),
        decreases end-cur,
    {
        include!(concat!(env!("MEMCHR_SEARCH"),"/two_single.rs"));
    }
    include!(concat!(env!("MEMCHR_SEARCH"),"/two_tail.rs"))
}

pub(super) fn scalar(s:&[u8], n1:u8, n2:u8) -> (r:Option<usize>)
    ensures first(s@,0,s@.len() as int,n1,n2,r),
{
    scalar_from(s,0,n1,n2)
}

fn scalar_from(s:&[u8], start:usize, n1:u8, n2:u8) -> (r:Option<usize>)
    requires start <= s@.len(), clear(s@,0,start as int,n1,n2),
    ensures first(s@,0,s@.len() as int,n1,n2,r),
{
    let end = s.len();
    let mut ptr = start;
    while ptr < end
        invariant end == s@.len(), ptr <= end, clear(s@,0,ptr as int,n1,n2),
        decreases end-ptr,
    {
        include!(concat!(env!("MEMCHR_SEARCH"),"/scalar_step.rs"));
    }
    None
}

pub(crate) open spec fn first2(s:Seq<u8>, a:u8, b:u8) -> int {
    vstd::math::min(crate::bytes::position(s,a),crate::bytes::position(s,b))
}

// The object reader needs just the value. All implementations, including
// the scalar specialization used in that proof, have this unique answer.
pub(crate) open spec fn answer(s:Seq<u8>,a:u8,b:u8,r:Option<usize>) -> bool {
    let n = first2(s,a,b);
    0 <= n <= s.len() && r == if n < s.len() { Some(n as usize) } else { None }
}

pub(crate) fn memchr(a:u8,s:&[u8]) -> (r:Option<usize>)
    ensures answer(s@,a,a,r),
{
    let r = scalar(s,a,a);
    proof { domain_result(s@,a,a,r); }
    r
}

pub(crate) fn memchr2(a:u8,b:u8,s:&[u8]) -> (r:Option<usize>)
    ensures answer(s@,a,b,r),
        r matches Some(p) ==> p < s@.len() && (s@[p as int] == a || s@[p as int] == b),
{
    let r = scalar(s,a,b);
    proof { domain_result(s@,a,b,r); }
    r
}

proof fn domain_result(s:Seq<u8>, n1:u8, n2:u8, r:Option<usize>)
    requires first(s,0,s.len() as int,n1,n2,r),
    ensures answer(s,n1,n2,r),
{
    s.index_of_first_ensures(n1);
    s.index_of_first_ensures(n2);
    let i = first2(s,n1,n2);
    assert(i < s.len() ==> hit(s,i,n1,n2));
    match r {
        Some(j) => {
            if i < j { assert(!hit(s,i,n1,n2)); }
            if j < i { assert(hit(s,j as int,n1,n2)); }
        },
        None => { if i < s.len() { assert(!hit(s,i,n1,n2)); } },
    }
}

// The projected loops search exactly the original half-open byte range.
fn input_address(s:Slice<'_>, start:*const u8, end:*const u8) -> (address:usize)
    requires start == s.pointer(), displaced(end,start,s@.len() as int),
    ensures address == s.pointer()@.addr,
{ start as usize }

// offset_from is defined because both pointers belong to this same live
// allocation, and the nonnegative byte difference fits isize.
fn distance(s:Slice<'_>, found:*const u8, origin:*const u8) -> (r:usize)
    requires origin == s.pointer(), found@.provenance == origin@.provenance,
        0 < origin@.addr <= found@.addr < origin@.addr + s@.len() <= usize::MAX,
        s@.len() <= isize::MAX,
    ensures r == found@.addr - origin@.addr,
{ include!(concat!(env!("MEMCHR_SEARCH"),"/distance.rs")) }

fn search_slice<'a,V:MemoryViews<'a>>(
    haystack:Slice<'a>, n1:u8, n2:u8, find_raw:impl FnOnce(usize)->Option<usize>,
) -> (r:Option<usize>)
    requires find_raw.requires((haystack.pointer()@.addr,)),
        forall|offset:Option<usize>| #[trigger] find_raw.ensures((haystack.pointer()@.addr,),offset) ==>
            first(haystack@,0,haystack@.len() as int,n1,n2,offset),
    ensures answer(haystack@,n1,n2,r),
{
    include!(concat!(env!("MEMCHR_SEARCH"),"/search_slice.rs"))
}

proof fn four_defines_hit(lanes:Seq<u8>, s:Seq<u8>, lo:int, width:int, n:u8)
    requires lanes.len() == width, 0 <= lo, lo+4*width <= s.len(),
        forall|i:int| 0 <= i < width ==> (#[trigger] lanes[i] != 0)
            == (s[lo+i] == n || s[lo+width+i] == n || s[lo+2*width+i] == n || s[lo+3*width+i] == n),
    ensures (exists|i:int| 0 <= i < width && #[trigger] lanes[i] != 0) == !clear(s,lo,lo+4*width,n,n),
{
    if exists|i:int| 0 <= i < width && #[trigger] lanes[i] != 0 {
        let i = choose|i:int| 0 <= i < width && #[trigger] lanes[i] != 0;
        assert(hit(s,lo+i,n,n) || hit(s,lo+width+i,n,n)
            || hit(s,lo+2*width+i,n,n) || hit(s,lo+3*width+i,n,n));
    }
    if !clear(s,lo,lo+4*width,n,n) {
        let i = choose|i:int| lo <= i < lo+4*width && hit(s,i,n,n);
        if i < lo+width { assert(lanes[i-lo] != 0); }
        else if i < lo+2*width { assert(lanes[i-lo-width] != 0); }
        else if i < lo+3*width { assert(lanes[i-lo-2*width] != 0); }
        else { assert(lanes[i-lo-3*width] != 0); }
    }
}

fn one_chunk<V:Vector>(s:Slice<'_>, cur:usize, width:usize, n1:u8) -> (r:Option<usize>)
    requires width == V::width(), width <= 32, cur as int + width <= s@.len() <= usize::MAX,
    ensures first(s@,cur as int,cur+width,n1,n1,r),
{
    include!(concat!(env!("MEMCHR_SEARCH"),"/one_chunk.rs"))
}

fn one_four<V:Vector>(s:Slice<'_>, cur:usize, width:usize, n1:u8) -> (r:Option<usize>)
    requires width == V::width(), width == 16 || width == 32, cur as int + 4*width <= s@.len() <= usize::MAX,
        (cur as int + s.pointer()@.addr) % (width as int) == 0,
    ensures first(s@,cur as int,cur+4*width,n1,n1,r),
{
    include!(concat!(env!("MEMCHR_SEARCH"),"/one_four.rs"));
    None
}

fn one_vectors<V:Vector>(s:Slice<'_>, base:usize, width:usize, n1:u8) -> (r:Option<usize>)
    requires width == V::width(), width == 16 || width == 32, base == s.pointer()@.addr, width <= s@.len(),
    ensures first(s@,0,s@.len() as int,n1,n1,r),
{
    let end = s.len();
    include!(concat!(env!("MEMCHR_SEARCH"),"/one_head.rs"));
    let mut cur = include!(concat!(env!("MEMCHR_SEARCH"),"/one_align.rs"));
    proof { assert(clear(s@,0,cur as int,n1,n1)); }
    if include!(concat!(env!("MEMCHR_SEARCH"),"/one_unroll.rs")) {
        while include!(concat!(env!("MEMCHR_SEARCH"),"/one_has_four.rs"))
            invariant cur <= end, end == s@.len(), width == V::width(), width == 16 || width == 32,
                clear(s@,0,cur as int,n1,n1),
                (s.pointer()@.addr as int + cur) % (width as int) == 0, end >= 4 * width,
            decreases end-cur,
        {
            if let Some(r) = one_four::<V>(s,cur,width,n1) { return Some(r); }
            let ghost before = cur;
            include!(concat!(env!("MEMCHR_SEARCH"),"/one_step.rs"));
            proof { lemma_mod_multiples_vanish(4,s.pointer()@.addr as int+before,width as int); }
        }
    }
    while include!(concat!(env!("MEMCHR_SEARCH"),"/one_has_vector.rs"))
        invariant cur <= end, end == s@.len(), width == V::width(), width == 16 || width == 32,
            width <= end, clear(s@,0,cur as int,n1,n1),
        decreases end-cur,
    {
        include!(concat!(env!("MEMCHR_SEARCH"),"/one_single.rs"));
    }
    include!(concat!(env!("MEMCHR_SEARCH"),"/one_tail.rs"))
}

fn neon_one_vectors<V:Vector>(s:Slice<'_>, base:usize, needle:u8) -> (r:Option<usize>)
    requires V::width() == 16, base == s.pointer()@.addr, 16 <= s@.len(),
    ensures first(s@,0,s@.len() as int,needle,needle,r),
{
    include!(concat!(env!("MEMCHR_SEARCH"),"/neon_one_vectors.rs"))
}

fn neon_one<V:Vector>(s:Slice<'_>, base:usize, needle:u8) -> (r:Option<usize>)
    requires V::width() == 16, base == s.pointer()@.addr,
    ensures first(s@,0,s@.len() as int,needle,needle,r),
{
    include!(concat!(env!("MEMCHR_SEARCH"),"/neon_one.rs"))
}

// The portable SWAR path reads one native word and uses a scalar
// confirmation to find its first candidate, so only membership matters.
pub(super) const WIDTH:usize = 8;

fn splat(b:u8) -> (r:u64)
    ensures r as int == b as int * 0x0101010101010101,
{
    include!(concat!(env!("MEMCHR_SEARCH"),"/swar_splat.rs"))
}

spec fn lane(x:u64,i:u8) -> u8 {
    ((x >> (8 * i as u64) as u64) & 255) as u8
}

spec fn no_zero(x:u64) -> bool {
    (x & 255) as u8 != 0 && ((x >> 8u64) & 255) as u8 != 0 && ((x >> 16u64) & 255) as u8 != 0 && ((x >> 24u64) & 255) as u8 != 0
        && ((x >> 32u64) & 255) as u8 != 0 && ((x >> 40u64) & 255) as u8 != 0
        && ((x >> 48u64) & 255) as u8 != 0 && ((x >> 56u64) & 255) as u8 != 0
}

fn has_zero_byte(x:u64) -> (r:bool)
    ensures r == bytes(x).contains(0),
{
    let r = include!(concat!(env!("MEMCHR_SEARCH"),"/swar_zero.rs"));
    proof {
        let y = (((x as int - 0x0101010101010101) + 0x10000000000000000) % 0x10000000000000000) as u64;
        assert(r == ((y & !x & 0x8080808080808080) != 0));
        assert(r == !no_zero(x)) by(bit_vector)
            requires y == (((x as int - 0x0101010101010101) + 0x10000000000000000) % 0x10000000000000000) as u64
                && r == ((y & !x & 0x8080808080808080) != 0);
        spec_u64_to_le_bytes_to_open(x);
        let b = spec_u64_to_le_bytes_open(x);
        assert(no_zero(x) == !b.contains(0));
    }
    r
}

proof fn bytes_lane(x:u64,i:u8)
    requires i < 8,
    ensures bytes(x)[i as int] == lane(x,i),
{
    spec_u64_to_le_bytes_to_open(x);
    assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7);
    assert(lane(x,0) == (x & 255) as u8) by(bit_vector);
}

proof fn xor_membership(chunk:u64,v:u64,b:u8)
    requires v as int == b as int * 0x0101010101010101,
    ensures bytes(v ^ chunk).contains(0) == bytes(chunk).contains(b),
{
    lemma_auto_spec_u64_to_from_le_bytes();
    let x = v ^ chunk;
    assert forall|i:int| 0 <= i < 8 implies
        (#[trigger] bytes(x)[i] == 0) == (#[trigger] bytes(chunk)[i] == b) by {
        bytes_lane(x,i as u8);
        bytes_lane(chunk,i as u8);
        let j = i as u8;
        assert(lane(v ^ chunk,j) == lane(chunk,j) ^ b) by(bit_vector)
            requires j < 8 && v == ((b as u64) * 0x0101010101010101u64) as u64;
        let byte = lane(chunk,j);
        assert((byte ^ b == 0) == (byte == b)) by(bit_vector);
    };
    if bytes(x).contains(0) {
        let i = choose|i:int| 0 <= i < 8 && bytes(x)[i] == 0;
        assert(bytes(chunk)[i] == b);
    }
    if bytes(chunk).contains(b) {
        let i = choose|i:int| 0 <= i < 8 && bytes(chunk)[i] == b;
        assert(bytes(x)[i] == 0);
    }
}

fn either(chunk:u64,n1:u8,n2:u8) -> (r:bool)
    ensures r == (bytes(chunk).contains(n1) || bytes(chunk).contains(n2)),
{
    let (v1,v2) = include!(concat!(env!("MEMCHR_SEARCH"),"/swar_needles.rs"));
    let r = include!(concat!(env!("MEMCHR_SEARCH"),"/swar_either.rs"));
    proof { xor_membership(chunk,v1,n1); xor_membership(chunk,v2,n2); }
    r
}

fn word(s:Slice<'_>, at:usize, aligned:bool) -> (r:u64)
    requires at as int + WIDTH <= s@.len() <= usize::MAX,
        aligned ==> (at as int + s.pointer()@.addr) % (WIDTH as int) == 0,
    ensures bytes(r) == s@.subrange(at as int,at+WIDTH),
{
    let window = slice_subrange(s.bytes(),at,at+WIDTH);
    let r = u64_from_le_bytes(window);
    proof { lemma_auto_spec_u64_to_from_le_bytes(); }
    r
}

proof fn clear_word(s:Seq<u8>, at:int, a:u8, b:u8)
    requires 0 <= at, at + WIDTH <= s.len(),
        !s.subrange(at,at+WIDTH).contains(a), !s.subrange(at,at+WIDTH).contains(b),
    ensures clear(s,at,at+WIDTH,a,b),
{
    assert forall|i:int| at <= i < at+WIDTH implies !(#[trigger] hit(s,i,a,b)) by {
        assert(s.subrange(at,at+WIDTH)[i-at] == s[i]);
    };
}

pub(super) fn portable(s:Slice<'_>, base:usize, n1:u8, n2:u8) -> (r:Option<usize>)
    requires base == s.pointer()@.addr,
    ensures first(s@,0,s@.len() as int,n1,n2,r),
{
    let end = s.len();
    include!(concat!(env!("MEMCHR_SEARCH"),"/swar_head.rs"));
    let mut cur = include!(concat!(env!("MEMCHR_SEARCH"),"/swar_align.rs"));
    proof { assert(clear(s@,0,cur as int,n1,n2)); }
    while include!(concat!(env!("MEMCHR_SEARCH"),"/swar_has_word.rs"))
        invariant cur <= end, end == s@.len(), WIDTH <= end,
            (s.pointer()@.addr as int + cur) % (WIDTH as int) == 0, clear(s@,0,cur as int,n1,n2),
        decreases end-cur,
    {
        include!(concat!(env!("MEMCHR_SEARCH"),"/swar_step.rs"));
    }
    include!(concat!(env!("MEMCHR_SEARCH"),"/swar_tail.rs"))
}

fn one_word(chunk:u64, needle:u8) -> (r:bool)
    ensures r == bytes(chunk).contains(needle),
{
    let v1 = include!(concat!(env!("MEMCHR_SEARCH"),"/swar_one_needle.rs"));
    let r = include!(concat!(env!("MEMCHR_SEARCH"),"/swar_one_word.rs"));
    proof { xor_membership(chunk,v1,needle); }
    r
}

pub(super) fn portable_one(s:Slice<'_>, base:usize, n1:u8) -> (r:Option<usize>)
    requires base == s.pointer()@.addr,
    ensures first(s@,0,s@.len() as int,n1,n1,r),
{
    let end = s.len();
    include!(concat!(env!("MEMCHR_SEARCH"),"/swar_one_head.rs"));
    let mut cur = include!(concat!(env!("MEMCHR_SEARCH"),"/swar_one_align.rs"));
    proof { assert(clear(s@,0,cur as int,n1,n1)); }
    include!(concat!(env!("MEMCHR_SEARCH"),"/swar_one_short.rs"));
    while include!(concat!(env!("MEMCHR_SEARCH"),"/swar_one_has_pair.rs"))
        invariant cur <= end, end == s@.len(), 2 * WIDTH < end,
            (s.pointer()@.addr as int + cur) % (WIDTH as int) == 0, clear(s@,0,cur as int,n1,n1),
        decreases end-cur,
    {
        include!(concat!(env!("MEMCHR_SEARCH"),"/swar_one_pair.rs"));
    }
    include!(concat!(env!("MEMCHR_SEARCH"),"/swar_one_tail.rs"))
}

fn aarch64_one<V:Vector>(s:Slice<'_>, base:usize, neon:bool, needle:u8) -> (r:Option<usize>)
    requires V::width() == 16, base == s.pointer()@.addr,
    ensures first(s@,0,s@.len() as int,needle,needle,r),
{
    include!(concat!(env!("MEMCHR_SEARCH"),"/aarch64_one.rs"))
}

fn neon_two<V:Vector>(s:Slice<'_>, base:usize, n1:u8, n2:u8) -> (r:Option<usize>)
    requires V::width() == 16, base == s.pointer()@.addr,
    ensures first(s@,0,s@.len() as int,n1,n2,r),
{
    include!(concat!(env!("MEMCHR_SEARCH"),"/neon_two.rs"))
}

fn aarch64_two<V:Vector>(s:Slice<'_>, base:usize, neon:bool, n1:u8, n2:u8) -> (r:Option<usize>)
    requires V::width() == 16, base == s.pointer()@.addr,
    ensures first(s@,0,s@.len() as int,n1,n2,r),
{
    include!(concat!(env!("MEMCHR_SEARCH"),"/aarch64_two.rs"))
}

fn sse2_one<V:Vector>(s:Slice<'_>, base:usize, n1:u8) -> (r:Option<usize>)
    requires V::width() == 16, base == s.pointer()@.addr,
    ensures first(s@,0,s@.len() as int,n1,n1,r),
{
    include!(concat!(env!("MEMCHR_SEARCH"),"/sse2_one.rs"))
}

fn sse2_two<V:Vector>(s:Slice<'_>, base:usize, n1:u8, n2:u8) -> (r:Option<usize>)
    requires V::width() == 16, base == s.pointer()@.addr,
    ensures first(s@,0,s@.len() as int,n1,n2,r),
{
    include!(concat!(env!("MEMCHR_SEARCH"),"/sse2_two.rs"))
}

fn avx2_one<S:Vector,A:Vector>(s:Slice<'_>, base:usize, n1:u8) -> (r:Option<usize>)
    requires S::width() == 16, A::width() == 32, base == s.pointer()@.addr,
    ensures first(s@,0,s@.len() as int,n1,n1,r),
{
    include!(concat!(env!("MEMCHR_SEARCH"),"/avx2_one.rs"))
}

fn avx2_two<S:Vector,A:Vector>(s:Slice<'_>, base:usize, n1:u8, n2:u8) -> (r:Option<usize>)
    requires S::width() == 16, A::width() == 32, base == s.pointer()@.addr,
    ensures first(s@,0,s@.len() as int,n1,n2,r),
{
    include!(concat!(env!("MEMCHR_SEARCH"),"/avx2_two.rs"))
}

#[derive(Clone, Copy)]
enum X86 { Detect, Avx2, Sse2, Portable }

fn avx2_available<F:Publication<u64>,I:std_features::Cpu>(
    features:&mut F, cpu:&I, sse2:bool, compiled_avx2:bool, std:bool,
) -> (r:bool)
    requires std_features::valid(old(features),std_features::avx2(cpu,false)),
    ensures std_features::valid(final(features),std_features::avx2(cpu,false)),
        r == (sse2 && (compiled_avx2 || std && std_features::avx2(cpu,false))),
{
    include!(concat!(env!("MEMCHR_SEARCH"),"/x86_avx2_available.rs"))
}

fn x86_detect(sse2:bool, avx2:bool) -> (r:X86)
    ensures (r is Avx2) == (sse2 && avx2), (r is Sse2) == (sse2 && !avx2),
            (r is Portable) == !sse2,
{
    include!(concat!(env!("MEMCHR_SEARCH"),"/x86_detect.rs"))
}

spec fn selected(sse2:bool, avx2:bool) -> X86 {
    if !sse2 { X86::Portable } else if avx2 { X86::Avx2 } else { X86::Sse2 }
}

// The history records the values of a single static cell. An atomic load
// can observe any publication in that history, including the detector.
trait Publication<T:Copy>: Sized {
    spec fn history(&self) -> Seq<T>;

    fn new(value:T) -> (r:Self)
        ensures r.history() == seq![value];

    fn load(&self) -> (r:T)
        ensures self.history().contains(r);

    fn store(&mut self, value:T)
        ensures final(self).history() == old(self).history().push(value);
}

trait DispatchCache: Publication<*mut ()> {
    spec fn symbol(value:*mut ()) -> Option<X86>;

    fn erase(target:X86) -> (r:*mut ())
        ensures Self::symbol(r) == Some(target);

    fn restore(value:*mut ()) -> (r:X86)
        requires Self::symbol(value).is_some(),
        ensures Self::symbol(value) == Some(r);
}

spec fn dispatch_cache<C:DispatchCache>(cache:&C, chosen:X86) -> bool {
    let h = cache.history();
    h.len() > 0 && C::symbol(h[0]) == Some(X86::Detect)
        && forall|i:int| 0 < i < h.len() ==> C::symbol(#[trigger] h[i]) == Some(chosen)
}

fn x86_initialize<C:DispatchCache>() -> (r:C)
    ensures forall|chosen:X86| dispatch_cache(&r,chosen),
{
    include!(concat!(env!("MEMCHR_SEARCH"),"/x86_cache_init.rs"))
}

// A detector can publish to any intervening history that still satisfies
// the cache contract. Its original load does not constrain the store.
fn x86_publish<C:DispatchCache>(cache:&mut C, sse2:bool, avx2:bool) -> (r:X86)
    requires dispatch_cache(old(cache),selected(sse2,avx2)),
    ensures r == selected(sse2,avx2), dispatch_cache(final(cache),r),
        final(cache).history().drop_last() == old(cache).history(),
        final(cache).history().len() == old(cache).history().len() + 1,
{
    let fun = x86_detect(sse2,avx2);
    include!(concat!(env!("MEMCHR_SEARCH"),"/x86_cache_store.rs"));
    fun
}

fn x86_observe<C:DispatchCache>(cache:&C, Ghost(chosen):Ghost<X86>) -> (r:X86)
    requires dispatch_cache(cache,chosen),
    ensures r == X86::Detect || r == chosen,
{
    include!(concat!(env!("MEMCHR_SEARCH"),"/x86_cache_load.rs"))
}

fn x86_forward<'a,V:MemoryViews<'a>,C:DispatchCache,F:Publication<u64>,I:std_features::Cpu,S:dense::Instructions<16>,A:dense::Instructions<32>>(
    cache:&mut C, features:&mut F, cpu:&I, s:&'a [u8], sse2:bool, compiled_avx2:bool, std:bool,
    n1:u8, n2:Option<u8>,
) -> (r:Option<usize>)
    requires std_features::valid(old(features),std_features::avx2(cpu,false)),
        dispatch_cache(old(cache),selected(sse2, sse2 && (compiled_avx2 || std && std_features::avx2(cpu,false)))),
    ensures std_features::valid(final(features),std_features::avx2(cpu,false)),
        dispatch_cache(final(cache),selected(sse2, sse2 && (compiled_avx2 || std && std_features::avx2(cpu,false)))),
        answer(s@,n1,n2.unwrap_or(n1),r),
{
    let ghost chosen = selected(sse2, sse2 && (compiled_avx2 || std && std_features::avx2(cpu,false)));
    let seen = x86_observe(cache,Ghost(chosen));
    let target = match seen {
        X86::Detect => {
            let avx2 = avx2_available(features,cpu,sse2,compiled_avx2,std);
            x86_publish(cache,sse2,avx2)
        },
        chosen => chosen,
    };
    let s = V::observe(s);
    search_slice::<V>(s,n1,n2.unwrap_or(n1),|base:usize| -> (r:Option<usize>)
        requires base == s.pointer()@.addr,
        ensures first(s@,0,s@.len() as int,n1,n2.unwrap_or(n1),r),
    {
        use dense::Dense;
        match (target,n2) {
            (X86::Avx2,None) => avx2_one::<Dense<S,16>,Dense<A,32>>(s,base,n1),
            (X86::Avx2,Some(b)) => avx2_two::<Dense<S,16>,Dense<A,32>>(s,base,n1,b),
            (X86::Sse2,None) => sse2_one::<Dense<S,16>>(s,base,n1),
            (X86::Sse2,Some(b)) => sse2_two::<Dense<S,16>>(s,base,n1,b),
            (X86::Portable,None) => portable_one(s,base,n1),
            (X86::Portable,Some(b)) => portable(s,base,n1,b),
            (X86::Detect,_) => { proof { assert(false); } None },
        }
    })
}

fn native_aarch64<'a,V:MemoryViews<'a>,I:neon::Instructions>(
    s:&'a [u8], enabled:bool, n1:u8, n2:Option<u8>,
) -> (r:Option<usize>)
    ensures answer(s@,n1,n2.unwrap_or(n1),r),
{
    let s = V::observe(s);
    search_slice::<V>(s,n1,n2.unwrap_or(n1),|base:usize| -> (r:Option<usize>)
        requires base == s.pointer()@.addr,
        ensures first(s@,0,s@.len() as int,n1,n2.unwrap_or(n1),r),
    {
        match n2 {
            Some(n2) => aarch64_two::<neon::Neon<I>>(s,base,enabled,n1,n2),
            None => aarch64_one::<neon::Neon<I>>(s,base,enabled,n1),
        }
    })
}

}
