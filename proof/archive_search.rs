//! First match in the locked memchr two-needle search.

use vstd::bytes::{
    lemma_auto_spec_u64_to_from_le_bytes, spec_u64_to_le_bytes as bytes, spec_u64_to_le_bytes_open,
    spec_u64_to_le_bytes_to_open, u64_from_le_bytes,
};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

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

// The dispatch, loads, SIMD comparisons and extraction of the physical
// movemask are the native boundary. These views give one lane per byte.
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
    spec fn lanes(self) -> Seq<u8>;
    fn load(s:&[u8], at:usize, width:usize, low:usize, aligned:bool) -> (r:Self)
        requires at as int + width <= s.len(),
            aligned ==> width > 0 && (at as int + low) % (width as int) == 0,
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

fn chunk<V:Vector>(s:&[u8], cur:usize, width:usize, n1:u8, n2:u8) -> (r:Option<usize>)
    requires cur as int + width <= s.len(),
    ensures first(s@,cur as int,cur+width,n1,n2,r),
{
    include!(concat!(env!("MEMCHR_SEARCH"),"/two_chunk.rs"))
}

fn pair<V:Vector>(s:&[u8], cur:usize, width:usize, low:usize, n1:u8, n2:u8) -> (r:Option<usize>)
    requires width == 16 || width == 32, cur as int + 2*width <= s.len(),
        (cur as int + low) % (width as int) == 0,
    ensures first(s@,cur as int,cur+2*width,n1,n2,r),
{
    include!(concat!(env!("MEMCHR_SEARCH"),"/two_pair.rs"));
    None
}

// low is the original slice address modulo the vector width. The source's
// pointer operations are represented by offsets into the original slice.
fn two_vectors<V:Vector>(s:&[u8], low:usize, width:usize, n1:u8, n2:u8) -> (r:Option<usize>)
    requires width == 16 || width == 32, low < width <= s.len(),
    ensures first(s@,0,s.len() as int,n1,n2,r),
{
    let end = s.len();
    include!(concat!(env!("MEMCHR_SEARCH"),"/two_head.rs"));
    let mut cur = include!(concat!(env!("MEMCHR_SEARCH"),"/two_align.rs"));
    // The initial unaligned load may overlap the later aligned loads. A
    // miss through `cur` is sufficient even when it covered more bytes.
    proof { assert(clear(s@,0,cur as int,n1,n2)); }
    if include!(concat!(env!("MEMCHR_SEARCH"),"/two_unroll.rs")) {
        while include!(concat!(env!("MEMCHR_SEARCH"),"/two_has_pair.rs"))
            invariant cur <= end, end == s.len(), width == 16 || width == 32,
                low < width, clear(s@,0,cur as int,n1,n2),
                (low as int + cur) % (width as int) == 0, end >= 2 * width,
            decreases end-cur,
        {
            if let Some(r) = pair::<V>(s,cur,width,low,n1,n2) { return Some(r); }
            include!(concat!(env!("MEMCHR_SEARCH"),"/two_step.rs"));
        }
    }
    while include!(concat!(env!("MEMCHR_SEARCH"),"/two_has_vector.rs"))
        invariant cur <= end, end == s.len(), width == 16 || width == 32,
            low < width, width <= end, clear(s@,0,cur as int,n1,n2),
        decreases end-cur,
    {
        include!(concat!(env!("MEMCHR_SEARCH"),"/two_single.rs"));
    }
    include!(concat!(env!("MEMCHR_SEARCH"),"/two_tail.rs"))
}

pub(super) fn scalar(s:&[u8], n1:u8, n2:u8) -> (r:Option<usize>)
    ensures first(s@,0,s.len() as int,n1,n2,r),
{
    scalar_from(s,0,n1,n2)
}

fn scalar_from(s:&[u8], start:usize, n1:u8, n2:u8) -> (r:Option<usize>)
    requires start <= s.len(), clear(s@,0,start as int,n1,n2),
    ensures first(s@,0,s.len() as int,n1,n2,r),
{
    let end = s.len();
    let mut ptr = start;
    while ptr < end
        invariant end == s.len(), ptr <= end, clear(s@,0,ptr as int,n1,n2),
        decreases end-ptr,
    {
        include!(concat!(env!("MEMCHR_SEARCH"),"/scalar_step.rs"));
    }
    None
}

pub(super) proof fn domain_result(s:Seq<u8>, n1:u8, n2:u8, r:Option<usize>)
    requires first(s,0,s.len() as int,n1,n2,r),
    ensures ({ let n = super::first2(s,n1,n2);
        0 <= n <= s.len() && r == if n < s.len() { Some(n as usize) } else { None } }),
{
    s.index_of_first_ensures(n1);
    s.index_of_first_ensures(n2);
    let i = super::first2(s,n1,n2);
    assert(i < s.len() ==> hit(s,i,n1,n2));
    match r {
        Some(j) => {
            if i < j { assert(!hit(s,i,n1,n2)); }
            if j < i { assert(hit(s,j as int,n1,n2)); }
        },
        None => { if i < s.len() { assert(!hit(s,i,n1,n2)); } },
    }
}

fn two<V:Vector>(s:&[u8], low:usize, width:usize, n1:u8, n2:u8) -> (r:Option<usize>)
    requires width == 16 || width == 32, low < width,
    ensures ({ let n = super::first2(s@,n1,n2);
        r == if n < s.len() { Some(n as usize) } else { None } }),
{
    let r = if s.len() < width { scalar(s,n1,n2) } else { two_vectors::<V>(s,low,width,n1,n2) };
    proof { domain_result(s@,n1,n2,r); }
    r
}


// The portable SWAR path reads one native word and uses a scalar
// confirmation to find its first candidate, so only membership matters.
const WIDTH:usize = 8;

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

fn word(s:&[u8], at:usize, low:usize, aligned:bool) -> (r:u64)
    requires at as int + WIDTH <= s.len(),
        aligned ==> (at as int + low) % (WIDTH as int) == 0,
    ensures bytes(r) == s@.subrange(at as int,at+WIDTH),
{
    let window = slice_subrange(s,at,at+WIDTH);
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

// low is the residue of the starting address modulo the word width.
fn portable(s:&[u8], low:usize, n1:u8, n2:u8) -> (r:Option<usize>)
    requires low < WIDTH,
    ensures first(s@,0,s.len() as int,n1,n2,r),
{
    let end = s.len();
    include!(concat!(env!("MEMCHR_SEARCH"),"/swar_head.rs"));
    let mut cur = include!(concat!(env!("MEMCHR_SEARCH"),"/swar_align.rs"));
    proof { assert(clear(s@,0,cur as int,n1,n2)); }
    while include!(concat!(env!("MEMCHR_SEARCH"),"/swar_has_word.rs"))
        invariant cur <= end, end == s.len(), WIDTH <= end, low < WIDTH,
            (low as int + cur) % (WIDTH as int) == 0, clear(s@,0,cur as int,n1,n2),
        decreases end-cur,
    {
        include!(concat!(env!("MEMCHR_SEARCH"),"/swar_step.rs"));
    }
    include!(concat!(env!("MEMCHR_SEARCH"),"/swar_tail.rs"))
}

}
