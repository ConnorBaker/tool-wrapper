//! First match in the locked memchr two-needle vector search.

use vstd::prelude::*;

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
    let end = s.len();
    let mut ptr = 0;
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

}
