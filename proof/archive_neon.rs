//! Little-endian aarch64 NEON operations in the locked memchr forward search.

use super::{Mask, Slice, Vector, marked};
use core::marker::PhantomData;
use vstd::assert_seqs_equal;
use vstd::prelude::*;
use vstd::std_specs::bits::{axiom_u64_trailing_zeros, u64_trailing_zeros};

verus! {

const MARKS:u64 = 0x8888888888888888;

pub(super) open(super) spec fn octet(bits:u128,i:u64) -> u8 { ((bits >> (8*i) as u64) & 255) as u8 }

spec fn selected(bits:u64,i:u64) -> bool { (bits >> (4*i+3) as u64) & 1 != 0 }

pub(super) trait Instructions: Copy {
    fn vld1q_u8(s:Slice<'_>, at:usize) -> (r:u128)
        requires at as int + 16 <= s@.len(),
        ensures forall|i:u64| i < 16 ==> #[trigger] octet(r,i) == s@[at+i];

    fn vdupq_n_u8(needle:u8) -> (r:u128)
        ensures forall|i:u64| i < 16 ==> #[trigger] octet(r,i) == needle;

    fn vceqq_u8(a:u128, b:u128) -> (r:u128)
        ensures forall|i:u64| i < 16 ==> #[trigger] octet(r,i)
            == if octet(a,i) == octet(b,i) {255u8} else {0u8};

    // The first eight result lanes depend on the first register.
    fn vpmaxq_u8(a:u128, b:u128) -> (r:u128)
        ensures forall|i:u64| i < 8 ==> #[trigger] octet(r,i)
            == if octet(a,(2*i) as u64) > octet(a,(2*i+1) as u64)
                { octet(a,(2*i) as u64) } else { octet(a,(2*i+1) as u64) };

    fn vshrn_n_u16(bits:u128, count:u32) -> (r:u64)
        requires 1 <= count <= 8,
        ensures forall|i:u64| i < 8 ==> #[trigger] octet(r as u128,i) == (((bits >> (16*i+count) as u64) & 255) as u8);
}

#[derive(Clone, Copy)]
pub(super) struct NeonMoveMask(u64);

impl NeonMoveMask {
    #[verifier::type_invariant]
    spec fn valid(&self) -> bool { self.0 & !MARKS == 0 }

    fn get_for_offset(self) -> (r:u64)
        ensures r == self.0,
    {
        include!(concat!(env!("MEMCHR_SEARCH"),"/neon_mask_offset_word.rs"))
    }
}

proof fn least(bits:u64) -> (r:int)
    requires bits != 0, bits & !MARKS == 0,
    ensures 0 <= r < 16, r == u64_trailing_zeros(bits) as int / 4,
        selected(bits,r as u64), forall|i:int| 0 <= i < r ==> !#[trigger] selected(bits,i as u64),
{
    axiom_u64_trailing_zeros(bits);
    let z = u64_trailing_zeros(bits) as u64;
    assert((bits >> z) & 1 == 1);
    assert(z % 4 == 3) by(bit_vector)
        requires z < 64 && (bits >> z) & 1 == 1 && bits & !0x8888888888888888u64 == 0;
    let r = z as int / 4;
    assert forall|i:int| 0 <= i < r implies !#[trigger] selected(bits,i as u64) by {
        let k = (4*i+3) as u64;
        assert(k < z);
        assert((bits >> k) & 1 == 0);
    };
    r
}

impl Mask for NeonMoveMask {
    closed spec fn lanes(self) -> Seq<bool> { Seq::new(16,|i| selected(self.0,i as u64)) }

    fn any(self) -> (r:bool) {
        let r = include!(concat!(env!("MEMCHR_SEARCH"),"/neon_mask_any.rs"));
        proof {
            use_type_invariant(&self);
            if r {
                let i = least(self.0);
                assert(self.lanes()[i]);
            } else {
                assert forall|i:int| 0 <= i < 16 implies !(#[trigger] self.lanes()[i]) by {
                    let k = i as u64;
                    let x = self.0;
                    assert(!selected(x,k)) by(bit_vector) requires x == 0;
                };
            }
        }
        r
    }

    fn or(self, other:Self) -> (r:Self) {
        proof { use_type_invariant(&self); use_type_invariant(&other); }
        let packed = include!(concat!(env!("MEMCHR_SEARCH"),"/neon_mask_or.rs"));
        proof {
            let a = self.0;
            let b = other.0;
            assert(packed & !MARKS == 0) by(bit_vector)
                requires packed == a | b && a & !MARKS == 0 && b & !MARKS == 0;
        }
        let r = NeonMoveMask(packed);
        proof {
            let a = self.0;
            let b = other.0;
            assert_seqs_equal!(r.lanes() == Seq::new(16,|i| self.lanes()[i] || other.lanes()[i]),i => {
                let k = i as u64;
                assert(selected(a | b,k) == (selected(a,k) || selected(b,k))) by(bit_vector);
            });
        }
        r
    }

    fn first_offset(self) -> (r:usize) {
        let r = include!(concat!(env!("MEMCHR_SEARCH"),"/neon_mask_first.rs"));
        proof {
            use_type_invariant(&self);
            let x = self.0;
            let i = choose|i:int| 0 <= i < 16 && self.lanes()[i];
            let k = i as u64;
            assert(x != 0) by(bit_vector) requires selected(x,k);
            let j = least(x);
            let z = u64_trailing_zeros(x);
            assert((z >> 2u32) == z / 4) by(bit_vector);
            self.lanes().index_of_first_ensures(true);
            let first = self.lanes().index_of_first(true).unwrap();
            if first < j { assert(!selected(x,first as u64)); }
            if j < first { assert(self.lanes()[j]); }
        }
        r
    }
}

spec fn picked(bits:u128,i:u64) -> bool {
    octet(bits,i) & (if i % 2 == 0 { 128u8 } else { 8u8 }) != 0
}

fn movemask<I:Instructions>(bits:u128) -> (r:NeonMoveMask)
    ensures r.lanes() == Seq::new(16,|i| picked(bits,i as u64)),
{
    let scalar64 = include!(concat!(env!("MEMCHR_SEARCH"),"/neon_movemask_word.rs"));
    let packed = include!(concat!(env!("MEMCHR_SEARCH"),"/neon_movemask_pack.rs"));
    proof { assert(packed & !MARKS == 0) by(bit_vector) requires packed == scalar64 & MARKS; }
    let r = NeonMoveMask(packed);
    proof {
        assert_seqs_equal!(r.lanes() == Seq::new(16,|i| picked(bits,i as u64)),i => {
            let j = i as u64;
            let pair = (i / 2) as u64;
            assert(octet(scalar64 as u128,pair) == ((bits >> (16*pair+4) as u64) & 255) as u8);
            assert(selected(packed,j) == picked(bits,j)) by(bit_vector)
                requires j < 16 && pair == j / 2 && packed == scalar64 & MARKS
                    && octet(scalar64 as u128,pair) == ((bits >> (16*pair+4) as u64) & 255) as u8;
        });
    }
    r
}


fn pair_nonzero<I:Instructions>(bits:u128) -> (r:bool)
    ensures r == (exists|i:u64| i < 16 && #[trigger] octet(bits,i) != 0),
{
    let low = include!(concat!(env!("MEMCHR_SEARCH"),"/neon_pairword.rs"));
    let r = include!(concat!(env!("MEMCHR_SEARCH"),"/neon_pair_nonzero.rs"));
    proof {
        let word = low as u64;
        if r {
            axiom_u64_trailing_zeros(word);
            let z = u64_trailing_zeros(word) as u64;
            let j = (z / 8) as u64;
            assert(octet(low,j) != 0) by(bit_vector)
                requires z < 64 && (word >> z) & 1 == 1 && word == low as u64 && j == z / 8;
            assert(octet(bits,(2*j) as u64) != 0 || octet(bits,(2*j+1) as u64) != 0);
        } else {
            assert forall|i:u64| i < 16 implies #[trigger] octet(bits,i) == 0 by {
                let j = (i / 2) as u64;
                assert(octet(low,j) == 0) by(bit_vector) requires word == 0 && word == low as u64 && j < 8;
                assert(i == 2*j || i == 2*j+1);
            };
        }
    }
    r
}

#[derive(Clone,Copy)]
pub(super) struct Neon<I:Instructions>(u128, PhantomData<I>);

impl<I:Instructions> Vector for Neon<I> {
    type Mask = NeonMoveMask;
    open spec fn width() -> usize { 16 }
    closed spec fn lanes(self) -> Seq<u8> { Seq::new(16,|i| octet(self.0,i as u64)) }

    fn load(s:Slice<'_>, at:usize, width:usize, aligned:bool) -> (r:Self) {
        let v = include!(concat!(env!("MEMCHR_SEARCH"),"/neon_load.rs"));
        let r = Neon(v,PhantomData);
        proof { assert_seqs_equal!(r.lanes() == s@.subrange(at as int,at+16)); }
        r
    }

    fn cmpeq(self, needle:u8) -> (r:Self) {
        let vector2 = include!(concat!(env!("MEMCHR_SEARCH"),"/neon_splat.rs"));
        let v = include!(concat!(env!("MEMCHR_SEARCH"),"/neon_cmpeq.rs"));
        let r = Neon(v,PhantomData);
        proof {
            assert_seqs_equal!(r.lanes() == self.lanes().map_values(|v:u8| if v == needle {255u8} else {0u8}),i => {
                assert(octet(vector2,i as u64) == needle);
            });
        }
        r
    }

    fn or(self, other:Self) -> (r:Self) {
        let bits = include!(concat!(env!("MEMCHR_SEARCH"),"/neon_or.rs"));
        let r = Neon(bits,PhantomData);
        proof {
            let a = self.0;
            let b = other.0;
            assert_seqs_equal!(r.lanes() == Seq::new(16,|i|
                if self.lanes()[i] != 0 || other.lanes()[i] != 0 {255u8} else {0u8}),i => {
                let j = i as u64;
                let x = self.lanes()[i];
                let y = other.lanes()[i];
                assert(octet(bits,j) == x | y) by(bit_vector)
                    requires bits == a | b && x == octet(a,j) && y == octet(b,j);
                assert((x | y) == (if x != 0 || y != 0 {255u8} else {0u8})) by(bit_vector)
                    requires (x == 0 || x == 255) && (y == 0 || y == 255);
            });
        }
        r
    }

    fn movemask(self) -> (r:Self::Mask) {
        let r = movemask::<I>(self.0);
        proof {
            assert_seqs_equal!(r.lanes() == self.lanes().map_values(|v:u8| v != 0),i => {
                let bits = self.0;
                let j = i as u64;
                let v = self.lanes()[i];
                assert(picked(bits,j) == (v != 0)) by(bit_vector)
                    requires v == octet(bits,j) && (v == 0 || v == 255);
            });
        }
        r
    }

    fn movemask_will_have_non_zero(self) -> (r:bool) {
        let r = pair_nonzero::<I>(self.0);
        proof {
            let lhs = exists|i:u64| i < 16 && #[trigger] octet(self.0,i) != 0;
            let rhs = exists|i:int| 0 <= i < self.lanes().len() && #[trigger] self.lanes()[i] != 0;
            if lhs {
                let i = choose|i:u64| i < 16 && #[trigger] octet(self.0,i) != 0;
                assert(self.lanes()[i as int] != 0);
            }
            if rhs {
                let i = choose|i:int| 0 <= i < self.lanes().len() && #[trigger] self.lanes()[i] != 0;
                assert(octet(self.0,i as u64) != 0);
            }
        }
        r
    }
}

}
