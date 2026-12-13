//! SSE2 and AVX2 vector wrappers in the locked memchr forward search.

use super::{Mask, Slice, Vector};
use vstd::assert_seqs_equal;
use vstd::prelude::*;
use vstd::std_specs::bits::{axiom_u32_trailing_zeros, u32_trailing_zeros};

verus! {

pub(super) open(super) spec fn bit(word:u32, i:u32) -> bool { (word >> i) & 1 != 0 }

pub(super) trait Instructions<const N:usize>: Copy {
    type Register: Copy;

    spec fn bytes(a:Self::Register) -> Seq<u8>;

    fn load_si(s:Slice<'_>, at:usize) -> (r:Self::Register)
        requires N > 0, (at as int + s.pointer()@.addr) % (N as int) == 0, at as int + N <= s@.len(),
        ensures Self::bytes(r) == s@.subrange(at as int,at+N);

    fn loadu_si(s:Slice<'_>, at:usize) -> (r:Self::Register)
        requires at as int + N <= s@.len(),
        ensures Self::bytes(r) == s@.subrange(at as int,at+N);

    fn set1_epi8(byte:i8) -> (r:Self::Register)
        ensures Self::bytes(r) == Seq::new(N as nat,|_| byte as u8);

    fn cmpeq_epi8(a:Self::Register, b:Self::Register) -> (r:Self::Register)
        requires Self::bytes(b).len() == Self::bytes(a).len(),
        ensures Self::bytes(r) == Seq::new(Self::bytes(a).len(),|i|
            if Self::bytes(a)[i] == Self::bytes(b)[i] {255u8} else {0u8});

    fn or_si(a:Self::Register, b:Self::Register) -> (r:Self::Register)
        requires Self::bytes(a).len() == Self::bytes(b).len(),
        ensures Self::bytes(r) == Seq::new(Self::bytes(a).len(),|i| Self::bytes(a)[i] | Self::bytes(b)[i]);

    fn movemask_epi8(a:Self::Register) -> (r:i32)
        requires Self::bytes(a).len() <= 32,
        ensures forall|i:int| 0 <= i < 32 ==> #[trigger] bit(r as u32,i as u32)
            == (i < Self::bytes(a).len() && Self::bytes(a)[i] >= 128);
}

#[derive(Clone, Copy)]
pub(super) struct SensibleMoveMask<const N:usize>(u32);

impl<const N:usize> SensibleMoveMask<N> {
    #[verifier::type_invariant]
    spec fn valid(&self) -> bool {
        N <= 32 && forall|i:int| N <= i < 32 ==> !#[trigger] bit(self.0,i as u32)
    }

    fn get_for_offset(self) -> (r:u32)
        ensures r == self.0,
    {
        include!(concat!(env!("MEMCHR_SEARCH"),"/x86_mask_offset.rs"))
    }
}

impl<const N:usize> Mask for SensibleMoveMask<N> {
    closed spec fn lanes(self) -> Seq<bool> { Seq::new(N as nat,|i| bit(self.0,i as u32)) }

    fn any(self) -> (r:bool) {
        let r = include!(concat!(env!("MEMCHR_SEARCH"),"/x86_mask_any.rs"));
        proof {
            use_type_invariant(&self);
            let x = self.0;
            if r {
                axiom_u32_trailing_zeros(x);
                let z = u32_trailing_zeros(x) as int;
                assert(bit(x,z as u32));
                assert(z < N);
                assert(self.lanes()[z]);
            } else {
                assert forall|i:int| 0 <= i < N implies !(#[trigger] self.lanes()[i]) by {
                    let j = i as u32;
                    assert(!bit(x,j)) by(bit_vector) requires x == 0;
                };
            }
        }
        r
    }

    fn or(self, other:Self) -> (r:Self) {
        let union = include!(concat!(env!("MEMCHR_SEARCH"),"/x86_mask_or.rs"));
        proof {
            use_type_invariant(&self);
            use_type_invariant(&other);
            let a = self.0;
            let b = other.0;
            assert forall|i:int| 0 <= i < 32 implies #[trigger] bit(union,i as u32) == (bit(a,i as u32) || bit(b,i as u32)) by {
                let j = i as u32;
                assert(bit(union,j) == (bit(a,j) || bit(b,j))) by(bit_vector) requires union == a | b;
            };
        }
        let r = SensibleMoveMask(union);
        proof { assert_seqs_equal!(r.lanes() == Seq::new(N as nat,|i| self.lanes()[i] || other.lanes()[i])); }
        r
    }

    fn first_offset(self) -> (r:usize) {
        let r = include!(concat!(env!("MEMCHR_SEARCH"),"/x86_mask_first.rs"));
        proof {
            use_type_invariant(&self);
            self.lanes().index_of_first_ensures(true);
            let first = self.lanes().index_of_first(true).unwrap();
            let x = self.0;
            let i = first as u32;
            assert(x != 0) by(bit_vector) requires bit(x,i);
            axiom_u32_trailing_zeros(x);
            assert(bit(x,r as u32));
            assert(r < N);
            if first < r { assert(!bit(x,i)); }
            if r < first { assert(self.lanes()[r as int]); }
        }
        r
    }
}

#[derive(Copy)]
pub(super) struct Dense<I:Instructions<N>,const N:usize>(I::Register);

impl<I:Instructions<N>, const N:usize> Clone for Dense<I,N> {
    fn clone(&self) -> Self { *self }
}

impl<I:Instructions<N>, const N:usize> Dense<I,N> {
    #[verifier::type_invariant]
    spec fn valid(&self) -> bool { N <= 32 && I::bytes(self.0).len() == N }
}

impl<I:Instructions<N>, const N:usize> Vector for Dense<I,N> {
    type Mask = SensibleMoveMask<N>;
    open spec fn width() -> usize { N }
    closed spec fn lanes(self) -> Seq<u8> { I::bytes(self.0) }

    fn load(s:Slice<'_>, at:usize, width:usize, aligned:bool) -> (r:Self) {
        let v = if aligned {
            include!(concat!(env!("MEMCHR_SEARCH"),"/x86_aligned.rs"))
        } else {
            include!(concat!(env!("MEMCHR_SEARCH"),"/x86_unaligned.rs"))
        };
        Dense(v)
    }

    fn cmpeq(self, needle:u8) -> (r:Self) {
        proof { use_type_invariant(&self); }
        let vector2 = include!(concat!(env!("MEMCHR_SEARCH"),"/x86_splat.rs"));
        let v = include!(concat!(env!("MEMCHR_SEARCH"),"/x86_eq.rs"));
        let r = Dense(v);
        proof {
            assert_seqs_equal!(r.lanes() == self.lanes().map_values(|x:u8| if x == needle {255u8} else {0u8}),i => {
                assert((needle as i8) as u8 == needle) by(bit_vector);
            });
        }
        r
    }

    fn or(self, other:Self) -> (r:Self) {
        proof { use_type_invariant(&self); }
        let vector2 = other.0;
        let v = include!(concat!(env!("MEMCHR_SEARCH"),"/x86_or.rs"));
        let r = Dense(v);
        proof {
            assert_seqs_equal!(r.lanes() == Seq::new(N as nat,|i|
                if self.lanes()[i] != 0 || other.lanes()[i] != 0 {255u8} else {0u8}),i => {
                let a = self.lanes()[i];
                let b = other.lanes()[i];
                assert(a | b == (if a != 0 || b != 0 {255u8} else {0u8})) by(bit_vector)
                    requires (a == 0 || a == 255) && (b == 0 || b == 255);
            });
        }
        r
    }

    fn movemask(self) -> (r:Self::Mask) {
        proof { use_type_invariant(&self); }
        let bits = include!(concat!(env!("MEMCHR_SEARCH"),"/x86_movemask.rs"));
        let r = SensibleMoveMask(bits);
        proof {
            assert_seqs_equal!(r.lanes() == self.lanes().map_values(|v:u8| v != 0),i => {
                assert(self.lanes()[i] == 0 || self.lanes()[i] == 255);
            });
        }
        r
    }

    fn movemask_will_have_non_zero(self) -> (r:bool) {
        let r = include!(concat!(env!("MEMCHR_SEARCH"),"/x86_any_lane.rs"));
        proof {
            let bytes = self.lanes();
            let marked = bytes.map_values(|v:u8| v != 0);
            if r {
                marked.index_of_first_ensures(true);
                let i = marked.index_of_first(true).unwrap();
                assert(bytes[i] != 0);
            } else {
                assert forall|i:int| 0 <= i < bytes.len() implies #[trigger] bytes[i] == 0 by {
                    assert(!marked[i]);
                };
            }
        }
        r
    }
}

}
