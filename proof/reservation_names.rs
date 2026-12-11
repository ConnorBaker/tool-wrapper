//! The pinned fastrand sampler returns an ASCII letter or digit for every seed.
use crate::native_reservation::letter;
use vstd::prelude::*;

macro_rules! pinned {
    ($name:literal) => {
        include!(concat!(env!("NATIVE_RESERVATION"), "/", $name))
    };
}

verus! {

const STEP:u64 = pinned!("rng-step.rs");
const MIX:u64 = pinned!("rng-mix.rs");
const INVERSE:u64 = 0x32e2_5c49_d2be_af2d;
const ALPHABET:[u8;62] = pinned!("rng-alphabet.rs");

spec fn mixed(s:u64) -> u64 {
    let product = s as int * (s ^ MIX) as int;
    (product as u64) ^ ((product as u128 >> 64) as u64)
}

// The odd Weyl step permutes the full state space. Its modular inverse
// counts how many more steps reach the accepting witness at state one.
spec fn distance(s:u64) -> u64 { 1u64.wrapping_sub(s).wrapping_mul(INVERSE) }

proof fn accept_one(s:u64)
    requires mixed(s).wrapping_mul(62) < 16,
    ensures distance(s) > 0,
{
    if s == 1u64 {
        assert(mixed(1u64).wrapping_mul(62) == 0xd6a2_4dbe_5f4d_d870u64) by (compute);
    }
    assert(distance(s) != 0u64) by (bit_vector)
        requires s != 1u64,
            distance(s) == 1u64.wrapping_sub(s).wrapping_mul(0x32e2_5c49_d2be_af2du64);
}

proof fn approaches_one(s:u64)
    requires distance(s) > 0,
    ensures distance(s.wrapping_add(STEP)) as int == distance(s) as int - 1,
{
    let offset = 1u64.wrapping_sub(s);
    assert(1u64.wrapping_sub(s.wrapping_add(STEP)) == offset.wrapping_sub(STEP)) by (bit_vector)
        requires offset == 1u64.wrapping_sub(s);
    let next = offset.wrapping_sub(STEP);
    let before = offset.wrapping_mul(INVERSE);
    let after = next.wrapping_mul(INVERSE);
    assert(after == before.wrapping_sub(1u64)) by (bit_vector)
        requires after == next.wrapping_mul(0x32e2_5c49_d2be_af2du64),
            before == offset.wrapping_mul(0x32e2_5c49_d2be_af2du64),
            next == offset.wrapping_sub(0x2d35_8dcc_aa6c_78a5u64);
}

fn gen_u64(state:&mut u64) -> (r:u64)
    ensures *final(state) == old(state).wrapping_add(STEP), r == mixed(*final(state)),
{
    pinned!("rng-gen.rs")
}

fn mul_high_u64(a:u64, b:u64) -> (r:u64)
    requires b == 62,
    ensures r < 62,
{
    let r = pinned!("rng-high.rs");
    proof {
        let product: u128 = ((a as u128) * (b as u128)) as u128;
        assert((product >> 64) == product / 18446744073709551616u128) by (bit_vector);
        assert(product < 62 * 18446744073709551616int);
    }
    r
}

fn gen_mod_u64(state:&mut u64, n:u64) -> (r:u64)
    requires n == 62,
    ensures r < n,
{
    pinned!("rng-mod.rs")
}

fn usize_index(state:&mut u64, count:usize) -> (r:usize)
    requires count == 62,
    ensures r < count,
{
    let low = 0usize;
    let high = count - 1;
    pinned!("rng-range.rs")
}

fn choice(state:&mut u64, alphabet:&[u8;62]) -> (r:Option<u8>)
    ensures r is Some, exists|i:int| 0 <= i < alphabet.len() && #[trigger] alphabet@[i] == r.unwrap(),
{
    pinned!("rng-choice.rs")
}

proof fn alphabet_member(i:int)
    requires 0 <= i < ALPHABET.len(),
    ensures letter(ALPHABET@[i]),
{
    pinned!("rng-alphabet-proof.rs")
}

pub(super) fn alphanumeric(state:&mut u64) -> (r:u8)
    ensures letter(r),
{
    let byte = pinned!("rng-byte.rs");
    proof {
        let i = choose|i:int| 0 <= i < ALPHABET.len() && ALPHABET@[i] == byte;
        alphabet_member(i);
    }
    byte
}

}
