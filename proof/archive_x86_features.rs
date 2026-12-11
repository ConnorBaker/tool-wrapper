//! AVX2 observation and the selected cache word in Rust's x86 detector.

use super::Publication;
use vstd::prelude::*;

include!(concat!(env!("MEMCHR_SEARCH"), "/std_features.rs"));

verus! {

struct Feature;
const CAPACITY:u32 = include!(concat!(env!("MEMCHR_SEARCH"),"/std_cell_capacity.rs"));
fn cell_mask() -> (r:u64)
    ensures r == 0x7fffffffffffffff,
{
    proof { assert((1u64 << CAPACITY) == 0x8000000000000000) by(bit_vector); }
    include!(concat!(env!("MEMCHR_SEARCH"),"/std_cell_mask.rs"))
}
const INITIALIZED_BIT:u64 = include!(concat!(env!("MEMCHR_SEARCH"),"/std_cell_flag.rs"));

pub(super) struct CpuidResult { pub(super) eax:u32, pub(super) ebx:u32, pub(super) ecx:u32, pub(super) edx:u32 }

pub(super) trait Cpu {
    spec fn report(&self, leaf:u32, subleaf:u32) -> CpuidResult;
    spec fn xcr0(&self) -> u64;

    fn cpuid(&self,leaf:u32,subleaf:u32) -> (r:CpuidResult)
        ensures r == self.report(leaf,subleaf);

    fn xgetbv(&self,index:u32) -> (r:u64)
        requires index == 0, bit_set(self.report(1,0).ecx as u128,26), bit_set(self.report(1,0).ecx as u128,27),
        ensures r == self.xcr0();

    // Vendor-specific feature writes cannot affect the AVX2 bit.
    fn vendor(&self, ebx:u32, ecx:u32, edx:u32) -> u8;
}

pub(super) open(super) spec fn avx2<C:Cpu>(cpu:&C,sgx:bool) -> bool {
    !sgx && cpu.report(0,0).eax >= 7 && bit_set(cpu.report(1,0).ecx as u128,26) && bit_set(cpu.report(1,0).ecx as u128,27)
        && cpu.xcr0() & 6 == 6 && bit_set(cpu.report(7,0).ebx as u128,5)
}

pub(super) open(super) spec fn bit_set(x:u128,bit:u32) -> bool { x & (1u128 << bit) != 0 }
spec fn avx2_bit(x:u128) -> bool { bit_set(x,Feature::avx2) }

fn test_bit(x:u128,bit:u32) -> (r:bool)
    requires bit < 128,
    ensures r == bit_set(x,bit),
{
    include!(concat!(env!("MEMCHR_SEARCH"),"/std_test.rs"))
}

fn test_cpu_bit(x:u64,bit:u32) -> (r:bool)
    requires bit < 64,
    ensures r == bit_set(x as u128,bit),
{
    let b = include!(concat!(env!("MEMCHR_SEARCH"),"/std_cpu_bit.rs"));
    proof { assert(b == bit_set(x as u128,bit)) by (bit_vector) requires bit < 64, b == ((x & (1u64 << bit)) != 0); }
    b
}

struct Initializer(u128);

impl Initializer {
    fn test(&self,bit:u32) -> (r:bool)
        requires bit < 128,
        ensures r == bit_set(self.0,bit),
    { test_bit(self.0,bit) }

    fn set(&mut self,bit:u32)
        requires bit < 128,
        ensures avx2_bit(final(self).0) == (avx2_bit(old(self).0) || bit == Feature::avx2),
    {
        let x = self.0;
        let v = include!(concat!(env!("MEMCHR_SEARCH"),"/std_set.rs"));
        proof { assert(avx2_bit(v) == (avx2_bit(x) || bit == Feature::avx2)) by(bit_vector)
            requires bit < 128, v == x | 1u128 << bit; }
        self.0 = v;
    }

    fn unset(&mut self,bit:u32)
        requires bit < 128,
        ensures avx2_bit(final(self).0) == (avx2_bit(old(self).0) && bit != Feature::avx2),
    {
        let x = self.0;
        let v = include!(concat!(env!("MEMCHR_SEARCH"),"/std_unset.rs"));
        proof { assert(avx2_bit(v) == (avx2_bit(x) && bit != Feature::avx2)) by(bit_vector)
            requires bit < 128, v == x & !(1u128 << bit); }
        self.0 = v;
    }
}

fn enable(value:&mut Initializer,r:u32,rb:u32,f:u32) -> (present:bool)
    requires rb < 32, f < 128,
    ensures present == bit_set(r as u128,rb),
        avx2_bit(final(value).0) == (avx2_bit(old(value).0) || present && f == Feature::avx2),
{
    include!(concat!(env!("MEMCHR_SEARCH"),"/std_enable.rs"))
}

fn detect<C:Cpu>(cpu:&C,sgx:bool) -> (r:Initializer)
    ensures avx2_bit(r.0) == avx2(cpu,sgx),
{
    proof { assert(!avx2_bit(0) && !bit_set(0,5)) by(bit_vector); }
    include!(concat!(env!("MEMCHR_SEARCH"),"/std_detect.rs"))
}

pub(super) closed spec fn valid<C:Publication<u64>>(cache:&C,enabled:bool) -> bool {
    forall|i:int| 0 <= i < cache.history().len() ==> {
        let word = #[trigger] cache.history()[i];
        word == 0 || (word & INITIALIZED_BIT != 0 && avx2_bit(word as u128) == enabled)
    }
}

fn initialize<C:Publication<u64>>() -> (r:C)
    ensures forall|enabled:bool| valid(&r,enabled),
{
    include!(concat!(env!("MEMCHR_SEARCH"),"/std_cell_new.rs"))
}

fn publish<C:Publication<u64>>(cache:&mut C, detected:Initializer, enabled:bool)
    requires valid(old(cache),enabled), avx2_bit(detected.0) == enabled,
    ensures valid(final(cache),enabled), final(cache).history().last() != 0,
{
    let mask = cell_mask();
    let value = detected;
    let value = include!(concat!(env!("MEMCHR_SEARCH"),"/std_cell_payload.rs"));
    let word = include!(concat!(env!("MEMCHR_SEARCH"),"/std_cell_write.rs"));
    proof {
        let raw = detected.0;
        assert(avx2_bit(word as u128) == enabled && word & INITIALIZED_BIT != 0 && word != 0) by(bit_vector)
            requires mask == 0x7fffffffffffffff, value == (raw as u64 & mask), avx2_bit(raw) == enabled,
                word == value | INITIALIZED_BIT;
    }
    let ghost before = cache.history();
    cache.store(word);
    proof {
        assert(cache.history().len() == before.len() + 1);
        assert(cache.history()[before.len() as int] == word);
        assert(cache.history().last() == word);
    }
}

fn observe<C:Publication<u64>>(cache:&C, bit:u32, Ghost(enabled):Ghost<bool>) -> (r:Option<bool>)
    requires valid(cache,enabled), bit == Feature::avx2,
    ensures r.is_none() || r == Some(enabled),
{
    include!(concat!(env!("MEMCHR_SEARCH"),"/std_cell_read.rs"))
}

pub(super) fn reported<C:Publication<u64>,I:Cpu>(cache:&mut C,cpu:&I,sgx:bool) -> (r:bool)
    requires valid(old(cache),avx2(cpu,sgx)),
    ensures r == avx2(cpu,sgx), valid(final(cache),r),
{
    let bit = Feature::avx2;
    let (relative_bit,idx) = include!(concat!(env!("MEMCHR_SEARCH"),"/std_cell_index.rs"));
    assert(idx == 0 && relative_bit == bit);
    let ghost enabled = avx2(cpu,sgx);
    match observe(cache,relative_bit,Ghost(enabled)) {
        Some(r) => r,
        None => {
            let detected = detect(cpu,sgx);
            let r = detected.test(bit);
            publish(cache,detected,r);
            r
        },
    }
}

}
