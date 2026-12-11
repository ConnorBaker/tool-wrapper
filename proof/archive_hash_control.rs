//! The control allocation is a projection of the typed bucket map.

use super::{Key, transfer::lookup::tag_of};
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod_converse, lemma_mod_multiples_vanish};
use vstd::arithmetic::power2::{lemma_pow2_adds, pow2};
use vstd::bits::{lemma_low_bits_mask_values, lemma_usize_low_bits_mask_is_mod, low_bits_mask};
use vstd::prelude::*;

verus! {

pub open spec fn mirror(n: int, width: int, index: int) -> int {
    if n < width { width + index } else if index < width { n + index } else { index }
}
pub open spec fn physical_bucket(n: int, width: int, at: int) -> Option<int> {
    if at < n { Some(at) }
    else if n >= width { Some(at - n) }
    else if at >= width { Some(at - width) }
    else { None }
}
proof fn usize_modulus() ensures pow2(64) == 0x1_0000_0000_0000_0000nat {
    reveal_with_fuel(vstd::arithmetic::power::pow,65);
}
#[verifier::rlimit(5)]
fn second(index:usize, bucket_mask:usize, width:usize, Ghost(level):Ghost<nat>) -> (r:usize)
    requires usize::BITS == 64, level < 64, bucket_mask + 1 == pow2(level),
        index <= bucket_mask, 0 < width, pow2(level) + width <= usize::MAX,
        pow2(level) < width ==> width % pow2(level) as usize == 0,
    ensures r == mirror(pow2(level) as int,width as int,index as int),
        r < pow2(level) + width, r < pow2(level) ==> r == index,
{
    let ghost n = pow2(level) as int;
    let wrapped = index.wrapping_sub(width);
    proof {
        lemma_low_bits_mask_values();
        lemma_usize_low_bits_mask_is_mod(wrapped,level);
        assert(bucket_mask == low_bits_mask(level) as usize);
        assert((wrapped & bucket_mask) == wrapped % (n as usize));
        if index < width {
            assert(wrapped as int == usize::MAX as int + 1 + index - width);
            let exponent = (64-level) as nat;
            assert(level + exponent == 64);
            lemma_pow2_adds(level,exponent);
            usize_modulus();
            let q = pow2(exponent) as int;
            assert(n*q == pow2(64));
            assert(q*n == n*q) by(nonlinear_arith);
            assert(usize::MAX as int == 0xffff_ffff_ffff_ffffint);
            assert(q*n == usize::MAX as int + 1);
            assert(wrapped as int == q*n+(index as int-width as int));
            lemma_mod_multiples_vanish(q,index-width,n);
        } else {
            assert(wrapped == index-width);
        }
        assert((wrapped & bucket_mask) as int == (index-width) % n);
        if n < width {
            assert((width as int) % n == 0);
            let q = -(width as int / n);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(width as int,n);
            assert(width as int == -q*n) by(nonlinear_arith)
                requires width as int == (width as int / n)*n, q == -(width as int / n), {}
            assert(index-width == q*n+index) by(nonlinear_arith)
                requires width as int == -q*n, {}
            lemma_fundamental_div_mod_converse(index-width,n,q,index as int);
        } else if index < width {
            lemma_fundamental_div_mod_converse(index-width,n,-1,n+index-width);
        } else {
            lemma_fundamental_div_mod_converse(index-width,n,0,index-width);
        }
    }
    native!("control_second")
}
pub(in crate::archive_api::thin_api) open spec fn written(n:int, width:int, before:Seq<u8>, index:usize, tag:u8) -> Seq<u8> {
    before.update(index as int,tag).update(mirror(n,width,index as int),tag)
}

pub(super) fn set(bytes:&mut [u8], index:usize, ctrl:u8,
    bucket_mask:usize, width:usize, level:Ghost<nat>)
    requires usize::BITS == 64, level@ < 64, bucket_mask + 1 == pow2(level@),
        index <= bucket_mask, 0 < width, pow2(level@) + width <= usize::MAX,
        pow2(level@) < width ==> width % pow2(level@) as usize == 0,
        old(bytes).len() == pow2(level@) + width,
    ensures final(bytes)@ == written(pow2(level@) as int,width as int,old(bytes)@,index,ctrl),
{
    let index2 = second(index,bucket_mask,width,level);
    native!("control_stores")
}

pub(in crate::archive_api::thin_api) open spec fn projected(n:int, width:int, buckets:Seq<u8>) -> Seq<u8> {
    Seq::new((n+width) as nat, |at:int| match physical_bucket(n,width,at) {
        Some(i) => buckets[i],
        None => 0xff,
    })
}
proof fn project_update(n:int, width:int, buckets:Seq<u8>, index:int, value:u8)
    requires n == buckets.len(), width > 0, 0 <= index < n,
    ensures projected(n,width,buckets.update(index,value)) =~=
        projected(n,width,buckets).update(index,value).update(mirror(n,width,index),value),
{
    let m = mirror(n,width,index);
    let a = projected(n,width,buckets.update(index,value));
    let b = projected(n,width,buckets).update(index,value).update(m,value);
    assert(0 <= m < n+width);
    assert forall |i:int| 0 <= i < a.len() implies a[i] == b[i] by {
        assert((physical_bucket(n,width,i) == Some(index)) == (i == index || i == m));
    }
}
pub(in crate::archive_api::thin_api) open spec fn controls(n:usize, width:usize,
    keys:Map<usize,Key>, seeded_hash:spec_fn(Key)->u64) -> Seq<u8> {
    projected(n as int,width as int,Seq::new(n as nat, |i:int|
        if keys.dom().contains(i as usize) { tag_of(seeded_hash(keys[i as usize])) } else { 255u8 }))
}

pub(super) proof fn inserted(n:usize, width:usize, keys:Map<usize,Key>,
    seeded_hash:spec_fn(Key)->u64, index:usize, key:Key)
    requires index < n, 0 < width,
    ensures controls(n,width,keys.insert(index,key),seeded_hash) =~=
        controls(n,width,keys,seeded_hash).update(index as int,tag_of(seeded_hash(key)))
            .update(mirror(n as int,width as int,index as int),tag_of(seeded_hash(key))),
{
    let before = Seq::new(n as nat, |i:int|
        if keys.dom().contains(i as usize) { tag_of(seeded_hash(keys[i as usize])) } else { 255u8 });
    let after = Seq::new(n as nat, |i:int|
        if keys.insert(index,key).dom().contains(i as usize) {
            tag_of(seeded_hash(keys.insert(index,key)[i as usize]))
        } else { 255u8 });
    assert(after =~= before.update(index as int,tag_of(seeded_hash(key))));
    project_update(n as int,width as int,before,index as int,tag_of(seeded_hash(key)));
}

}
