//! Interpret one hashbrown control load through the target's raw match word.

use super::transfer::Table;
use vstd::{
    prelude::*,
    std_specs::bits::{axiom_u64_trailing_zeros, u64_trailing_zeros},
};

verus! {

pub(in crate::archive_api::thin_api) open spec fn high(byte:u8) -> bool {
    byte & 0x80 != 0
}

pub(in crate::archive_api::thin_api) open spec fn marked(word:u64, width:usize, lane:usize) -> bool {
    (word >> (if width == 8 { 8*lane+7 } else { lane as int }) as u64) & 1 != 0
}

pub(in crate::archive_api::thin_api) open spec fn lane(word:u64, width:usize, i:usize) -> bool {
    i < width && marked(word,width,i)
}

pub(in crate::archive_api::thin_api) open spec fn iteration_mask(width:usize) -> u64 {
    if width == 8 { 0x8080_8080_8080_8080 } else { 0xffff }
}

pub(in crate::archive_api::thin_api) open spec fn normalized(word:u64, width:usize) -> bool {
    word & !iteration_mask(width) == 0
}

fn iteration_parameters(width:usize) -> (r:(usize,u64))
    requires width == 8 || width == 16,
    ensures r.0 == (if width == 8 { 8usize } else { 1usize }), r.1 == iteration_mask(width),
{
    let result = if width == 8 { native!("simd_neon_iter") } else { native!("simd_sse_iter") };
    if width == 16 {
        let mask = result.1;
        assert(mask == 0xffff) by(bit_vector) requires mask == (!0u16) as u64;
    }
    result
}

pub(super) fn into_iter(word:u64, width:usize) -> (r:u64)
    requires width == 8 || width == 16,
    ensures normalized(r,width), forall|i:usize| #[trigger] lane(r,width,i) == lane(word,width,i),
{
    let (_,mask) = iteration_parameters(width);
    let result = native!("simd_into_iter");
    assert(normalized(result,width)) by(bit_vector)
        requires result == word & iteration_mask(width), width == 8 || width == 16;
    assert forall|i:usize| #[trigger] lane(result,width,i) == lane(word,width,i) by {
        if i < width {
            assert(marked(result,width,i) == marked(word,width,i)) by(bit_vector)
                requires width == 8 || width == 16, i < width, result == word & iteration_mask(width);
        }
    }
    result
}

pub(in crate::archive_api::thin_api) open spec fn selected(word:u64, bit:u64) -> bool { (word >> bit) & 1 == 1 }

// Before into_iter, an NEON comparison produces complete bytes of ones.
// For lowest_set_bit it suffices that every set bit marks its own lane.
pub(super) open spec fn packed(word:u64, width:usize) -> bool {
    if width == 8 {
        forall|b:u64| b < 64 && #[trigger] selected(word,b) ==> marked(word,8,(b/8) as usize)
    } else { normalized(word,width) }
}

pub(super) fn load<T:Table>(io:&T, block:&T::Block, at:usize, width:usize, aligned:bool) -> (r:T::Group)
    requires width == io.block_width(block), width == 8 || width == 16,
        at as int + width <= io.control_bytes(block).len(), aligned ==> at % width == 0,
    ensures io.group_bytes(&r) == io.control_bytes(block).subrange(at as int,at+width),
{
    if aligned {
        if width == 8 { native!("simd_neon_aligned") } else { native!("simd_sse_aligned") }
    } else {
        if width == 8 { native!("simd_neon_load") } else { native!("simd_sse_load") }
    }
}

fn neon_compare<T:Table>(io:&T, cmp:T::Group, at:usize) -> (word:u64)
    requires io.group_bytes(&cmp).len() == 8, at == 0,
        forall|i:int| 0 <= i < 8 ==> #[trigger] io.group_bytes(&cmp)[i] == 0 || io.group_bytes(&cmp)[i] == 255,
    ensures packed(word,8), forall|i:usize| i < 8 ==>
        #[trigger] marked(word,8,i) == (io.group_bytes(&cmp)[i as int] == 255),
{
    let ghost bytes = io.group_bytes(&cmp);
    let word = io.neon_pack(cmp,at);
    proof {
        assert forall|b:u64| b < 64 implies #[trigger] selected(word,b) == (bytes[b as int/8] == 255) by {
            let byte = bytes[b as int/8];
            let offset = b % 8;
            assert(selected(byte as u64,offset) == (byte == 255)) by(bit_vector)
                requires offset < 8, byte == 0 || byte == 255;
        }
        assert forall|i:usize| i < 8 implies #[trigger] marked(word,8,i) == (bytes[i as int] == 255) by {
            let bit = (8*i+7) as u64;
            assert(marked(word,8,i) == selected(word,bit)) by(bit_vector)
                requires i < 8, bit == (8*i+7) as u64;
            assert(selected(word,bit) == (bytes[bit as int/8] == 255));
        }
        assert(packed(word,8));
    }
    word
}

fn sse_sign<T:Table>(io:&T, group:T::Group) -> (word:u64)
    requires io.group_bytes(&group).len() == 16,
    ensures normalized(word,16), forall|i:usize| i < 16 ==>
        #[trigger] marked(word,16,i) == high(io.group_bytes(&group)[i as int]),
{
    let word = native!("simd_sse_special");
    assert(normalized(word,16)) by(bit_vector) requires word <= 65535;
    word
}

pub(super) fn match_tag<T:Table>(io:&T, group:T::Group, width:usize, tag:u8) -> (r:u64)
    requires width == io.group_bytes(&group).len(), width == 8 || width == 16,
    ensures packed(r,width), forall|i:usize| #[trigger] lane(r,width,i) ==
        (i < width && io.group_bytes(&group)[i as int] == tag),
{
    assert(high(0xffu8) && !high(0u8)) by(bit_vector);
    if width == 8 { native!("simd_neon_match") } else { native!("simd_sse_match") }
}

pub(super) fn special<T:Table>(io:&T, group:T::Group, width:usize) -> (r:u64)
    requires width == io.group_bytes(&group).len(), width == 8 || width == 16,
    ensures packed(r,width), forall|i:usize| #[trigger] lane(r,width,i) ==
        (i < width && high(io.group_bytes(&group)[i as int])),
{
    if width == 8 { native!("simd_neon_special") } else { sse_sign(io,group) }
}

pub(super) fn occupied<T:Table>(io:&T, block:&T::Block, at:usize, width:usize) -> (r:u64)
    requires width == io.block_width(block), width == 8 || width == 16,
        at as int + width <= io.control_bytes(block).len(), at % width == 0,
    ensures normalized(r,width), forall|i:usize| #[trigger] lane(r,width,i) ==
        (i < width && !high(io.control_bytes(block)[at+i])),
{
    let group = load(io,block,at,width,true);
    let ghost bytes = io.group_bytes(&group);
    let word = if width == 8 { native!("simd_neon_full") }
        else {
            let special = sse_sign(io,group);
            let full = native!("simd_sse_full");
            assert forall|i:usize| i < 16 implies #[trigger] marked(full,16,i) == !marked(special,16,i) by {
                assert(marked(full,16,i) == !marked(special,16,i)) by(bit_vector)
                    requires i < 16, full == (!(special as u16)) as u64;
            }
            full
        };
    assert forall|i:usize| #[trigger] lane(word,width,i) ==
        (i < width && !high(io.control_bytes(block)[at+i])) by {
        if i < width { assert(bytes[i as int] == io.control_bytes(block)[at+i]); }
    }
    into_iter(word,width)
}

pub(super) fn any(word:u64, width:usize) -> (r:bool)
    requires packed(word,width), width == 8 || width == 16,
    ensures r == exists|i:usize| #[trigger] lane(word,width,i),
{
    proof {
        if word != 0 {
            let i = lowest(word,width);
            assert(lane(word,width,i));
        } else {
            assert forall|i:usize| !#[trigger] lane(word,width,i) by {
                assert(!marked(word,width,i)) by(bit_vector) requires word == 0;
            }
        }
    }
    native!("simd_any")
}

proof fn lowest(word:u64, width:usize) -> (r:usize)
    requires word != 0, normalized(word,width) || packed(word,width), width == 8 || width == 16,
    ensures r < width, marked(word,width,r),
        forall |i:usize| i < r ==> !#[trigger] marked(word,width,i),
        r == u64_trailing_zeros(word) as int / (if width == 8 {8int} else {1int}),
        normalized(word,width) ==> u64_trailing_zeros(word) == (if width == 8 {8*r+7} else {r as int}),
{
    axiom_u64_trailing_zeros(word);
    let z = u64_trailing_zeros(word) as u64;
    assert(selected(word,z));
    if normalized(word,width) {
        assert(width == 8 ==> z % 8 == 7) by(bit_vector)
            requires width == 8 || width == 16, z < 64, selected(word,z), normalized(word,width);
        assert(width == 16 ==> z < 16) by(bit_vector)
            requires width == 8 || width == 16, z < 64, selected(word,z), normalized(word,width);
    } else {
        assert(width == 8);
        assert(marked(word,8,(z/8) as usize));
    }
    let r = (z as int / (if width == 8 {8int} else {1int})) as usize;
    assert forall|i:usize| i < r implies !#[trigger] marked(word,width,i) by {
        let bit = (if width == 8 {8*i+7} else {i as int}) as u64;
        assert(bit < z);
        assert((word >> bit) & 1 == 0);
    }
    r
}

fn nonzero_lane(word:u64, width:usize) -> (r:usize)
    requires word != 0, normalized(word,width) || packed(word,width), width == 8 || width == 16,
    ensures r < width, marked(word,width,r),
        forall |i:usize| i < r ==> !#[trigger] marked(word,width,i),
{
    let (stride,_) = iteration_parameters(width);
    proof { lowest(word,width); }
    native!("simd_nonzero_lane")
}

fn nonzero(word:u64) -> (r:Option<u64>)
    ensures r == if word == 0 { None } else { Some(word) },
{ if word == 0 { None } else { Some(word) } }

pub(super) fn first(word:u64, width:usize) -> (r:Option<usize>)
    requires normalized(word,width) || packed(word,width), width == 8 || width == 16,
    ensures match r {
        Some(i) => word != 0 && i < width && marked(word,width,i)
            && forall|j:usize| j < i ==> !#[trigger] marked(word,width,j),
        None => word == 0 && forall |i:usize| !#[trigger] lane(word,width,i),
    },
{
    if word == 0 {
        assert forall|i:usize| !#[trigger] lane(word,width,i) by {
            if i < width {
                assert(!marked(word,width,i)) by(bit_vector) requires word == 0;
            }
        }
    }
    native!("simd_first")
}

fn remove(word:u64, width:usize, Ghost(i):Ghost<usize>) -> (r:u64)
    requires word != 0, normalized(word,width), width == 8 || width == 16, i < width, marked(word,width,i),
        forall|j:usize| j < i ==> !#[trigger] marked(word,width,j),
    ensures normalized(r,width), r < word,
        forall|j:usize| #[trigger] lane(r,width,j) == (j != i && lane(word,width,j)),
{
    let result = native!("simd_remove");
    proof {
        let least = lowest(word,width);
        assert(least == i);
        let bit = (if width == 8 { 8*i+7 } else { i as int }) as u64;
        let z = u64_trailing_zeros(word) as u64;
        assert(bit == z);
        axiom_u64_trailing_zeros(word);
        assert(z < 64);
        assert(1 <= (1u64 << z)) by(bit_vector) requires z < 64;
        let lower = word & (((1u64 << z) - 1) as u64);
        if lower != 0 {
            axiom_u64_trailing_zeros(lower);
            let low = u64_trailing_zeros(lower) as u64;
            assert(selected(lower,low));
            assert(low < z && selected(word,low)) by(bit_vector)
                requires low < 64, z < 64, selected(lower,low),
                    lower == word & (((1u64 << z) - 1) as u64);
            assert(!selected(word,low));
        }
        assert(result == (word ^ (1u64 << bit))) by(bit_vector)
            requires result == (word & (word-1) as u64), bit < 64, selected(word,bit),
                (word & (((1u64 << bit) - 1) as u64)) == 0;
        assert(result < word) by(bit_vector)
            requires result == (word ^ (1u64 << bit)), bit < 64, selected(word,bit);
        assert(normalized(result,width)) by(bit_vector)
            requires result == (word & (word-1) as u64), normalized(word,width);
        assert forall|j:usize| #[trigger] lane(result,width,j) == (j != i && lane(word,width,j)) by {
            if j < width {
                assert(marked(result,width,j) == (j != i && marked(word,width,j))) by(bit_vector)
                    requires width == 8 || width == 16, i < width, j < width, bit < 64, selected(word,bit),
                        bit == (if width == 8 { 8*i+7 } else { i as int }) as u64, result == (word ^ (1u64 << bit));
            }
        }
    }
    result
}

pub(super) fn next(word:&mut u64, width:usize) -> (r:Option<usize>)
    requires normalized(*old(word),width), width == 8 || width == 16,
    ensures normalized(*final(word),width), match r {
        Some(i) => lane(*old(word),width,i) && *final(word) < *old(word)
            && (forall|j:usize| #[trigger] lane(*final(word),width,j) == (j != i && lane(*old(word),width,j)))
            && forall|j:usize| j < i ==> !#[trigger] marked(*old(word),width,j),
        None => *old(word) == 0 && *final(word) == *old(word) && forall|j:usize| !#[trigger] lane(*old(word),width,j),
    },
{ native!("simd_next") }

}
