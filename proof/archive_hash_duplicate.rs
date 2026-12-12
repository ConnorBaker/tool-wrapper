//! Distinguish full physical keys in the pinned hashbrown probe.

use super::super::lanes as simd;
use super::super::provider::field_hash;
use super::lookup::{self, group, origin, walk};
use super::{Key, Table, placed};
use vstd::{arithmetic::power2::pow2, prelude::*};
use walk::{Probe, control_lane, empty_lane, probe_pos};

verus! {

struct Tag(u8);

pub(in crate::archive_api::thin_api::keys) fn tag(hash:u64) -> (r:u8)
    requires usize::BITS == 64,
    ensures r == lookup::tag_of(hash), r < 128,
{
    let result = native!("duplicate_tag");
    proof {
        assert(hash >> 57 < 128) by(bit_vector);
        assert(((hash >> 57) & 0x7f) == hash >> 57) by(bit_vector);
    }
    result.0
}

fn equal_key<T:Table>(io:&T, block:&T::Block, index:usize, key:&Key) -> (r:bool)
    requires io.pending(block) is None, io.new_slots(block).dom().contains(index),
    ensures r == (io.new_slots(block)[index] == *key),
{
    let found = io.read_key(block,index);
    let matched = native!("duplicate_eq");
    proof { if matched { assert(found@ =~= key@); assert(found =~= *key); } }
    matched
}

fn bucket_index(probe:&Probe, bit:usize, bucket_mask:usize, width:usize,
    Ghost(level):Ghost<nat>, Ghost(physical):Ghost<usize>) -> (r:usize)
    requires bucket_mask + 1 == pow2(level), level < usize::BITS,
        2 * bucket_mask + width <= usize::MAX, probe.pos <= bucket_mask, bit < width,
        (bucket_mask + 1 < width ==> (width as int) % (bucket_mask+1) == 0),
        control_lane((bucket_mask+1) as usize,width,probe.pos,bit) == Some(physical),
    ensures r == physical,
{
    let index = native!("duplicate_index");
    proof {
        let count = bucket_mask+1;
        let at = probe.pos+bit;
        vstd::bits::lemma_low_bits_mask_values();
        vstd::bits::lemma_usize_low_bits_mask_is_mod(at as usize,level);
        if count < width {
            if at < count {
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(at,count,0,at);
            } else {
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(width as int,count);
                let quotient = (width as int)/count;
                assert(0 <= at-width < count);
                assert((width as int) % count == 0);
                assert(width as int == count * quotient);
                assert(count * quotient == quotient * count) by(nonlinear_arith);
                assert(at == quotient * count + (at-width));
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(at,count,quotient,at-width);
            }
        }
    }
    index
}

fn in_group<T:Table>(io:&T, block:&T::Block, key:&Key, tag_hash:u8, group:T::Group, at:usize, probe:&Probe,
    bucket_mask:usize, width:usize, Ghost(level):Ghost<nat>, Ghost(want):Ghost<Option<(usize,usize)>>)
    -> (r:Option<usize>)
    requires io.pending(block) is None, lookup::loaded(io,block,group,at,(bucket_mask+1) as usize,width),
        bucket_mask == io.block_mask(block), width == io.block_width(block),
        at == probe.pos <= bucket_mask, width == 8 || width == 16, 2 * bucket_mask + width <= usize::MAX,
        tag_hash == lookup::tag_of(field_hash(io,io.block_seed(block),*key)), tag_hash < 128,
        bucket_mask + 1 == pow2(level), level < usize::BITS,
        (bucket_mask + 1 < width ==> (width as int) % (bucket_mask+1) == 0),
        want matches Some((bit,index)) ==> bit < width && control_lane((bucket_mask+1) as usize,width,at,bit) == Some(index)
            && io.new_slots(block).dom().contains(index) && io.new_slots(block)[index] == *key,
    ensures r matches Some(index) ==> io.new_slots(block).dom().contains(index) && io.new_slots(block)[index] == *key,
        r is None ==> want is None,
{ native!("duplicate_group") }

proof fn actual_key<T:Table>(io:&T, block:&T::Block, count:usize, width:usize, key:Key)
    -> (w:Option<(int,usize,usize)>)
    requires placed(count,width,io.new_slots(block),|k:Key| field_hash(io,io.block_seed(block),k)),
    ensures match w {
        Some((step,bit,index)) =>
            0 <= step < (if count < width { 1int } else { count as int / (width as int) }) && bit < width
            && control_lane(count,width,group(count,width,field_hash(io,io.block_seed(block),key),step),bit) == Some(index)
            && lookup::full_prefix(count,width,io.new_slots(block).dom(),field_hash(io,io.block_seed(block),key),step)
            && io.new_slots(block).dom().contains(index) && io.new_slots(block)[index] == key,
        None => !super::keys(io.new_slots(block)).contains(key),
    },
{
    let slots = io.new_slots(block);
    let hash = field_hash(io,io.block_seed(block),key);
    if super::keys(slots).contains(key) {
        let index = choose|i:usize| #[trigger] slots.dom().contains(i) && slots[i] == key;
        assert(lookup::reaches(count,width,slots.dom(),hash,index));
        let (step,bit) = choose|step:int,bit:usize|
            0 <= step < (if count < width { 1int } else { count as int / (width as int) }) && bit < width
            && #[trigger] control_lane(count,width,group(count,width,hash,step),bit) == Some(index)
            && lookup::full_prefix(count,width,slots.dom(),hash,step);
        Some((step,bit,index))
    } else { None }
}

pub(in crate::archive_api::thin_api::keys) fn find<T:Table>(io:&T, block:&T::Block, key:Key, hash:u64)
    -> (r:Result<usize,usize>)
    requires io.pending(block) is None, io.control_bytes(block) == super::block_controls(io,block),
        io.deleted(block).is_empty(), io.new_slots(block).dom().len() < io.empty_room(block),
        hash == field_hash(io,io.block_seed(block),key),
        placed((io.block_mask(block)+1) as usize,io.block_width(block),io.new_slots(block),|k:Key| field_hash(io,io.block_seed(block),k)),
    ensures usize::BITS == 64, match r {
        Ok(i) => io.new_slots(block).dom().contains(i) && io.new_slots(block)[i] == key,
        Err(i) => !super::keys(io.new_slots(block)).contains(key) && i <= io.block_mask(block)
            && !io.new_slots(block).dom().contains(i)
            && lookup::reaches((io.block_mask(block)+1) as usize,io.block_width(block), io.new_slots(block).dom(),hash,i),
    },
{
    let (bucket_mask,width,geometry) = io.geometry(block);
    let ghost (level,groups) = geometry@;
    let count = bucket_mask + 1;
    let ghost used = io.new_slots(block).dom();
    let ghost free = lookup::free_bucket(used,count);
    let ghost target = actual_key(io,block,count,width,key);
    native!("duplicate_find")
}

}
