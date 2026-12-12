//! Vacant coordinate chosen by the pinned allocated hashbrown probe.

use super::super::lanes as simd;
use super::super::provider::{Provider, Seed, field_hash};
use super::Key;
use std::collections::HashSet;
use vstd::{arithmetic::power2::pow2, bits::lemma_usize_low_bits_mask_is_mod, prelude::*};

#[path = "archive_hash_probe_math.rs"]
pub(super) mod walk;
use walk::{Probe, empty_lane, probe_pos};

verus! {

pub(in crate::archive_api::thin_api) trait Table: Provider {
    spec fn slots(&self, set:&HashSet<Key>) -> Map<usize,Key>;
    spec fn mask(&self, set:&HashSet<Key>) -> usize;
    spec fn lane_width(&self) -> usize;

    fn width(&self) -> (r:usize)
        ensures r == self.lane_width(), r == 8 || r == 16;

    type Block;
    spec fn new_slots(&self, block:&Self::Block) -> Map<usize,Key>;
    spec fn block_mask(&self, block:&Self::Block) -> usize;
    spec fn block_width(&self, block:&Self::Block) -> usize;
    spec fn control_bytes(&self, block:&Self::Block) -> Seq<u8>;
    spec fn pending(&self, block:&Self::Block) -> Option<usize>;
    spec fn deleted(&self, block:&Self::Block) -> Set<usize>;
    spec fn empty_room(&self, block:&Self::Block) -> usize;
    // The seed identifies the map whose hash made the control tags.
    spec fn block_seed(&self, block:&Self::Block) -> Seed;

    fn geometry(&self, block:&Self::Block) -> (r:(usize,usize,Ghost<(nat,nat)>))
        requires self.pending(block) is None,
        ensures r.0 == self.block_mask(block), r.1 == self.block_width(block), r.1 == 8 || r.1 == 16, r.2@.0 < usize::BITS, usize::BITS == 64,
            r.0 + 1 == pow2(r.2@.0), 2 * r.0 + r.1 <= usize::MAX,
            r.0 + 1 >= r.1 ==> r.0 + 1 == pow2(r.2@.1) * r.1,
            r.0 + 1 < r.1 ==> (r.1 as int) % (r.0 + 1) == 0,
            self.empty_room(block) <= r.0 + 1,
            forall|i:usize| #[trigger] self.new_slots(block).dom().contains(i) ==> i <= r.0;

    type Group: Copy;
    spec fn group_bytes(&self, group:&Self::Group) -> Seq<u8>;

    fn load_group(&self, block:&Self::Block, at:usize, width:usize) -> (r:Self::Group)
        requires width == self.block_width(block), width == 8 || width == 16,
            at as int + width <= self.control_bytes(block).len(),
        ensures self.group_bytes(&r) == self.control_bytes(block).subrange(at as int,at+width);

    fn compare_bytes(&self, group:Self::Group, tag:u8) -> (r:Self::Group)
        ensures self.group_bytes(&r).len() == self.group_bytes(&group).len(),
            forall|i:int| 0 <= i < self.group_bytes(&group).len() ==>
                #[trigger] self.group_bytes(&r)[i] == (if self.group_bytes(&group)[i] == tag {255u8} else {0u8});

    fn neon_sign(&self, group:Self::Group, negative:bool) -> (r:Self::Group)
        requires self.group_bytes(&group).len() == 8,
        ensures self.group_bytes(&r).len() == 8,
            forall|i:int| 0 <= i < 8 ==> #[trigger] self.group_bytes(&r)[i] ==
                (if simd::high(self.group_bytes(&group)[i]) == negative {255u8} else {0u8});

    fn neon_pack(&self, compared:Self::Group, at:usize) -> (r:u64)
        requires self.group_bytes(&compared).len() == 8, at == 0,
        ensures forall|b:u64| b < 64 ==> #[trigger] simd::selected(r,b) ==
            simd::selected(self.group_bytes(&compared)[b as int / 8] as u64,b % 8);

    fn sse_pack(&self, compared:Self::Group) -> (r:i32)
        requires self.group_bytes(&compared).len() == 16,
        ensures 0 <= r <= u16::MAX,
            forall|i:usize| i < 16 ==> #[trigger] simd::marked(r as u16 as u64,16,i)
                == simd::high(self.group_bytes(&compared)[i as int]);

    fn read_key(&self, block:&Self::Block, index:usize) -> (r:Key)
        requires self.pending(block) is None, self.new_slots(block).dom().contains(index),
        ensures r == self.new_slots(block)[index];

    fn raw_eq(&self, left:&Key, right:&Key) -> (r:bool)
        ensures r == (left@ == right@);

    fn byte(&self, block:&Self::Block, at:usize) -> (r:u8)
        requires at < self.control_bytes(block).len(),
        ensures r == self.control_bytes(block)[at as int];
}

pub(super) proof fn control_byte<T:Table>(io:&T, block:&T::Block, count:usize, width:usize, at:usize, i:usize)
    requires io.control_bytes(block) == super::block_controls(io,block),
        count == io.block_mask(block)+1, width == io.block_width(block), at < count, i < width,
    ensures ({
        let ctrl = io.control_bytes(block)[at+i];
        let empty = empty_lane(count,width,at,i,io.new_slots(block).dom());
        &&& simd::high(ctrl) == empty
        &&& (ctrl == 255) == empty
        &&& if let Some(j) = walk::control_lane(count,width,at,i) {
            io.new_slots(block).dom().contains(j) ==>
                ctrl == tag_of(field_hash(io,io.block_seed(block),io.new_slots(block)[j]))
        } else { true }
    }),
{
    let pos = at as int + i;
    if count >= width {
        if pos < count {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(pos,count as int,0,pos);
        } else {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(pos,count as int,1,pos-count);
        }
    }
    let physical = super::control::physical_bucket(count as int,width as int,pos);
    let coordinate = match physical { Some(j) => Some(j as usize), None => None };
    assert(coordinate == walk::control_lane(count,width,at,i));
    if let Some(j) = coordinate {
        if io.new_slots(block).dom().contains(j) {
            let hash = field_hash(io,io.block_seed(block),io.new_slots(block)[j]);
            assert(((hash >> 57) as u8) < 128 && !simd::high((hash >> 57) as u8)) by(bit_vector);
        }
    }
    assert(simd::high(255u8)) by(bit_vector);
}

pub(super) fn matching_tags<T:Table>(io:&T, block:&T::Block, group:T::Group, at:usize, count:usize, width:usize, tag:u8) -> (r:u64)
    requires loaded(io,block,group,at,count,width), tag < 128,
    ensures simd::normalized(r,width),
        forall|i:usize| #[trigger] simd::lane(r,width,i) == (i < width &&
            (walk::control_lane(count,width,at,i) matches Some(j) && io.new_slots(block).dom().contains(j)
                && tag == tag_of(field_hash(io,io.block_seed(block),io.new_slots(block)[j])))),
{
    let raw = simd::into_iter(simd::match_tag(io,group,width,tag),width);
    assert forall|i:usize| #[trigger] simd::lane(raw,width,i) == (i < width &&
        (walk::control_lane(count,width,at,i) matches Some(j) && io.new_slots(block).dom().contains(j)
            && tag == tag_of(field_hash(io,io.block_seed(block),io.new_slots(block)[j])))) by {
        if i < width {
            assert(io.group_bytes(&group)[i as int] == io.control_bytes(block)[at+i]);
            control_byte(io,block,count,width,at,i);
        }
    }
    raw
}

pub(super) open spec fn loaded<T:Table>(io:&T, block:&T::Block, group:T::Group, at:usize, count:usize, width:usize) -> bool {
    &&& count == io.block_mask(block)+1 && width == io.block_width(block)
    &&& at < count && (width == 8 || width == 16)
    &&& io.control_bytes(block) == super::block_controls(io,block)
    &&& io.group_bytes(&group) == io.control_bytes(block).subrange(at as int,at+width)
}

// No deleted controls can occur on the insert-only path. The pinned EMPTY
// equality and sign test therefore select the same positions in this load.
fn vacancies<T:Table>(io:&T, block:&T::Block, group:T::Group, at:usize, count:usize, width:usize, exact:bool) -> (word:u64)
    requires loaded(io,block,group,at,count,width),
    ensures simd::packed(word,width), forall|i:usize| i < width ==>
        #[trigger] empty_lane(count,width,at,i,io.new_slots(block).dom()) == simd::lane(word,width,i),
{
    let word = if exact { native!("simd_empty") } else { simd::special(io,group,width) };
    assert forall|i:usize| i < width implies
        #[trigger] empty_lane(count,width,at,i,io.new_slots(block).dom()) == simd::lane(word,width,i) by {
        assert(io.group_bytes(&group)[i as int] == io.control_bytes(block)[at+i]);
        control_byte(io,block,count,width,at,i);
    }
    word
}

fn first_vacant_lane<T:Table>(io:&T, block:&T::Block, group:T::Group, at:usize, count:usize, width:usize) -> (r:Option<usize>)
    requires loaded(io,block,group,at,count,width),
    ensures match r {
        Some(i) => i < width && empty_lane(count,width,at,i,io.new_slots(block).dom())
            && forall|j:usize| j < i ==> !(#[trigger] empty_lane(count,width,at,j,io.new_slots(block).dom())),
        None => forall|i:usize| i < width ==> !(#[trigger] empty_lane(count,width,at,i,io.new_slots(block).dom())),
    },
{
    simd::first(vacancies(io,block,group,at,count,width,false),width)
}

pub(super) fn has_empty<T:Table>(io:&T, block:&T::Block, group:T::Group, at:usize, count:usize, width:usize) -> (r:bool)
    requires loaded(io,block,group,at,count,width),
    ensures r <==> (exists|i:usize| i < width && #[trigger] empty_lane(count,width,at,i,io.new_slots(block).dom())),
{
    let word = vacancies(io,block,group,at,count,width,true);
    let any = simd::any(word,width);
    proof {
        if any {
            let lane = choose|i:usize| #[trigger] simd::lane(word,width,i);
            assert(empty_lane(count,width,at,lane,io.new_slots(block).dom()));
        }
    }
    any
}

fn full<T:Table>(io:&T, block:&T::Block, index:usize, count:usize, width:usize) -> (r:bool)
    requires count == io.block_mask(block)+1, width == io.block_width(block),
        index < count, 0 < width, io.control_bytes(block) == super::block_controls(io,block),
    ensures r == io.new_slots(block).dom().contains(index),
{
    proof {
        control_byte(io,block,count,width,index,0);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(index as int,count as int,0,index as int);
    }
    native!("simd_full_byte")
}

pub open spec fn tag_of(hash:u64) -> u8 { (hash >> 57) as u8 }

pub open spec fn origin(count:usize, hash:u64) -> int {
    ((hash as usize) as int) % (count as int)
}

pub open spec fn group(count:usize, width:usize, hash:u64, step:int) -> usize {
    probe_pos(origin(count,hash),step,width as int,count as int) as usize
}

pub open spec fn full_prefix(count:usize, width:usize, used:Set<usize>, hash:u64, stop:int) -> bool {
    forall|step:int,lane:usize| 0 <= step < stop && lane < width ==>
        !#[trigger] empty_lane(count,width,group(count,width,hash,step),lane,used)
}

pub open spec fn reaches(count:usize, width:usize, used:Set<usize>, hash:u64, index:usize) -> bool {
    exists|step:int,lane:usize| 0 <= step < (if count < width { 1int } else { count as int / (width as int) })
        && lane < width && #[trigger] walk::control_lane(count,width,group(count,width,hash,step),lane) == Some(index)
        && full_prefix(count,width,used,hash,step)
}

pub(super) proof fn short_reaches(count:usize, width:usize, used:Set<usize>, hash:u64, index:usize)
    requires 0 < count < width, index < count,
    ensures reaches(count,width,used,hash,index),
{
    let start = origin(count,hash);
    let lane = walk::short_table_lane(width,count,group(count,width,hash,0),index);
    assert(walk::control_lane(count,width,group(count,width,hash,0),lane) == Some(index));
    assert(full_prefix(count,width,used,hash,0));
}

pub proof fn reaches_after_insert(count:usize, width:usize, used:Set<usize>, hash:u64,
    index:usize, append:usize)
    requires reaches(count,width,used,hash,index),
    ensures reaches(count,width,used.insert(append),hash,index),
{
    let (step,lane) = choose|step:int,lane:usize|
        0 <= step < (if count < width { 1int } else { count as int / (width as int) })
        && lane < width && #[trigger] walk::control_lane(count,width,group(count,width,hash,step),lane) == Some(index)
        && full_prefix(count,width,used,hash,step);
    assert(full_prefix(count,width,used.insert(append),hash,step)) by {
        assert forall|previous:int,bit:usize| 0 <= previous < step && bit < width implies
            !#[trigger] empty_lane(count,width,group(count,width,hash,previous),bit,used.insert(append)) by {
            assert(!empty_lane(count,width,group(count,width,hash,previous),bit,used));
        }
    }
}

pub(super) proof fn free_bucket(used:Set<usize>, count:usize) -> (i:usize)
    requires used.len() < count, forall|j:usize| #[trigger] used.contains(j) ==> j < count,
    ensures i < count, !used.contains(i),
    decreases count,
{
    let top = (count - 1) as usize;
    if used.contains(top) {
        vstd::set::lemma_set_remove_len(used,top);
        let smaller = used.remove(top);
        assert forall|j:usize| #[trigger] smaller.contains(j) implies j < top by {}
        let earlier = free_bucket(smaller,top);
        assert(earlier != top);
        earlier
    } else { top }
}

pub(super) fn index_in_group<T:Table>(io:&T, block:&T::Block, group:T::Group, at:usize, probe:&Probe, bucket_mask:usize,
    width:usize, Ghost(level):Ghost<nat>, witness:Ghost<Option<usize>>) -> (r:Option<usize>)
    requires level < usize::BITS, bucket_mask + 1 == pow2(level),
        loaded(io,block,group,at,(bucket_mask+1) as usize,width),
        bucket_mask == io.block_mask(block), width == io.block_width(block), io.pending(block) is None,
        width == 8 || width == 16, 2 * bucket_mask + width <= usize::MAX,
        at == probe.pos, probe.pos <= bucket_mask, witness@ matches Some(i) ==> i < width &&
            empty_lane((bucket_mask+1) as usize,width,probe.pos,i,io.new_slots(block).dom()),
    ensures r is None ==> witness@ is None,
        r is None ==> forall|lane:usize| lane < width ==>
            !#[trigger] empty_lane((bucket_mask+1) as usize,width,at,lane,io.new_slots(block).dom()),
        r is Some ==> (exists|lane:usize| lane < width &&
            #[trigger] empty_lane((bucket_mask+1) as usize,width,at,lane,io.new_slots(block).dom())),
        r matches Some(i) ==> i <= bucket_mask &&
            (bucket_mask+1 >= width ==> !io.new_slots(block).dom().contains(i) &&
                exists|lane:usize| lane < width && #[trigger] walk::control_lane((bucket_mask+1) as usize,width,at,lane) == Some(i)),
{ native!("probe_index") }

pub(super) fn fix_insert_index<T:Table>(io:&T, block:&T::Block, mut index:usize, count:usize,
    width:usize, Ghost(free):Ghost<usize>) -> (r:usize)
    requires index < count, width == 8 || width == 16, free < count,
        io.control_bytes(block) == super::block_controls(io,block),
        count == io.block_mask(block) + 1, width == io.block_width(block), io.pending(block) is None,
        !io.new_slots(block).dom().contains(free),
        count >= width ==> !io.new_slots(block).dom().contains(index),
    ensures r < count, !io.new_slots(block).dom().contains(r), count >= width ==> r == index,
{ native!("probe_fix") }

pub(super) proof fn placed_index(count:usize, width:usize, used:Set<usize>, hash:u64, step:int,
    level:nat, index:usize, chosen:usize)
    requires 0 < count, 0 < width, 0 <= step < (if count < width { 1int } else { pow2(level) as int }),
        chosen < count, full_prefix(count,width,used,hash,step),
        count >= width ==> count == pow2(level)*width && chosen == index &&
            exists|lane:usize| lane < width && #[trigger] walk::control_lane(count,width,group(count,width,hash,step),lane) == Some(index),
    ensures reaches(count,width,used,hash,chosen),
{
    if count < width {
        short_reaches(count,width,used,hash,chosen);
    } else {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(count as int,width as int,pow2(level) as int,0);
    }
}

pub(super) fn find_insert_index<T:Table>(io:&T, block:&T::Block, hash:u64) -> (r:usize)
    requires io.pending(block) is None, io.new_slots(block).dom().len() < io.empty_room(block),
        io.control_bytes(block) == super::block_controls(io,block),
    ensures r <= io.block_mask(block), !io.new_slots(block).dom().contains(r),
        reaches((io.block_mask(block)+1) as usize,io.block_width(block),io.new_slots(block).dom(),hash,r),
{
    let (bucket_mask,width,geometry) = io.geometry(block);
    let ghost (level,groups) = geometry@;
    let count = bucket_mask + 1;
    let ghost free = free_bucket(io.new_slots(block).dom(),count);
    native!("probe_find")
}

}
