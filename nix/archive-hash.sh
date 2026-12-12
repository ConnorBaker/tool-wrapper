set -eu
cd "$1"
out=$2
sha256sum --check --strict <<'HASHES'
16ed8c7dc84c338b71350e0c5b9b01948aad0c0a44a5d4969a3822756893c1f2  std/src/collections/hash/set.rs
1c4722af99116914c3b164e253668e951515cbf4ef38e3c6fb77d1edc8f0ec63  std/src/collections/hash/map.rs
71485eb08e622a7aeb1978817233f0e9c75f4daec87d2d6fa6eba6e0aaf80f2f  vendor/hashbrown-0.17.1/src/set.rs
b79497ce537ffc5ed4f8f3399434b9216c01e7927fdc434fee190e9e9ce2abb0  vendor/hashbrown-0.17.1/src/map.rs
0c8ad353ba95817e72b0a8fea48fa2599099ea3def374f254ab6402a9c468d22  vendor/hashbrown-0.17.1/src/raw.rs
41822cb262712d9657e6d600b1eda8b6203fabf051e9a468440c34312a6f6ccc  alloc/src/io/error.rs
HASHES
grep -Fxq '        Self::new(ErrorKind::Other, error)' alloc/src/io/error.rs

brown=vendor/hashbrown-0.17.1/src
body() {
  printf '{\n'
  sed -n "$1" "$2" | sed '/^[[:space:]]*\/\//d'
  printf '}\n'
}

body '614p' std/src/collections/hash/set.rs |
  sed 's/self.base.try_reserve(/set_reserve(buckets, data, refusal, /' > "$out/std_set_reserve.rs"
body '3081,3088p' std/src/collections/hash/map.rs |
  sed 's/hashbrown::TryReserveError::/Failure::/g;s/TryReserveErrorKind::/Failure::/g;s/, non_exhaustive: ()//;s/\.into()//' > "$out/std_reserve_error.rs"
body '661p' "$brown/set.rs" |
  sed 's/self.map.try_reserve(/map_reserve(buckets, data, refusal, /' > "$out/brown_set_reserve.rs"
body '1132,1133p' "$brown/map.rs" |
  sed 'N;s/self.table\n.*\.try_reserve(additional, make_hasher::<_, V, S>(\&self.hash_builder))/raw_reserve(buckets, data, refusal, additional, buckets.builder(data))/;P;D' > "$out/brown_map_reserve.rs"
body '929,935p' "$brown/raw.rs" |
  sed 's/self.table.growth_left/room/;s/unsafe { self.reserve_rehash(additional, hasher, Fallibility::Fallible) }/reserve_rehash(buckets, data, refusal, additional, items, room, bucket_mask, builder)/' > "$out/raw_reserve.rs"
body '183,190p' "$brown/raw.rs" > "$out/bucket_capacity.rs"
body '2752,2792p' "$brown/raw.rs" |
  sed 's/self.items/items/;s/fallibility.capacity_overflow()/Failure::CapacityOverflow/;s/self.bucket_mask/bucket_mask/;
    s/unsafe {/\{/;s/self.rehash_in_place(hasher, layout.size, drop)/insert_only_rehash(buckets,data)/;
    s/self.resize_inner(/transfer::resize(buckets, data, refusal,/;
    /^[[:space:]]*alloc,$/d; s/^\([[:space:]]*usize::max.*\),$/\1, builder/;
    /^[[:space:]]*hasher,$/d; /^[[:space:]]*fallibility,$/d; /^[[:space:]]*layout,$/d' > "$out/raw_rehash.rs"

# The insert wrapper and map use the RawTable lookup that reserves first.
grep -Fxq '        self.base.insert(value)' std/src/collections/hash/set.rs
grep -Fxq '        self.map.insert(value, ()).is_none()' "$brown/set.rs"
grep -Fxq '            .find_or_find_insert_index(hash, equivalent, hasher)' "$brown/map.rs"
{
  printf '{\n'
  sed -n '1126p' "$brown/raw.rs" | sed 's/self.reserve(\([^,]*\), hasher)/let additional = \1/'
  sed -n '910p' "$brown/raw.rs" | sed 's/unlikely(\(.*\))/\1/;s/self.table.growth_left/room/'
  printf 'true } else { false } }\n'
} > "$out/insert_reserve.rs"

# Keep the typed source and destination, the successful counter writes, and
# the ownership exchange. Iteration is lowered from for to a verified next.
{
  printf 'verus_exec_expr!({\n'
  sed -n '2898p' "$brown/raw.rs" |
    sed 's/let mut new_table = self.prepare_resize(alloc, layout, \(.*\), fallibility)/let allocation = buckets.allocate(data, \1);\n        proof { *refusal = Ghost(allocation.err()); }\n        let mut new_table = allocation/'
  sed -n '2904p' "$brown/raw.rs" |
    sed 's/for full_byte_index in self.full_buckets_indices() {/let mut walk = cursor::start(buckets, data, items);/'
  cat <<'LAW'
    let ghost before = cursor::left(buckets,data,&walk);
    let ghost capacity_before = new_table.growth_left;
    proof {
        assert(original.remove_keys(original.dom()) =~= Map::<usize,Key>::empty());
        assert(buckets.new_slots(&new_table.block).dom().len() == 0);
    }
    loop
        invariant
            *data == *old(data), before == original.dom(), original == buckets.slots(data),
            items == before.len(), items <= capacity <= capacity_before, size == 16,
            keys(original) == old(data)@,
            new_table.growth_left == capacity_before, new_table.items == 0,
            new_table.growth_left == buckets.empty_room(&new_table.block),
            buckets.block_width(&new_table.block) == buckets.lane_width(),
            block_placed(buckets,&new_table.block), buckets.block_seed(&new_table.block) == builder,
            buckets.control_bytes(&new_table.block) == block_controls(buckets,&new_table.block),
            buckets.deleted(&new_table.block).is_empty(),
            capacity_before == max_keys(buckets.block_mask(&new_table.block)),
            cursor::ready(buckets,data,&walk),
            forall|i:usize| #[trigger] original.dom().contains(i) ==> i <= buckets.mask(data),
            cursor::left(buckets,data,&walk).subset_of(before),
            buckets.pending(&new_table.block) is None, buckets.separate(data,&new_table.block),
            keys(buckets.new_slots(&new_table.block)) == copied(original,cursor::left(buckets,data,&walk)),
            buckets.new_slots(&new_table.block).dom().len() + cursor::left(buckets,data,&walk).len() == items,
        ensures
            *data == *old(data), buckets.pending(&new_table.block) is None, buckets.separate(data,&new_table.block),
            buckets.new_slots(&new_table.block).dom().len() == items,
            items <= capacity <= new_table.growth_left,
            new_table.growth_left == buckets.empty_room(&new_table.block),
            buckets.block_width(&new_table.block) == buckets.lane_width(),
            block_placed(buckets,&new_table.block), buckets.block_seed(&new_table.block) == builder,
            buckets.control_bytes(&new_table.block) == block_controls(buckets,&new_table.block),
            buckets.deleted(&new_table.block).is_empty(),
            capacity_before == max_keys(buckets.block_mask(&new_table.block)),
            new_table.growth_left == capacity_before,
            keys(buckets.new_slots(&new_table.block)) == old(data)@,
        decreases cursor::left(buckets,data,&walk).len(),
    {
        let ghost left = cursor::left(buckets,data,&walk);
        let ghost written = buckets.new_slots(&new_table.block);
        let ghost mask = buckets.block_mask(&new_table.block);
        let ghost width = buckets.block_width(&new_table.block);
        let Some(full_byte_index) = cursor::next(buckets,data,&mut walk) else {
            proof {
                assert(cursor::left(buckets,data,&walk) =~= Set::empty());
                assert(original.remove_keys(cursor::left(buckets,data,&walk)) =~= original);
            }
            break;
        };
        proof {
            broadcast use vstd::set::lemma_set_remove_len;
            assert(cursor::left(buckets,data,&walk).len() + 1 == left.len());
            assert(original.dom().contains(full_byte_index));
        }
LAW
  sed -n '2906p;2919p;2935,2939p' "$brown/raw.rs" |
    sed 's/hasher(self, \(.*\))/rehash_key(buckets,data,\1,builder)/;
         s/let (new_index, _) = new_table.prepare_insert_index(\(.*\))/let new_index = prepare_slot(buckets, data, \&mut new_table.block, \1)/;
         s/ptr::copy_nonoverlapping(/buckets.copy_key(/
         s/self.bucket_ptr(\(.*\), layout.size)/data, \1, \&mut new_table.block/
         s/new_table.bucket_ptr(\(.*\), layout.size)/\1/
         s/layout.size/size/'
  cat <<'LAW'
        proof {
            broadcast use vstd::set::lemma_set_insert_len;
            moved_key(written,new_index,original[full_byte_index]);
            control::inserted((mask+1) as usize,width,written,|key:Key| field_hash(buckets,builder,key),
                new_index,original[full_byte_index]);
            preserve_placement((mask+1) as usize,width,written,|key:Key| field_hash(buckets,builder,key),
                new_index,original[full_byte_index]);
            clear_one(original,left,full_byte_index);
            assert(buckets.new_slots(&new_table.block).dom() =~= written.dom().insert(new_index));
        }
    }
LAW
  sed -n '2945,2946p;2954,2956p' "$brown/raw.rs" |
    sed 's/self.items/items/g;s/mem::swap(self, \&mut new_table)/buckets.publish(data, new_table)/'
  printf '})\n'
} > "$out/resize_buckets.rs"

# The occupied iterator's two coordinates track the aligned control load and
# its bucket index. Its full lanes use the shared native mask iterator.
{
  printf '{\n'
  sed -n '2829p;2831p;2834,2840p' "$brown/raw.rs" |
    sed 's/NonNull::new_unchecked(self.ctrl(\([0-9]*\)).cast::<u8>())/\1/;s/FullBucketsIndices {/Cursor {/;s/current_group: Group::load_aligned(ctrl.as_ptr().cast())/current_group: aligned(io,set,ctrl,width),/
         /\.match_full()/d; /\.into_iter()/d; s/^ *ctrl,$/                ctrl, width,/;s/items: self.items,/items,/'
  printf '}\n'
} > "$out/full_cursor_init.rs"

{
  printf 'verus_exec_expr!({\n'
  sed -n '3940p' "$brown/raw.rs" | sed 's/loop {/loop/'
  cat <<'LAW'
        invariant
            valid(io,set,c), c.items == old(c).items,
            left(io,set,c) == left(io,set,old(c)), c.items > 0,
            c.items == left(io,set,c).len(),
            forall|i:usize| #[trigger] io.slots(set).dom().contains(i) ==> i <= io.mask(set),
        decreases io.mask(set) as int - c.group_first_index,
    {
        let ghost before = *c;
LAW
  sed -n '3941p' "$brown/raw.rs" | sed 's/self.current_group.next()/simd::next(\&mut c.current_group,c.width)/'
  cat <<'LAW'
            proof {
                assert(simd::lane(before.current_group,c.width,index));
                assert(left(io,set,&before).contains((before.group_first_index+index) as usize));
                assert(left(io,set,c) =~= left(io,set,&before).remove((before.group_first_index+index) as usize));
            }
LAW
  sed -n '3944,3945p' "$brown/raw.rs" | sed 's/self.group_first_index/c.group_first_index/'
  cat <<'LAW'
        proof {
            let remaining = left(io,set,&before);
            assert(remaining.len() > 0);
            assert(exists|i:usize| #[trigger] remaining.contains(i)) by {
                if !(exists|i:usize| #[trigger] remaining.contains(i)) {
                    assert(remaining =~= Set::empty());
                }
            }
            let i = choose|i:usize| #[trigger] remaining.contains(i);
            assert(io.slots(set).dom().contains(i));
            assert(i >= before.group_first_index);
            assert(!simd::lane(before.current_group,before.width,(i-before.group_first_index) as usize));
            assert(before.group_first_index + before.width <= i <= io.mask(set));
            vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(1, before.group_first_index as int, before.width as int);
        }
LAW
  sed -n '3969p;3974,3977p' "$brown/raw.rs" |
    sed 's/self.ctrl = NonNull::new_unchecked(self.ctrl.as_ptr().add(Group::WIDTH));/c.ctrl += c.width;/
         s/self.current_group = Group::load_aligned(self.ctrl.as_ptr().cast())/c.current_group = aligned(io,set,c.ctrl,c.width);/
         /\.match_full()/d; /\.into_iter()/d;
         s/self.group_first_index += Group::WIDTH/c.group_first_index += c.width/'
  cat <<'LAW'
        assert(left(io,set,c) =~= left(io,set,&before)) by {
            assert forall|at:usize| #[trigger] left(io,set,c).contains(at) <==>
                left(io,set,&before).contains(at) by {
                if io.slots(set).dom().contains(at) && c.group_first_index <= at < c.group_first_index + c.width {
                    assert(simd::lane(c.current_group,c.width,(at-c.group_first_index) as usize));
                }
            }
        }
    }
})
LAW
} > "$out/full_cursor_nonempty.rs"

body '3992,3994p;3999,4004p' "$brown/raw.rs" |
  sed 's/self.items/c.items/;s/unsafe { self.next_impl() }/next_nonempty(io,set,c)/; /debug_assert!/d' > "$out/full_cursor_next.rs"

body '89,91p' "$brown/raw.rs" |
  sed 's/self\./probe./g; s/Group::WIDTH/width/g' > "$out/probe_move.rs"
hash_word=$(sed -n '62s/^ *//p' "$brown/raw.rs")
body '2449,2454p' "$brown/raw.rs" |
  sed "s/ProbeSeq/Probe/;s/h1(hash)/($hash_word)/;s/self.bucket_mask/bucket_mask/" > "$out/probe_start.rs"

{
  printf 'verus_exec_expr!({\n'
  sed -n '1749p;1751p' "$brown/raw.rs" |
    sed 's/group.match_empty_or_deleted().lowest_set_bit()/first_vacant_lane(io,block,group,at,bucket_mask+1,width)/;
         s/likely(\(.*\))/\1/'
  cat <<'LAW'
        let lane = bit.unwrap();
        proof {
            vstd::bits::lemma_low_bits_mask_values();
            lemma_usize_low_bits_mask_is_mod((probe.pos+lane) as usize,level);
        }
LAW
  sed -n '1754,1757p' "$brown/raw.rs" |
    sed 's/probe_seq.pos/probe.pos/;s/bit.unwrap()/lane/;s/self.bucket_mask/bucket_mask/'
  printf '})\n'
} > "$out/probe_index.rs"

{
  printf 'verus_exec_expr!({\n'
  sed -n '1711p;1730,1737p' "$brown/raw.rs" |
    sed 's/unlikely(unsafe { self.is_bucket_full(index) })/full(io,block,index,count,width)/;
         s/index = unsafe {/index = {/;
         s/Group::load_aligned(self.ctrl(\([0-9]*\)))/let group = simd::load(io,block,\1,width,true);\n                    let first = first_vacant_lane(io,block,group,\1,count,width);/
         /\.match_empty_or_deleted()/d; /\.lowest_set_bit()/d;
         s/\.unwrap_unchecked()/assert(empty_lane(count,width,0,free,io.new_slots(block).dom()));\n                    let lane = first.unwrap();\n                    proof { walk::short_aligned_first_empty(width,count,io.new_slots(block).dom(),free,lane); }\n                    lane/'
  printf '})\n'
} > "$out/probe_fix.rs"

{
  printf 'verus_exec_expr!({\n'
  sed -n '1952p' "$brown/raw.rs" |
    sed 's/self.probe_seq(hash)/walk::start_probe(hash,bucket_mask,Ghost(level),Ghost(width as int))/'
  cat <<'LAW'
    let ghost home = probe_seq.pos;
    let ghost stop = walk::visit_vacancy(groups,count,width,home,free);
    let ghost mut step = 0int;
LAW
  sed -n '1953p' "$brown/raw.rs" | sed 's/loop {/loop/'
  cat <<'LAW'
        invariant
            0 <= step <= stop.0, stop.1 < width,
            probe_seq.pos == probe_pos(home as int,step,width as int,count as int), probe_seq.pos <= bucket_mask,
            probe_seq.stride == step * width, probe_seq.stride <= bucket_mask,
            home < count, home == origin(count,hash), free < count, !io.new_slots(block).dom().contains(free),
            count == bucket_mask + 1 == pow2(level), level < usize::BITS,
            bucket_mask == io.block_mask(block), width == io.block_width(block), io.pending(block) is None,
            width == 8 || width == 16, 2 * bucket_mask + width <= usize::MAX,
            stop.0 < (if count < width { 1int } else { pow2(groups) as int }),
            count >= width ==> count == pow2(groups) * width,
            io.control_bytes(block) == super::block_controls(io,block),
            full_prefix(count,width,io.new_slots(block).dom(),hash,step),
            walk::control_lane(count,width,probe_pos(home as int,stop.0,width as int,count as int) as usize,stop.1)
                == Some(free),
        decreases stop.0-step,
    {
        let ghost witness = if step == stop.0 { Some(stop.1) } else { None };
LAW
  sed -n '1969p;1971,1972p;1978p;1980,1982p' "$brown/raw.rs" |
    sed 's/unsafe { Group::load(self.ctrl(\(.*\))) }/simd::load(io,block,\1,width,false)/;
         s/self.find_insert_index_in_group(\&group, \&probe_seq)/index_in_group(io,block,group,probe_seq.pos,\&probe_seq,bucket_mask,width,Ghost(level),Ghost(witness))/;
         s/likely(\(.*\))/\1/;
         s/return self.fix_insert_index(index.unwrap_unchecked());/let chosen = fix_insert_index(io,block,index.unwrap(),count,width,Ghost(free));\n                    proof { placed_index(count,width,io.new_slots(block).dom(),hash,step,groups,index.unwrap(),chosen); }\n                    return chosen;/;
         s/probe_seq.move_next(self.bucket_mask);/assert(step < stop.0);\n            walk::move_next(\&mut probe_seq,bucket_mask,width,Ghost(level),Ghost(home as int),Ghost(step));\n            proof { step = step + 1; }/'
  printf '})\n'
} > "$out/probe_find.rs"

body '1910p;1918p' "$brown/raw.rs" |
  sed 's/self.find_insert_index(hash)/lookup::find_insert_index(buckets,block,hash)/;
       s/self.set_ctrl_hash(index, hash);/write_block_ctrl(buckets,data,block,index,hash);\n            index/' > "$out/prepare_slot.rs"

sha256sum --check --strict <<'HASHES'
691dc7aa8d720e6df59a82ac11d66c72802ffffc684620c8ff29523352aefd13  vendor/hashbrown-0.17.1/src/control/tag.rs
8765b16c3149dcfcf531e2f5724bfc1d2e518a05742d1333d53ed7eee4f0ae78  core/src/array/equality.rs
HASHES
body '37,41p;47,48p' "$brown/control/tag.rs" |
  sed 's/mem::size_of::<usize>()/((usize::BITS \/ 8) as usize)/g;s/mem::size_of::<u64>()/8/g;
       s/const MIN_HASH_LEN: usize/let min_hash_len: usize/;s/MIN_HASH_LEN/min_hash_len/' > "$out/duplicate_tag.rs"
body '157p' core/src/array/equality.rs |
  sed 's/unsafe { crate::intrinsics::raw_eq(a, crate::mem::transmute(b)) }/io.raw_eq(\&found,key)/' > "$out/duplicate_eq.rs"
body '1824p' "$brown/raw.rs" |
  sed 's/let index = //;s/;//;s/probe_seq.pos/probe.pos/;s/self.bucket_mask/bucket_mask/' > "$out/duplicate_index.rs"

{
  printf 'verus_exec_expr!({\n'
  sed -n '1823p' "$brown/raw.rs" |
    sed 's/for bit in group.match_tag(tag_hash) {/let mut lanes = lookup::matching_tags(io,block,group,at,bucket_mask+1,width,tag_hash);/'
  cat <<'LAW'
    let ghost count = (bucket_mask+1) as usize;
    loop
        invariant
            io.pending(block) is None, simd::normalized(lanes,width), at == probe.pos <= bucket_mask, width == 8 || width == 16,
            bucket_mask == io.block_mask(block), width == io.block_width(block),
            2 * bucket_mask + width <= usize::MAX,
            bucket_mask + 1 == pow2(level), level < usize::BITS,
            count == bucket_mask + 1, (count < width ==> width % count == 0),
            forall|i:usize| #[trigger] simd::lane(lanes,width,i) ==>
                i < width && (control_lane(count,width,at,i) matches Some(j) && io.new_slots(block).dom().contains(j)),
            want matches Some((bit,index)) ==> simd::lane(lanes,width,bit) &&
                control_lane(count,width,at,bit) == Some(index) && io.new_slots(block)[index] == *key,
        decreases lanes,
    {
        let Some(bit) = simd::next(&mut lanes,width) else {
            assert(want is None);
            return None;
        };
        let ghost physical = control_lane(count,width,at,bit)->0;
        let index = bucket_index(probe,bit,bucket_mask,width,Ghost(level),Ghost(physical));
LAW
  sed -n '1826,1828p' "$brown/raw.rs" |
    sed 's/if likely(\(.*\)) {/if \1 {/;s/eq(index)/equal_key(io,block,index,key)/;
         s/return Ok(index)/return Some(index)/'
  cat <<'LAW'
        proof {
            if let Some((wanted_bit,wanted_index)) = want {
                assert(bit == wanted_bit ==> physical == wanted_index);
                assert(bit != wanted_bit);
            }
        }
    }
})
LAW
} > "$out/duplicate_group.rs"

{
  printf 'verus_exec_expr!({\n'
  sed -n '1800p;1802,1803p' "$brown/raw.rs" |
    sed 's/Tag::full(hash)/tag(hash)/;s/self.probe_seq(hash)/walk::start_probe(hash,bucket_mask,Ghost(level),Ghost(width as int))/'
  cat <<'LAW'
    let ghost home = probe_seq.pos;
    let ghost stop = walk::visit_vacancy(groups,count,width,home,free);
    let ghost mut step = 0int;
LAW
  sed -n '1805p' "$brown/raw.rs" | sed 's/loop {/loop/'
  cat <<'LAW'
        invariant
            usize::BITS == 64, 0 <= step <= stop.0, stop.1 < width,
            probe_seq.pos == group(count,width,hash,step), probe_seq.pos <= bucket_mask,
            probe_seq.stride == step*width, probe_seq.stride <= bucket_mask,
            home == origin(count,hash), home < count, free < count, !used.contains(free),
            used == io.new_slots(block).dom(), count == bucket_mask+1 == pow2(level), level < usize::BITS,
            bucket_mask == io.block_mask(block), width == io.block_width(block), io.pending(block) is None,
            width == 8 || width == 16, 2 * bucket_mask + width <= usize::MAX,
            (count < width ==> width % count == 0),
            hash == field_hash(io,io.block_seed(block),key), tag_hash == lookup::tag_of(hash), tag_hash < 128,
            stop.0 < (if count < width { 1int } else { pow2(groups) as int }),
            count >= width ==> count == pow2(groups)*width,
            control_lane(count,width,group(count,width,hash,stop.0),stop.1) == Some(free),
            io.deleted(block).is_empty(), io.control_bytes(block) == super::block_controls(io,block), insert_index is None, lookup::full_prefix(count,width,used,hash,step),
            target matches Some((through,bit,index)) ==> step <= through && bit < width &&
                control_lane(count,width,group(count,width,hash,through),bit) == Some(index) &&
                lookup::full_prefix(count,width,used,hash,through) && used.contains(index) && io.new_slots(block)[index] == key,
            target is None ==> !super::keys(io.new_slots(block)).contains(key),
        decreases stop.0-step,
    {
        let ghost want = match target {
            Some((through,bit,index)) if step == through => Some((bit,index)),
            _ => None,
        };
LAW
  sed -n '1821p;1827p' "$brown/raw.rs" |
    sed 's/unsafe { Group::load(self.ctrl(\(.*\))) }/simd::load(io,block,\1,width,false)/;
         /return Ok(index);/i\        if let Some(index) = in_group(io,block,\&key,tag_hash,group,probe_seq.pos,\&probe_seq,bucket_mask,width,Ghost(level),Ghost(want)) {'
  printf '        }\n'
  cat <<'LAW'
        let ghost witness = if step == stop.0 { Some(stop.1) } else { None };
LAW
  sed -n '1833,1837p;1840p;1849p;1851,1855p' "$brown/raw.rs" |
    sed 's/likely(\(.*\))/\1/;
         s/self.find_insert_index_in_group(\&group, \&probe_seq)/lookup::index_in_group(io,block,group,probe_seq.pos,\&probe_seq,bucket_mask,width,Ghost(level),Ghost(witness))/;
         s/group.match_empty().any_bit_set()/lookup::has_empty(io,block,group,probe_seq.pos,count,width)/;
         s/return Err(self.fix_insert_index(insert_index));/let choice = lookup::fix_insert_index(io,block,insert_index,count,width,Ghost(free));\n                    proof { lookup::placed_index(count,width,used,hash,step,groups,insert_index,choice); }\n                    return Err(choice);/;
         s/probe_seq.move_next(self.bucket_mask);/assert(step < stop.0);\n            walk::move_next(\&mut probe_seq,bucket_mask,width,Ghost(level),Ghost(home as int),Ghost(step));\n            proof { step = step + 1; }/'
  printf '})\n'
} > "$out/duplicate_find.rs"

body '30p' "$brown/control/tag.rs" |
  sed 's/self.0/ctrl/' > "$out/live_special_empty.rs"

{
  printf '{\n'
  sed -n '2459p;2461p;2463p' "$brown/raw.rs" |
    sed 's/self.growth_left/growth_left/;s/old_ctrl.special_is_empty()/special_is_empty(old_ctrl)/;
         s/usize::from(\(.*\));/\1 as usize;/;
         /growth_left -=/a\        io.store_room(data,growth_left);
         s/self.set_ctrl(\(.*\), new_ctrl)/write_live_ctrl(io,data,\1,tag,mask,width,level)/;
         s/self.items/items/;
         /items +=/a\        io.store_items(data,items);'
  printf '}\n'
} > "$out/live_record.rs"

body '1181,1186p' "$brown/raw.rs" |
  sed 's/\*self.table.ctrl(\(.*\))/read_empty(io,data,\1)/;
       s/self.table.record_item_insert_at(/record(io,data,/;
       s/self.bucket(\(.*\))/io.bucket(data,\1)/;
       s/bucket.write(\(.*\))/io.store_key(data,\&bucket,\1)/' > "$out/live_insert_tagged.rs"

body '1162p' "$brown/raw.rs" |
  sed 's/unsafe { self.insert_tagged_at_index(\(.*\)) }/insert_tagged(io,data,\1)/;
       s/Tag::full(hash)/duplicate::tag(hash)/' > "$out/live_insert_at.rs"

{
  printf 'verus_exec_expr!({\n'
  sed -n '1126p' "$brown/raw.rs" |
    sed 's/self.reserve(1, hasher)/let grows = insertion_grows(io,data)/'
  printf '    assert(!grows);\n    let raw = io.table(data);\n'
  sed -n '1136p;1138,1139p;1141,1143p' "$brown/raw.rs" |
    sed 's/match self/match/;
         s/\.find_or_find_insert_index_inner(hash, .*$/duplicate::find(io,raw,key,hash)/;
         s/Ok(self.bucket(\(.*\)))/Ok(\1)/'
  printf '})\n'
} > "$out/live_find_raw.rs"

{
  printf 'verus_exec_expr!({\n'
  # HashSet stores a unit value, so replacing the occupied value writes no key bytes.
  sed -n '1807p;1810p;1812,1815p;1817p;1819,1821p' "$brown/map.rs" |
    sed 's/make_hash(\&self.hash_builder, \(&.*\))/make_hash(io,io.builder(data),\1)/;
         s/match self/match/;
         s/\.find_or_find_insert_index(hash, equivalent, hasher)/find_raw(io,data,k,hash)/;
         s/Ok(bucket) => Some(mem::replace(unsafe { \&mut bucket.as_mut().1 }, v)),/Ok(index) => {\n            assert(initial.slots.dom().contains(index) \&\& initial.slots[index] == k);\n            assert(transfer::keys(initial.slots).contains(k));\n            Some(())\n        },/;
         s/self.table.insert_at_index(hash, index, (k, v))/insert_at(io,data,hash,index,k)/;
         /insert_at(io,data/a\            proof {\n                transfer::moved_key(initial.slots,index,k);\n                transfer::preserve_placement((initial.mask+1) as usize,io.lane_width(),initial.slots,\n                    |item:Key| field_hash(io,initial.seed,item),index,k);\n            }'
  printf '})\n'
} > "$out/live_insert_map.rs"

body '1075p' "$brown/set.rs" |
  sed 's/self.map.insert(\(.*\), ())/insert_map(io,data,\1)/;s/\bvalue\b/key/' > "$out/live_brown_set_insert.rs"
body '1035p' std/src/collections/hash/set.rs |
  sed 's/self.base.insert(\(.*\))/live::insert(buckets,data,\1)/;s/\bvalue\b/key/' > "$out/live_std_set_insert.rs"

# The standard constructor wraps the pinned raw singleton without insertion.
sha256sum --check --strict <<'HASHES'
bd8366684d86f456b9880940bbc72d7aabfb642d88a7bdd90de66ef7f643fae5  vendor/hashbrown-0.17.1/src/control/group/neon.rs
53d7d09c72332232b4562aa7dfabf18e5f57c5009a672b2cfac7193ef468b349  vendor/hashbrown-0.17.1/src/control/group/sse2.rs
HASHES
sed -n '150p' std/src/collections/hash/set.rs | grep -Fxq '        Default::default()'
grep -Fxq '                NonNull::new_unchecked(Group::static_empty().as_ptr().cast_mut().cast())' "$brown/raw.rs"
for group in neon sse2; do
  grep -Fxq '            tags: [Tag::EMPTY; Group::WIDTH],' "$brown/control/group/$group.rs"
done
grep -Fxq '        HashSet { base: base::HashSet::with_hasher(Default::default()) }' std/src/collections/hash/set.rs
grep -Fxq '            map: HashMap::with_hasher(hasher),' "$brown/set.rs"
grep -Fxq '            table: RawTable::new(),' "$brown/map.rs"
grep -Fxq '            table: RawTableInner::NEW,' "$brown/raw.rs"
body '9p' "$brown/control/tag.rs" |
  sed 's/.*= Tag(\(.*\));/\1/' > "$out/live_empty_tag.rs"
body '1495p;1497,1503p' "$brown/raw.rs" |
  sed 's/Self {/Initial {/;
       /ctrl: unsafe {/,+2c\            ctrl: empty_tag(),' > "$out/live_raw_new.rs"

# Keep the owning BuildHasher and the exact length-prefixed [u8; 16]
# stream. The initialized Sip state and its byte-wise digest are primitives.
sha256sum --check --strict <<'HASHES'
3670a47bcf646bbcc69e1f70131df6c0093f12b0602be614ac828266f19e2a1f  core/src/hash/mod.rs
96b713988c0a1659d698ff89f0c76f0ebb7f7a3e9a4bdfc5da0a3573e6c5353c  core/src/array/mod.rs
7e4715f54722ae0a1c79d18acfed402ca1aef88e0e911614a1093bf1d33eff23  std/src/hash/random.rs
a1377fda813201a196cab7a056292781201042421bc460e8004cc3d23a8916b3  core/src/hash/sip.rs
39968a5edee5ecbe8bf38d38a87b6794e351076087c95483e1da083c8da0a19c  core/src/num/uint_macros.rs
HASHES
random=std/src/hash/random.rs
hash=core/src/hash/mod.rs
sed -n '131p' "$random" | grep -Fxq '        self.0.write(msg)'
sed -n '141p' "$random" | grep -Fxq '        self.0.finish()'
grep -Fxq '        SipHasher13 { hasher: Hasher::new_with_keys(key0, key1) }' core/src/hash/sip.rs
sed -n '943p' "$hash" | grep -Fxq '            (**self).hash(state);'
sed -n '819p' "$hash" | grep -Fxq '                    let ptr = data.as_ptr() as *const u8;'
sed -n '831p' "$hash" | grep -Fxq '        (u8, write_u8),'
sed -n '4055,4059p' core/src/num/uint_macros.rs | grep -Fxq '            unsafe { mem::transmute(self) }'
body '150p' "$random" |
  sed 's/RandomState::new()/io.new_seed()/' > "$out/hash_default_builder.rs"
body '84p' "$random" |
  sed 's/DefaultHasher(SipHasher13::new_with_keys(\(.*\)))/io.start(\1)/;s/self\./seed./g' > "$out/hash_build_hasher.rs"
body '393p' "$hash" |
  sed 's/self.write(/io.write(state, /;s/i.to_ne_bytes()/u64_to_le_bytes(i as u64)/' > "$out/hash_write_usize.rs"
body '484p' "$hash" |
  sed 's/self.write_usize(/write_usize(io,state,/' > "$out/hash_write_length.rs"
body '818p;824p' "$hash" |
  sed 's/size_of_val(data)/data.len()/;
       s/state.write(unsafe { slice::from_raw_parts(ptr, \(.*\)) })/io.write(state,slice_subrange(data,0,\1))/' > "$out/hash_numeric_slice.rs"
body '934,935p' "$hash" |
  sed 's/state.write_length_prefix(self.len())/write_length(io,state,data.len())/;
       s/Hash::hash_slice(self, state)/numeric_bytes(io,data,state)/' > "$out/hash_slice.rs"
body '350p' core/src/array/mod.rs |
  sed 's/Hash::hash(\&self\[\.\.\], state)/slice_hash(io,\&key[..],state)/' > "$out/hash_array.rs"
body '699,701p' "$hash" |
  sed 's/self.build_hasher()/new_hasher(io,seed)/;s/x.hash(\(.*\))/array_hash(io,x,\1)/;
       s/hasher.finish()/io.finish(\&hasher)/' > "$out/hash_one.rs"
body '241p' "$brown/map.rs" |
  sed 's/hash_builder.hash_one(/hash_one(io,seed,/' > "$out/hash_make_hash.rs"
body '211p' "$brown/map.rs" |
  sed 's/move |val| make_hash::<Q, S>(hash_builder,/make_hash(io,seed,/' > "$out/hash_make_hasher.rs"
body '965p' "$brown/raw.rs" |
  sed 's/\&|table, index| hasher(table.bucket::<T>(\(.*\)).as_ref()),/invoke_rehash(buckets,builder,\&buckets.read_occupied(data,\1))/' > "$out/hash_rehash_key.rs"
grep -Fxq '            self.table.reserve_rehash_inner(' "$brown/raw.rs"
body '441p' "$brown/map.rs" |
  sed 's/hash_builder,/io.new_table(initial,default_builder(io))/' > "$out/hash_new_map.rs"

# Reuse the identical native set_ctrl body for live and resized tables.
sed -n '2624p' "$brown/raw.rs" | grep -Fxq '        unsafe { self.ctrl.as_ptr().add(index).cast() }'
sed -n '2651p' "$brown/raw.rs" | grep -Fxq '        self.bucket_mask + 1 + Group::WIDTH'
grep -Fxq 'pub(crate) struct Tag(pub(super) u8);' "$brown/control/tag.rs"
grep -Fxq '#[repr(transparent)]' "$brown/control/tag.rs"
body '2589p' "$brown/raw.rs" |
  sed 's/let index2 = //;s/;$//;s/Group::WIDTH/width/g;s/self.bucket_mask/bucket_mask/g' > "$out/control_second.rs"
body '2593,2594p' "$brown/raw.rs" |
  sed 's/\*self.ctrl(\([^)]*\)) = \(.*\);/bytes[\1] = \2;/' > "$out/control_stores.rs"
body '2502p' "$brown/raw.rs" |
  sed 's/self.set_ctrl(\([^,]*\), Tag::full(\([^)]*\)))/control::set(bytes,\1,duplicate::tag(\2),mask,width,level)/' > "$out/control_block_hash.rs"

# Select NEON for little-endian AArch64+neon and SSE2 for x86-64+sse2,
# exactly as pinned hashbrown does for the maintained Linux targets.
sha256sum --check --strict <<'HASHES'
5aaa52db03d2d17fe85fed67aa2bdc4ea376a0bf0e18010576e794b502d44689  vendor/hashbrown-0.17.1/src/control/bitmask.rs
32150c3ac5bd4197ce122fea5b45ec1047c1e5227a4ba940aef6ceab2c00f54b  vendor/hashbrown-0.17.1/src/control/group/mod.rs
HASHES
neon="$brown/control/group/neon.rs"
sse="$brown/control/group/sse2.rs"
mask="$brown/control/bitmask.rs"
grep -Fxq 'pub(crate) struct Group(neon::uint8x8_t);' "$neon"
grep -Fxq 'pub(crate) struct Group(x86::__m128i);' "$sse"
for group in "$neon" "$sse"; do
  grep -Fxq '    pub(crate) const WIDTH: usize = mem::size_of::<Self>();' "$group"
done
body '44p' "$neon" |
  sed 's/unsafe { Group(neon::vld1_u8(ptr.cast())) }/io.load_group(block,at,width)/' > "$out/simd_neon_load.rs"
body '49p' "$sse" |
  sed 's/unsafe { Group(x86::_mm_loadu_si128(ptr.cast())) }/io.load_group(block,at,width)/' > "$out/simd_sse_load.rs"
body '70,71p' "$neon" |
  sed 's/neon::vceq_u8(self.0, neon::vdup_n_u8(tag.0))/io.compare_bytes(group,tag)/;
       s/BitMask(neon::vget_lane_u64(neon::vreinterpret_u64_u8(cmp), \([^)]*\)))/neon_compare(io,cmp,\1)/' > "$out/simd_neon_match.rs"
body '83,84p' "$sse" |
  sed 's/x86::_mm_cmpeq_epi8(self.0, x86::_mm_set1_epi8(tag.0 as i8))/io.compare_bytes(group,tag)/;
       s/BitMask(x86::_mm_movemask_epi8(cmp) as u16)/sse_sign(io,cmp)/' > "$out/simd_sse_match.rs"
body '52p' "$neon" |
  sed 's/unsafe { Group(neon::vld1_u8(ptr.cast())) }/io.load_group(block,at,width)/' > "$out/simd_neon_aligned.rs"
body '57p' "$sse" |
  sed 's/unsafe { Group(x86::_mm_load_si128(ptr.cast())) }/io.load_group(block,at,width)/' > "$out/simd_sse_aligned.rs"
body '79p' "$neon" > "$out/simd_empty.rs"
body '92p' "$sse" | diff -u "$out/simd_empty.rs" -
sed -i 's/self.match_tag(Tag::EMPTY)/simd::match_tag(io,group,width,super::super::live::empty_tag())/' "$out/simd_empty.rs"
for predicate in special full; do
  if [ "$predicate" = special ]; then lines='87,88p'; else lines='96,97p'; fi
  body "$lines" "$neon" |
    sed 's/neon::vcltz_s8(neon::vreinterpret_s8_u8(self.0))/io.neon_sign(group,true)/;
         s/neon::vcgez_s8(neon::vreinterpret_s8_u8(self.0))/io.neon_sign(group,false)/;
         s/BitMask(neon::vget_lane_u64(neon::vreinterpret_u64_u8(cmp), \([^)]*\)))/neon_compare(io,cmp,\1)/' > "$out/simd_neon_$predicate.rs"
done
body '108p' "$sse" |
  sed 's/BitMask(x86::_mm_movemask_epi8(self.0) as u16)/io.sse_pack(group) as u16 as u64/' > "$out/simd_sse_special.rs"
body '115p' "$sse" |
  sed 's/BitMask(\(.*\))/(\1) as u64/;s/self.match_empty_or_deleted().0/(special as u16)/' > "$out/simd_sse_full.rs"
body '34p' "$mask" | sed 's/self.0/word/' > "$out/simd_any.rs"
{
  printf '{\n'
  sed -n '2646p' "$brown/raw.rs" | sed 's/unsafe { (\*self.ctrl(index)).is_full() }/let ctrl = io.byte(block,index);/'
  sed -n '17p' "$brown/control/tag.rs" | sed 's/self.0/ctrl/'
  printf '}\n'
} > "$out/simd_full_byte.rs"
for arch in neon sse2; do
  if [ "$arch" = neon ]; then file="$neon"; stride=8; bits=u64; outarch=neon
  else file="$sse"; stride=12; bits=u16; outarch=sse; fi
  {
    printf '{\n'
    sed -n "$((stride+1))s/.*= \(.*\);/let mask:$bits = \1;/p" "$file"
    sed -n "${stride}s/.*= \(.*\);/(\1usize, mask as u64)/p" "$file"
    printf '}\n'
  } > "$out/simd_${outarch}_iter.rs"
done
body '89p' "$mask" |
  sed 's/BitMaskIter(BitMask(self.0 \& BITMASK_ITER_MASK))/word \& mask/' > "$out/simd_into_iter.rs"
body '70p' "$mask" |
  sed 's/nonzero.trailing_zeros()/word.trailing_zeros()/; s/BITMASK_STRIDE/stride/' > "$out/simd_nonzero_lane.rs"
body '40,44p' "$mask" |
  sed 's/NonZeroBitMaskWord::new(self.0)/nonzero(word)/;
       s/Self::nonzero_trailing_zeros(nonzero)/nonzero_lane(nonzero,width)/' > "$out/simd_first.rs"
body '28p' "$mask" |
  sed 's/BitMask(\(.*\))/\1/;s/self.0/word/g' > "$out/simd_remove.rs"
{
  printf 'verus_exec_expr!({\n'
  sed -n '103,105p' "$mask" |
    sed 's/self.0.lowest_set_bit()/first(*word,width)/;s/self.0 = self.0.remove_lowest_bit()/*word = remove(*word,width,Ghost(bit))/'
  printf '})\n'
} > "$out/simd_next.rs"
