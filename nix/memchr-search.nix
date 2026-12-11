{ runCommand, vendor }:
runCommand "memchr-2.8.3-search" { } ''
  reader=${vendor}/memchr-2.8.3/src/arch/generic/memchr.rs
  echo "ee2a77afcbf506655e352eb3cd42451a70cc2c39e3da487b2985638bc09ced3e  $reader" | sha256sum --check
  mkdir -p "$out"

  # Keep the matched-chunk order, mask operations and cursor updates. Model
  # raw pointers by in-slice byte offsets and vector values by their lanes.
  block() {
    { echo '{'; sed -n "$1" "$reader" | sed \
      -e 's/V::load_aligned(cur.add(V::BYTES))/V::load(s, cur + width, width, low, true)/' \
      -e 's/V::load_unaligned(cur)/V::load(s, cur, width, 0, false)/; s/V::load_aligned(cur)/V::load(s, cur, width, low, true)/' \
      -e 's/self.v1.cmpeq(\(.*\))/\1.cmpeq(n1)/; s/self.v2.cmpeq(\(.*\))/\1.cmpeq(n2)/' \
      -e 's/\.has_non_zero()/\.any()/g' \
      -e 's/cur.add(V::BYTES).add(topos(mask))/cur + width + mask.first_offset()/; s/cur.add(topos(mask))/cur + mask.first_offset()/' \
      -e 's/cur.add(Self::LOOP_SIZE)/cur + 2 * width/; s/cur.add(V::BYTES)/cur + width/' \
      -e 's/start.add(V::BYTES - (start.as_usize() \& V::ALIGN))/width - low/' \
      -e 's/end.distance(cur)/end - cur/g; s/cur.sub(V::BYTES - end - cur)/cur - (width - (end - cur))/' \
      -e 's/V::BYTES/width/g; s/end.sub(width)/end - width/g' \
      -e 's/self.search_chunk(start, topos)/chunk::<V>(s, 0, width, n1, n2)/' \
      -e 's/self.search_chunk(cur, topos)/chunk::<V>(s, cur, width, n1, n2)/'; echo '}'; } > "$out/$2.rs"
  }
  block '515,517p' two_head
  sed -n '519s/.*let mut cur = start.add(V::BYTES - (start.as_usize() \& V::ALIGN));/width - low/p' "$reader" > "$out/two_align.rs"
  sed -n '521s/.*if len >= Self::LOOP_SIZE {/end >= 2 * width/p' "$reader" > "$out/two_unroll.rs"
  sed -n '522s/.*while cur <= end.sub(Self::LOOP_SIZE) {/cur <= end - 2 * width/p' "$reader" > "$out/two_has_pair.rs"
  sed -n '550s/.*while cur <= end.sub(V::BYTES) {/cur <= end - width/p' "$reader" > "$out/two_has_vector.rs"
  block '675,685p' two_chunk
  block '525,543p' two_pair
  block '544p' two_step
  block '551,555p' two_single
  block '561,567p' two_tail
  block '1162,1165p' scalar_step
  sed -i 's/if confirm(\*ptr)/let byte = s[ptr]; if byte == n1 || byte == n2/; s/ptr.offset(1)/ptr + 1/' "$out/scalar_step.rs"
  sed -i '/let mask = eq1.or(eq2).movemask();/a\        proof! { mask_defines_hit(mask.lanes(),s@,cur as int,cur+width,n1,n2); }' "$out/two_chunk.rs"
  sed -i 's/Some(cur.add(mask_to_offset(mask1.or(mask2))))/let joined = mask1.or(mask2);\n            proof! { assert(joined.lanes() =~= mask.lanes()); }\n            Some(cur + joined.first_offset())/' "$out/two_chunk.rs"
  sed -i '/let or3 = or1.or(or2);/a\        proof! { pair_defines_hit(or3.lanes(),s@,cur as int,width as int,n1,n2); }' "$out/two_pair.rs"
  sed -i '/let mask = eqa1.movemask().or(eqa2.movemask());/a\        proof! { mask_defines_hit(mask.lanes(),s@,cur as int,cur+width,n1,n2); }' "$out/two_pair.rs"
  sed -i '/let mask = eqb1.movemask().or(eqb2.movemask());/a\        proof! { mask_defines_hit(mask.lanes(),s@,cur+width,cur+2*width,n1,n2); }' "$out/two_pair.rs"

  portable=${vendor}/memchr-2.8.3/src/arch/all/memchr.rs
  echo "b0b1214aa573ed5d02ae62a77c42c773065566b50274d4096e37817d65ab1594  $portable" | sha256sum --check
  # Specialize usize words to the pinned 64-bit little-endian targets.
  # Normalize raw loads to byte windows and constant calls to local calls.
  sed -n '894p' "$portable" | sed 's/usize/u64/g' > "$out/swar_splat.rs"
  { echo '{'; sed -n '881,884p' "$portable" | sed \
    -e 's/const LO: usize/let lo/; s/const HI: usize/let hi/' \
    -e 's/(LO)/(lo)/; s/\& HI/\& hi/'; echo '}'; } > "$out/swar_zero.rs"
  { echo '('; sed -n '367,368s/.*: splat(needle\([12]\)),/splat(n\1),/p' "$portable"; echo ')'; } > "$out/swar_needles.rs"
  sed -n '547p' "$portable" | sed 's/self.v1/v1/; s/self.v2/v2/' > "$out/swar_either.rs"
  portable_block() {
    { echo '{'; sed -n "$1" "$portable" | sed \
      -e '/let confirm/d; /let len/d' \
      -e 's/start >= end/end == 0/; s/len < USIZE_BYTES/end < WIDTH/' \
      -e 's/generic::fwd_byte_by_byte(start, end, confirm)/scalar_from(s, 0, n1, n2)/' \
      -e 's/generic::fwd_byte_by_byte(cur, end, confirm)/scalar_from(s, cur, n1, n2)/' \
      -e 's/start.cast::<usize>().read_unaligned()/word(s, 0, low, false)/' \
      -e 's/cur.cast::<usize>().read()/word(s, cur, low, true)/' \
      -e 's/self.has_needle(chunk)/either(chunk, n1, n2)/' \
      -e 's/cur.add(USIZE_BYTES)/cur + WIDTH/'; echo '}'; } > "$out/$2.rs"
  }
  portable_block '442,456p' swar_head
  sed -n '464s/.*start.add(USIZE_BYTES - (start.as_usize() \& USIZE_ALIGN));/WIDTH - low/p' "$portable" > "$out/swar_align.rs"
  sed -n '467s/.*while cur <= end.sub(USIZE_BYTES) {/cur <= end - WIDTH/p' "$portable" > "$out/swar_has_word.rs"
  portable_block '470,474p' swar_step
  sed -i '$i\  proof! { clear_word(s@,0,n1,n2); }' "$out/swar_head.rs"
  sed -i '/cur = cur + WIDTH/i\  proof! { clear_word(s@,cur as int,n1,n2); }' "$out/swar_step.rs"
  portable_block '476p' swar_tail
''
