{
  runCommand,
  rustLibSrc,
  vendor,
}:
runCommand "memchr-2.8.3-search" { } ''
  src=${vendor}/memchr-2.8.3/src
  reader=$src/arch/generic/memchr.rs
  echo "614f778a41e88a29ea0ceb8e92c839dbb6b5a61c967f8bfd962975e18f932c71  $src/lib.rs" | sha256sum --check --strict
  echo "ee2a77afcbf506655e352eb3cd42451a70cc2c39e3da487b2985638bc09ced3e  $reader" | sha256sum --check --strict
  mkdir -p "$out"

  # Check pinned lines whose semantics are specialized by the extraction.
  expect_source() {
    if [ "$(sed -n "$2"'s/^[[:space:]]*//p' "$1")" != "$3" ]; then
      echo "$1:$2 does not match the expected source: $3" >&2
      exit 1
    fi
  }

  api=$src/memchr.rs
  ext=$src/ext.rs
  echo "6ae779ec5d00f443075316e0105edf30b489a38e2e96325bec14ccecd014145b  $api" | sha256sum --check --strict
  echo "210f89d1e32211bc64414cbd56e97b4f56ce8a8832d321d77a9fe519634e27ea  $ext" | sha256sum --check --strict
  for line in 31 96; do
    expect_source "$api" "$line" 'generic::search_slice_with_raw(haystack, |start, end| {'
  done
  expect_source "$api" 32 'memchr_raw(needle, start, end)'
  expect_source "$api" 97 'memchr2_raw(needle1, needle2, start, end)'
  expect_source "$api" 515 'crate::arch::x86_64::memchr::memchr_raw(needle, start, end)'
  expect_source "$api" 523 'crate::arch::aarch64::memchr::memchr_raw(needle, start, end)'
  expect_source "$api" 582 'crate::arch::x86_64::memchr::memchr2_raw(needle1, needle2, start, end)'
  expect_source "$api" 590 'crate::arch::aarch64::memchr::memchr2_raw(needle1, needle2, start, end)'
  # The loop projections return offsets. Reconstruct the pointer at the
  # call site and discharge both unchecked operations in the slice wrapper.
  { echo '{'; sed -n '1132,1141p' "$reader" | sed \
    -e 's/haystack.as_ptr()/V::thin(haystack)/;s/start.add(/V::advance(haystack,start,/' \
    -e 's/let found = find_raw(start, end)?;/let offset = find_raw(input_address(haystack,start,end));\n    proof! { domain_result(haystack@,n1,n2,offset); }\n    let found = V::advance(haystack,start,offset?);/' \
    -e 's/found.distance(start)/distance(haystack,found,start)/' \
    -e 's/core::hint::unreachable_unchecked();/proof! { assert(false); }/'
    echo '}'; } > "$out/search_slice.rs"
  sed -n '23s/self.offset_from(origin)/((found as usize) - (origin as usize)) as isize/p' "$ext" |
    sed 's/unwrap_unchecked()/unwrap()/' > "$out/distance.rs"

  # Keep the matched-chunk order, mask operations and cursor updates. Model
  # raw pointers by in-slice byte offsets and vector values by their lanes.
  block() {
    { echo '{'; sed -n "$1" "$reader" | sed \
      -e 's/V::load_aligned(cur.add(\([123]\) \* V::BYTES))/V::load(s, cur + \1 * width, width, true)/' \
      -e 's/cur.add(\([123]\) \* V::BYTES).add(topos(mask))/cur + \1 * width + mask.first_offset()/' \
      -e 's/V::load_aligned(cur.add(V::BYTES))/V::load(s, cur + width, width, true)/' \
      -e 's/V::load_unaligned(cur)/V::load(s, cur, width, false)/; s/V::load_aligned(cur)/V::load(s, cur, width, true)/' \
      -e 's/self.v1.cmpeq(\([^)]*\))/\1.cmpeq(n1)/; s/self.v2.cmpeq(\([^)]*\))/\1.cmpeq(n2)/' \
      -e 's/\.has_non_zero()/\.any()/g' \
      -e 's/cur.add(V::BYTES).add(topos(mask))/cur + width + mask.first_offset()/; s/cur.add(topos(mask))/cur + mask.first_offset()/' \
      -e 's/cur.add(Self::LOOP_SIZE)/cur + 2 * width/; s/cur.add(V::BYTES)/cur + width/' \
      -e 's/start.add(V::BYTES - (start.as_usize() \& V::ALIGN))/aligned_step(base,width)/' \
      -e 's/end.distance(cur)/end - cur/g; s/cur.sub(V::BYTES - end - cur)/cur - (width - (end - cur))/' \
      -e 's/V::BYTES/width/g; s/end.sub(width)/end - width/g' \
      -e 's/self.search_chunk(start, topos)/chunk::<V>(s, 0, width, n1, n2)/' \
      -e 's/self.search_chunk(cur, topos)/chunk::<V>(s, cur, width, n1, n2)/'; echo '}'; } > "$out/$2.rs"
  }
  block '515,517p' two_head
  sed -n '519s/.*let mut cur = start.add(V::BYTES - (start.as_usize() \& V::ALIGN));/aligned_step(base,width)/p' "$reader" > "$out/two_align.rs"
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

  block '165,167p' one_head
  block '175,205p' one_four
  block '214,217p' one_single
  block '223,229p' one_tail
  block '421,427p' one_chunk
  sed -n '169s/.*let mut cur = start.add(V::BYTES - (start.as_usize() \& V::ALIGN));/aligned_step(base,width)/p' "$reader" > "$out/one_align.rs"
  sed -n '212s/.*while cur <= end.sub(V::BYTES) {/cur <= end - width/p' "$reader" > "$out/one_has_vector.rs"
  sed -n '206s/.*cur = cur.add(Self::LOOP_SIZE);/{ cur = cur + 4 * width; }/p' "$reader" > "$out/one_step.rs"
  sed -n '171s/.*if len >= Self::LOOP_SIZE {/end >= 4 * width/p' "$reader" > "$out/one_unroll.rs"
  sed -n '172s/.*while cur <= end.sub(Self::LOOP_SIZE) {/cur <= end - 4 * width/p' "$reader" > "$out/one_has_four.rs"
  sed -i 's/chunk::<V>(\(.*\), n1, n2)/one_chunk::<V>(\1, n1)/; /debug_assert/d' "$out"/one_{head,single,tail}.rs
  sed -i 's/Some(cur.add(mask_to_offset(mask)))/Some(cur + mask.first_offset())/' "$out/one_chunk.rs"
  sed -i '/let mask = chunk.cmpeq(n1).movemask();/a\        proof! { mask_defines_hit(mask.lanes(),s@,cur as int,cur+width,n1,n1); }' "$out/one_chunk.rs"
  sed -i '/debug_assert/d; /let or3 = or1.or(or2);/a\        proof! { four_defines_hit(or3.lanes(),s@,cur as int,width as int,n1); }' "$out/one_four.rs"
  for lane in a b c d; do
    case "$lane" in a) base=0;; b) base=1;; c) base=2;; d) base=3;; esac
    sed -i "/let mask = eq$lane.movemask();/a\        proof! { mask_defines_hit(mask.lanes(),s@,cur+$base*width,cur+($base+1)*width,n1,n1); }" "$out/one_four.rs"
  done

  neon=$src/arch/aarch64/neon/memchr.rs
  echo "e8c00b8fb2c7e2711832ae3cedefe59f32ebedd7dfa4d0ec6de2a566c979daea  $neon" | sha256sum --check --strict
  expect_source "$neon" 167 'b == self.0.needle1()'
  expect_source "$neon" 515 'b == self.0.needle1() || b == self.0.needle2()'
  { echo '{'; sed -n '161,173p' "$neon" | sed \
    -e 's/start >= end/s.len() == 0/; s/end.distance(start) < uint8x16_t::BYTES/s.len() < 16/' \
    -e '/b == self.0.needle1()/d; /});/d' \
    -e 's/return generic::fwd_byte_by_byte(start, end, |b| {/return scalar(s.bytes(), needle, needle);/' \
    -e 's/self.find_raw_impl(start, end)/neon_one_vectors::<V>(s, base, needle)/'; echo '}'; } > "$out/neon_one.rs"
  sed -n '274s/self.0.find_raw(start, end)/one_vectors::<V>(s, base, 16, needle)/p' "$neon" > "$out/neon_one_vectors.rs"

  portable=$src/arch/all/memchr.rs
  echo "b0b1214aa573ed5d02ae62a77c42c773065566b50274d4096e37817d65ab1594  $portable" | sha256sum --check --strict
  expect_source "$portable" 31 'const USIZE_ALIGN: usize = USIZE_BYTES - 1;'
  expect_source "$portable" 135 'let confirm = |b| self.confirm(b);'
  expect_source "$portable" 445 'let confirm = |b| self.confirm(b);'
  expect_source "$portable" 287 'self.s1 == haystack_byte'
  expect_source "$portable" 552 'self.s1 == haystack_byte || self.s2 == haystack_byte'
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
      -e 's/generic::fwd_byte_by_byte(start, end, confirm)/scalar_from(s.bytes(), 0, n1, n2)/' \
      -e 's/generic::fwd_byte_by_byte(cur, end, confirm)/scalar_from(s.bytes(), cur, n1, n2)/' \
      -e 's/start.cast::<usize>().read_unaligned()/word(s, 0, false)/' \
      -e 's/cur.cast::<usize>().read()/word(s, cur, true)/' \
      -e 's/cur.add(USIZE_BYTES).cast::<usize>().read()/word(s, cur + WIDTH, true)/' \
      -e 's/self.has_needle(chunk)/either(chunk, n1, n2)/' \
      -e 's/cur.add(USIZE_BYTES)/cur + WIDTH/'; echo '}'; } > "$out/$2.rs"
  }
  portable_block '442,456p' swar_head
  sed -n '464s/.*start.add(USIZE_BYTES - (start.as_usize() \& USIZE_ALIGN));/aligned_step(base,WIDTH)/p' "$portable" > "$out/swar_align.rs"
  sed -n '467s/.*while cur <= end.sub(USIZE_BYTES) {/cur <= end - WIDTH/p' "$portable" > "$out/swar_has_word.rs"
  portable_block '470,474p' swar_step
  sed -i '$i\  proof! { clear_word(s@,0,n1,n2); }' "$out/swar_head.rs"
  sed -i '/cur = cur + WIDTH/i\  proof! { clear_word(s@,cur as int,n1,n2); }' "$out/swar_step.rs"
  portable_block '476p' swar_tail

  sed -n '47s/.*v1: \(splat(needle)\).*/\1/p' "$portable" > "$out/swar_one_needle.rs"
  sed -n '282s/self.v1/v1/p' "$portable" > "$out/swar_one_word.rs"
  sed -n '154s/.*start.add(USIZE_BYTES - (start.as_usize() \& USIZE_ALIGN));/aligned_step(base,WIDTH)/p' "$portable" > "$out/swar_one_align.rs"
  sed -n '160s/.*while cur <= end.sub(One::LOOP_BYTES) {/cur <= end - 2 * WIDTH/p' "$portable" > "$out/swar_one_has_pair.rs"
  portable_block '132,146p' swar_one_head
  portable_block '156,158p' swar_one_short
  portable_block '163,168p' swar_one_pair
  portable_block '170p' swar_one_tail
  sed -i 's/scalar_from(s.bytes(), \([0a-z]*\), n1, n2)/scalar_from(s.bytes(), \1, n1, n1)/g;
    s/either(chunk, n1, n2)/one_word(chunk, n1)/; s/len <= One::LOOP_BYTES/end <= 2 * WIDTH/' "$out"/swar_one_{head,short,tail}.rs
  sed -i 's/self.has_needle(\([ab]\))/one_word(\1, n1)/g;
    s/cur.add(One::LOOP_BYTES)/cur + 2 * WIDTH/' "$out/swar_one_pair.rs"
  sed -i '$i\  proof! { clear_word(s@,0,n1,n1); }' "$out/swar_one_head.rs"
  sed -i '/cur = cur + 2 \* WIDTH/i\  proof! { clear_word(s@,cur as int,n1,n1); clear_word(s@,cur+WIDTH,n1,n1); }' "$out/swar_one_pair.rs"

  { echo '{'; sed -n '509,521p' "$neon" | sed \
    -e 's/start >= end/s.len() == 0/; s/end.distance(start) < uint8x16_t::BYTES/s.len() < 16/' \
    -e '/b == self.0.needle1()/d; /});/d' \
    -e 's/return generic::fwd_byte_by_byte(start, end, |b| {/return scalar(s.bytes(), n1, n2);/' \
    -e 's/self.find_raw_impl(start, end)/two_vectors::<V>(s, base, 16, n1, n2)/'; echo '}'; } > "$out/neon_two.rs"

  dispatch=$src/arch/aarch64/memchr.rs
  echo "5bb70f915084e629d940dbc322f5b9096b2e658cf63fea8a2f6e7550412e73a0  $dispatch" | sha256sum --check --strict
  expect_source "$dispatch" 46 'defraw!(One, find_raw, start, end, n1)'
  expect_source "$dispatch" 75 'defraw!(Two, find_raw, start, end, n1, n2)'
  # The cfg predicate is an input to the proof so both builds are checked.
  aarch64_dispatch() {
    { echo '{'; sed -n '11p;20,22p;30,31p' "$dispatch" | sed \
      -e 's/#\[cfg(target_feature = "neon")\]/if neon {/; s/#\[cfg(not(target_feature = "neon"))\]/else {/' \
      -e "s/[\$]ty::new_unchecked(.*)/$1::<V>(s, base, $3)/" \
      -e "s/[\$]ty::new(.*)/$2(s, base, $3)/"; echo '}'; } > "$out/$4.rs"
  }
  aarch64_dispatch neon_one portable_one needle aarch64_one
  aarch64_dispatch neon_two portable 'n1, n2' aarch64_two

  x86=$src/arch/x86_64
  echo "4cf0611c926c3016d1b640880ef14e5654a8d1c1b480fe9a5965956be7eeeeef  $x86/memchr.rs" | sha256sum --check --strict
  echo "576ec0c30f49874f7fd9f6caeb490d56132c0fbbaa4d877b1aa532cafce19323  $x86/avx2/memchr.rs" | sha256sum --check --strict
  echo "0de0444e26d885eaf866220578752aac871e03bebee7b4f5de7fe8a35f5fa97f  $x86/sse2/memchr.rs" | sha256sum --check --strict
  expect_source "$x86/sse2/memchr.rs" 167 'b == self.0.needle1()'
  expect_source "$x86/sse2/memchr.rs" 531 'b == self.0.needle1() || b == self.0.needle2()'
  expect_source "$x86/avx2/memchr.rs" 193 'b == self.sse2.needle1()'
  expect_source "$x86/avx2/memchr.rs" 668 'b == self.sse2.needle1() || b == self.sse2.needle2()'
  x86_wrapper() {
    { echo '{'; sed -n "$1" "$x86/$2/memchr.rs" | sed \
      -e '/^[[:space:]]*\/\//d; /let len = end.distance(start)/d; /b == self.*needle1()/d' \
      -e '/^[[:space:]]*});\?$/d' \
      -e 's/start >= end/s.len() == 0/; s/end.distance(start) < __m128i::BYTES/s.len() < 16/' \
      -e 's/len < __m256i::BYTES/s.len() < 32/; s/len < __m128i::BYTES/s.len() < 16/' \
      -e "s/return generic::fwd_byte_by_byte(start, end, |b| {/return scalar(s.bytes(), $3);/" \
      -e "s/generic::fwd_byte_by_byte(start, end, |b| {/scalar(s.bytes(), $3)/" \
      -e "s/self.find_raw_impl(start, end)/''${4}_vectors::<V>(s, base, 16, $5)/" \
      -e "s/self.find_raw_sse2(start, end)/''${4}_vectors::<S>(s, base, 16, $5)/" \
      -e "s/self.find_raw_avx2(start, end)/''${4}_vectors::<A>(s, base, 32, $5)/"; echo '}'; } > "$out/$2_$4.rs"
  }
  x86_wrapper '161,185p' sse2 'n1, n1' one n1
  x86_wrapper '525,549p' sse2 'n1, n2' two 'n1, n2'
  x86_wrapper '184,218p' avx2 'n1, n1' one n1
  x86_wrapper '659,693p' avx2 'n1, n2' two 'n1, n2'
  # Compile-time and runtime availability gates become named boolean inputs.
  { echo '{'; sed -n '87,108p' "$x86/avx2/memchr.rs" | sed \
    -e 's/#\[cfg(not(target_feature = "sse2"))\]/if !sse2/; s/#\[cfg(target_feature = "sse2")\]/else/' \
    -e 's/#\[cfg(target_feature = "avx2")\]/if compiled_avx2/; s/#\[cfg(not(target_feature = "avx2"))\]/else/' \
    -e 's/#\[cfg(feature = "std")\]/if std/; s/#\[cfg(not(feature = "std"))\]/else/' \
    -e 's/std::is_x86_feature_detected!("avx2")/std_features::reported(features,cpu,false)/'; echo '}'; } > "$out/x86_avx2_available.rs"
  { echo '{'; sed -n '115,116p;121,124p;126p;128,129p;131,132p;134,136p' "$x86/memchr.rs" | sed \
    -e 's/#\[cfg(not(target_feature = "sse2"))\]/if !sse2/; s/#\[cfg(target_feature = "sse2")\]/else/' \
    -e 's/avx2::memchr::.*::is_available()/avx2/; s/sse2::memchr::.*::is_available()/sse2/' \
    -e 's/find_avx2 as RealFn/X86::Avx2/; s/find_sse2 as RealFn/X86::Sse2/; s/find_fallback as RealFn/X86::Portable/'; echo '}'; } > "$out/x86_detect.rs"

  cache="$x86/memchr.rs"
  expect_source "$cache" 72 'type Fn = *mut ();'
  expect_source "$cache" 73 'type RealFn = $fnty;'
  expect_source "$cache" 144 'fun($($needle),+, $hay_start, $hay_end)'
  expect_source "$cache" 154 '$($needle),+,'
  expect_source "$cache" 155 '$hay_start,'
  expect_source "$cache" 156 '$hay_end,'
  expect_source "$cache" 183 'unsafe fn(u8, *const u8, *const u8) -> Option<*const u8>,'
  expect_source "$cache" 230 'unsafe fn(u8, u8, *const u8, *const u8) -> Option<*const u8>,'
  sed -n '74s/.*static FN: AtomicPtr<()> = AtomicPtr::new(\([a-z0-9_]*\) as Fn);/C::new(C::erase(\1))/p' "$cache" |
    sed -e 's/\<detect\>/X86::Detect/; s/\<find_sse2\>/X86::Sse2/; s/\<find_avx2\>/X86::Avx2/; s/\<find_fallback\>/X86::Portable/' > "$out/x86_cache_init.rs"
  sed -n '138s/.*FN.store(\([a-z0-9_]*\) as Fn, Ordering::Relaxed);/cache.store(C::erase(\1))/p' "$cache" |
    sed 's/\<detect\>/X86::Detect/' > "$out/x86_cache_store.rs"
  { echo '{'; sed -n '152s/FN.load(Ordering::Relaxed)/cache.load()/p;
      153s/core::mem::transmute::<Fn, RealFn>(\([a-z0-9_]*\))(/C::restore(\1)/p' "$cache"; echo '}'; } > "$out/x86_cache_load.rs"

  vector=$src/vector.rs
  echo "9b104d0bda9b8e18b10c41633513637af84346282bf113f3be3813725605fe31  $vector" | sha256sum --check --strict
  for line in 202 251 300; do
    expect_source "$vector" "$line" 'const ALIGN: usize = Self::BYTES - 1;'
  done
  expect_source "$vector" 299 'const BYTES: usize = 16;'
  expect_source "$vector" 300 'const ALIGN: usize = Self::BYTES - 1;'
  expect_source "$vector" 313 'Self::load_unaligned(data)'
  # Little-endian reinterprets preserve register bits. The narrowed output
  # is one 64-bit word, so lane zero extraction preserves that payload.
  { echo '{'; sed -n '324,327p' "$vector" | sed \
    -e 's/vreinterpretq_u16_u8(self)/bits/' \
    -e 's/vshrn_n_u16(/I::vshrn_n_u16(/' \
    -e 's/vreinterpret_u64_u8(mask)/mask/' \
    -e 's/vget_lane_u64(asu64, 0)/asu64/'; echo scalar64; echo '}'; } > "$out/neon_movemask_word.rs"
  sed -n '328s/NeonMoveMask(\(.*\))/\1/p' "$vector" > "$out/neon_movemask_pack.rs"
  sed -n '395p' "$vector" > "$out/neon_mask_offset_word.rs"
  sed -n '408p' "$vector" > "$out/neon_mask_any.rs"
  sed -n '423s/NeonMoveMask(\(.*\))/\1/p' "$vector" > "$out/neon_mask_or.rs"
  sed -n '455p' "$vector" > "$out/neon_mask_first.rs"

  sed -n '306s/vdupq_n_u8(byte)/I::vdupq_n_u8(needle)/p' "$vector" > "$out/neon_splat.rs"
  sed -n '318s/vld1q_u8(data)/I::vld1q_u8(s, at)/p' "$vector" > "$out/neon_load.rs"
  sed -n '345s/vceqq_u8(self, vector2)/I::vceqq_u8(self.0, vector2)/p' "$vector" > "$out/neon_cmpeq.rs"
  sed -n '355s/vorrq_u8(self, vector2)/self.0 | other.0/p' "$vector" > "$out/neon_or.rs"
  { echo '{'; sed -n '366s/vreinterpretq_u64_u8(vpmaxq_u8(self, self))/I::vpmaxq_u8(bits, bits)/p' "$vector"; echo low; echo '}'; } > "$out/neon_pairword.rs"
  sed -n '367s/vgetq_lane_u64(low, 0)/(low as u64)/p' "$vector" > "$out/neon_pair_nonzero.rs"
  # Both x86 widths use the same proof where the wrappers agree after
  # renaming the width-specific register instruction and pointer type.
  expect_source "$vector" 201 'const BYTES: usize = 16;'
  expect_source "$vector" 202 'const ALIGN: usize = Self::BYTES - 1;'
  expect_source "$vector" 250 'const BYTES: usize = 32;'
  expect_source "$vector" 251 'const ALIGN: usize = Self::BYTES - 1;'
  dense_leaf() {
    leaf() {
      sed -n "$1"p "$vector" | sed -E '
        s/_mm(256)?_/I::/; s/_si(128|256)/_si/;
        s/data as \*const __m(128|256)i/s, at/;
        s/SensibleMoveMask\((.*)\)/\1/;
        s/\(self, vector2\)/(self.0, vector2)/; s/\(self\)/(self.0)/;
        s/\<byte\>/needle/g'
    }
    sse=$(leaf "$1")
    avx=$(leaf "$2")
    if [ "$sse" != "$avx" ]; then
      echo "$vector:$1 and $2 disagree after instruction renaming" >&2
      exit 1
    fi
    printf '%s\n' "$sse" > "$out/x86_$3.rs"
  }
  dense_leaf 208 257 splat
  dense_leaf 213 262 aligned
  dense_leaf 218 267 unaligned
  dense_leaf 223 272 movemask
  dense_leaf 228 277 eq
  dense_leaf 238 287 or
  sed -n '64s/\.has_non_zero()/\.any()/p' "$vector" > "$out/x86_any_lane.rs"
  sed -n '133p' "$vector" > "$out/x86_mask_offset.rs"
  sed -n '147p' "$vector" > "$out/x86_mask_any.rs"
  sed -n '162s/SensibleMoveMask(\(.*\))/\1/p' "$vector" > "$out/x86_mask_or.rs"
  sed -n '178p' "$vector" > "$out/x86_mask_first.rs"

  # The build's Rust standard library selects this detector for native x86_64.
  cd ${rustLibSrc}
  expect_source std/src/lib.rs 732 'pub use std_detect::is_x86_feature_detected;'
  cd std_detect/src/detect
  expect_source os/x86.rs 28 'let mut value = cache::Initializer::default();'
  expect_source os/x86.rs 45 'let vendor_id: [[u8; 4]; 3] = [ebx.to_ne_bytes(), edx.to_ne_bytes(), ecx.to_ne_bytes()];'
  expect_source os/x86.rs 46 'let vendor_id: [u8; 12] = unsafe { mem::transmute(vendor_id) };'
  expect_source mod.rs 45 'any(target_arch = "x86", target_arch = "x86_64") => {'
  expect_source mod.rs 47 '#[path = "os/x86.rs"]'
  expect_source mod.rs 90 'cache::test(x as u32)'
  expect_source macros.rs 198 '$crate::detect::check_for($crate::detect::Feature::$feature)'
  expect_source arch/x86.rs 156 '@FEATURE: #[stable(feature = "simd_x86", since = "1.27.0")] avx2: "avx2";'
  { echo 'verus! { #[allow(non_upper_case_globals)] impl Feature {'
    sed -En 's/^[[:space:]]*@FEATURE: #\[.*\] ([a-z0-9_]+):.*/\1/p' arch/x86.rs |
      awk '{print "const " $1 ": u32 = " NR-1 ";"}'
    echo '} }'
  } > "$out/std_features.rs"
  { echo '{'
    sed -n '28,334p' os/x86.rs | sed -E '
      1s/cache::Initializer::default\(\)/Initializer(0)/;
      /let mut enable = \|r, rb, f\|/,+6d;
      /let vendor_id: \[\[u8; 4\]; 3\]/d;
      s/let vendor_id: \[u8; 12\] = unsafe \{ mem::transmute\(vendor_id\) \}/let vendor_id = cpu.vendor(ebx, ecx, edx)/;
      s/\*b"AuthenticAMD"/0/; s/\*b"HygonGenuine"/1/; s/\*b"GenuineIntel"/2/;
      s/cfg!\(target_env = "sgx"\)/sgx/;
      s/__cpuid_count\(/cpu.cpuid(/g; s/__cpuid\(([^)]*)\)/cpu.cpuid(\1, 0)/g;
      s/unsafe \{ _xgetbv\(([0-9]+)\) \}/cpu.xgetbv(\1)/;
      s/bit::test\(/test_cpu_bit(/; s/proc_info_ecx as usize/proc_info_ecx as u64/g; s/extended_features_ecx as usize/extended_features_ecx as u64/g; s/enable\(/enable(\&mut value, /'
    echo '}'
  } > "$out/std_detect.rs"
  { echo '{'; sed -n '93,97p' os/x86.rs | sed 's/bit::test/test_cpu_bit/; s/r as usize/r as u64/'; echo '}'; } > "$out/std_enable.rs"
  sed -n '8s/1 <</1u64 <</p' bit.rs > "$out/std_cpu_bit.rs"
  sed -n '11p' cache.rs > "$out/std_set.rs"
  sed -n '17p' cache.rs > "$out/std_test.rs"
  sed -n '23p' cache.rs > "$out/std_unset.rs"
  sed -n '78s/core::mem::size_of::<usize>()/8/p' cache.rs | sed -E 's/^[^=]*= (.*);/\1/' > "$out/std_cell_capacity.rs"
  sed -n '79s/Cache::CAPACITY/CAPACITY/; 79s/: usize/: u64/p' cache.rs | sed -E 's/^[^=]*= (.*);/\1/; s/1 <</1u64 <</' > "$out/std_cell_mask.rs"
  sed -n '80s/Cache::CAPACITY/CAPACITY/; 80s/1usize/1u64/; 80s/: usize/: u64/p' cache.rs | sed -E 's/^[^=]*= (.*);/\1/' > "$out/std_cell_flag.rs"
  sed -n '85s/.*AtomicUsize::new(\(.*\)))/C::new(\1)/p' cache.rs > "$out/std_cell_new.rs"
  { echo '{'; sed -n '91,92p' cache.rs | sed 's/self.0.load(Ordering::Relaxed)/cache.load()/'
    echo '}'; } > "$out/std_cell_read.rs"
  sed -n '99s/self.0.store(\(.*\), Ordering::Relaxed);/\1/p' cache.rs | sed 's/Cache::INITIALIZED_BIT/INITIALIZED_BIT/' > "$out/std_cell_write.rs"
  sed -n '162s/.*CACHE\[0\].initialize(\(.*\));/\1/p' cache.rs | sed 's/usize/u64/; s/Cache::MASK/mask/' > "$out/std_cell_payload.rs"
  { echo '{'; sed -n '195,201p' cache.rs | sed 's/Cache::CAPACITY/CAPACITY/g'
    echo '(relative_bit, idx)'; echo '}'; } > "$out/std_cell_index.rs"
  expect_source cache.rs 65 'static CACHE: [Cache; 3] = [Cache::uninitialized(), Cache::uninitialized(), Cache::uninitialized()];'
  expect_source cache.rs 154 'do_initialize(value);'
  expect_source cache.rs 155 'value'
  expect_source cache.rs 178 'initialize(super::os::detect_features())'
  expect_source cache.rs 202 'CACHE[idx].test(relative_bit).unwrap_or_else(|| detect_and_initialize().test(bit))'

''
