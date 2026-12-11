set -eu
cd "$1"
out=$2
sha256sum --check <<'HASHES'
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
  sed 's/self.base.try_reserve(/set_reserve(buckets, data, /' > "$out/std_set_reserve.rs"
body '3081,3088p' std/src/collections/hash/map.rs |
  sed 's/hashbrown::TryReserveError::/Failure::/g;s/TryReserveErrorKind::/Failure::/g;s/, non_exhaustive: ()//;s/\.into()//' > "$out/std_reserve_error.rs"
body '661p' "$brown/set.rs" |
  sed 's/self.map.try_reserve(/map_reserve(buckets, data, /' > "$out/brown_set_reserve.rs"
body '1132,1133p' "$brown/map.rs" |
  sed 'N;s/self.table\n.*\.try_reserve(additional, make_hasher::<_, V, S>(\&self.hash_builder))/raw_reserve(buckets, data, additional)/;P;D' > "$out/brown_map_reserve.rs"
body '929,935p' "$brown/raw.rs" |
  sed 's/self.table.growth_left/room/;s/unsafe { self.reserve_rehash(additional, hasher, Fallibility::Fallible) }/reserve_rehash(buckets, data, additional, items, room, bucket_mask)/' > "$out/raw_reserve.rs"
body '183,190p' "$brown/raw.rs" > "$out/bucket_capacity.rs"
body '2752,2792p' "$brown/raw.rs" |
  sed 's/self.items/items/;s/fallibility.capacity_overflow()/Failure::CapacityOverflow/;s/self.bucket_mask/bucket_mask/;
    s/unsafe {/\{/;s/self.rehash_in_place(hasher, layout.size, drop)/buckets.rehash(data)/;
    s/self.resize_inner(/buckets.resize_buckets(data,/;
    /^[[:space:]]*alloc,$/d; s/^\([[:space:]]*usize::max.*\),$/\1/;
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
