{
  runCommand,
  rustPlatform,
  staticRustLibSrc,
}:
runCommand "tool-wrapper-archive-api-source" { } ''
    src=${../src/archive.rs}
    grep -Fxq '    assert!(header::LENGTH == size_of::<Header>() && align_of::<Header>() == 1);' "$src"
    mkdir -p "$out"
    sed -n '/^pub struct Archive</,/^}/p; /^const MAGIC_SIZE:/p' "$src" > "$out/layout.rs"
    awk '/^    pub fn open\(/ { print "{"; active = 1; next }
      active { print; if ($0 == "    }") exit }' "$src" |
      sed 's/layout::fill_buffer(\&mut read, \(.*\), \(.*\))?/observe(\&mut read, \1, \2, observed)?/;s/Self {/Archive {/g;/let mut magic =/a        proof! { assert_seqs_equal!(magic@ == Seq::new(8, |_| 0u8)); }' > "$out/open.rs"
    awk '/^    pub fn visit_headers\(/ { active = 1; next }
      active && /^    ) -> io::Result<ControlFlow/ { print "{"; body = 1; next }
      body { print; if ($0 == "    }") exit }' "$src" |
      sed 's/&mut visit,/visit,/' > "$out/headers.rs"
    body() {
      awk -v signature="$1" '$0 ~ signature { active = 1; end = $0 ~ /^    / ? "    }" : "}" }
        active && !body && /[{]$/ { print "{"; body = 1; next }
        body { print; if ($0 == end) exit }' "''${2:-$src}"
    }
    body '^    pub fn visit_thin_paths[(]' |
      sed 's/self.size/self.archive.size/g;s/self.thin/self.archive.thin/g;s/\&mut visit)/visit)/' > "$out/thin.rs"
    body '^    fn read[(]&mut self, start:' |
      sed 's/self.size/self.archive.size/g;s/malformed()/Error::Malformed/g;s/map_err(|_| Error::Malformed)/map_err(size_error)/;
          s/bytes.try_reserve_exact(\(.*\)).map_err(io::Error::other)/self.vector(\&mut bytes, \1, true).map_err(reserve_error)/;
          s/bytes.resize(\(.*\), \(.*\))/self.alloc.resize(\&mut bytes, \1, \2)/;
          s/layout::fill_buffer(\&mut self.read, \(.*\), \&mut bytes)/self.table_bytes(\1, \&mut bytes).map_err(read_error)/;
          /Ok(bytes)/i\        proof! { if size == 0 { assert(self.image().subrange(start as int,start as int) =~= bytes@); } }' > "$out/table.rs"
    body '^    fn new_seen[(]' |
      sed 's/HashSet::new()/keys::new_set(\&self.alloc)/' > "$out/new_seen.rs"
    body '^    fn remember[(]' |
      sed 's/seen.try_reserve(\(.*\)).map_err(io::Error::other)/self.reserve_key(seen, \1).map_err(key_reserve_error)/;s/seen.insert(\(.*\))/keys::insert_reserved(\&self.alloc, seen, \1)/' > "$out/remember.rs"
    body '^    fn reserve[(]' |
      sed 's/headers.try_reserve(\(.*\)).map_err(io::Error::other)/self.vector(headers, \1, false).map_err(reserve_error)/' > "$out/reserve.rs"
    body '^    fn malformed[(]&self' |
      sed 's/^        malformed()$/        Error::Malformed/' > "$out/malformed.rs"
    body '^    fn read_header[(]' |
      sed 's/\&mut self.read/\&mut self.archive.read/' > "$out/read_header.rs"
    body '^    fn len[(]self[)] -> Result<u64' > "$out/snapshot_len.rs"
    body '^    fn read_bytes_at[(]self' |
      sed 's/(self.table.start, \&self.table.bytes)/self.table/;s/\&THIN_MAGIC/self.magic/' > "$out/snapshot_read.rs"

    # Keep addresses on the two returned ranges through the selected callback.
    # The table input is the retained Vec's borrowed byte slice.
    body '^pub[(]super[)] fn table_path[(]' ${../src/archive/index.rs} |
      sed '/^    proof! {$/,/^    }$/d;s/table\.bytes/table/g;
        s/let name = \&table\[\(.*\)\];/let name = slice_index::<V>(table,\1)?;/;
        s/name.contains(/name.bytes().contains(/' > "$out/table_path.rs"
    body '^pub[(]super[)] fn path<' ${../src/archive/index.rs} |
      sed 's/table_path(/table_path::<V>(/;s/^        \&entry\.raw\[\(.*\)\]$/        slice_index::<V>(\&entry.raw,\1)?/;
        s/equal(name,/equal(name.bytes(),/' > "$out/path.rs"
    body '^fn resolve<' ${../src/archive/thin.rs} |
      sed 's/index::table_path(/table_path::<V>(/;s/index::path(/path::<V>(/' > "$out/resolve.rs"
    body '^fn visit_path<' ${../src/archive/thin.rs} > "$out/visit_path.rs"
    body '^fn dispatch<' ${../src/archive/thin.rs} |
      sed -n '/^        if header.visit {$/,/^        }$/p' |
      sed '1c{
        /^            proof_decl!/d;/^            proof! {$/,/^            }$/d;
        s/resolve(/resolve::<V,O>(/;
        $c true\n}' > "$out/deliver.rs"

    body '^    pub const fn date[(]' |
      sed 's/header::date(self.fields).trim_ascii()/trim_ascii(header::date(self.fields))/' > "$out/date.rs"
    bash ${./archive-hash.sh} ${rustPlatform.rustLibSrc} "$out"
    mkdir -p static
    bash ${./archive-hash.sh} ${staticRustLibSrc} "$PWD/static"
    for fragment in static/*.rs; do cmp "$fragment" "$out/$(basename "$fragment")"; done

    core=${rustPlatform.rustLibSrc}/core/src
    sha256sum --check --strict <<EOF
  f34e8785b3bcfee8f9e8bc2139f7ab32f708ce0b02c72ded773b13f095212875  $core/slice/ascii.rs
  eb06b0b1ad4d9de07a6246957c4407c2f6f1e0db9460a85ad5833dfbf03c253b  $core/num/mod.rs
  EOF
    {
      echo '{'
      sed -n '1162p' "$core/num/mod.rs" | sed 's/\*self/byte/'
      echo '}'
    } > "$out/ascii_space.rs"
    trim="$core/slice/ascii.rs"
    {
      echo '{'
      sed -n '248,258p' "$trim" | sed '
        s/= self;/= input;/;
        /while let \[first, rest @ \.\.\] = bytes {/c\
            #[verus_spec(\
                invariant bytes.len() <= input.len(), bytes@ == input@.skip(input.len() as int - bytes.len()),\
                    forall|i:int| 0 <= i < input.len()-bytes.len() ==> header::space(#[trigger] input@[i]),\
                ensures bytes.len() == 0 || !header::space(bytes@[0]),\
                decreases bytes.len(),\
            )]\
            while bytes.len() > 0 {\
                let first = bytes[0];\
                let rest = \&bytes[1..];
        s/first.is_ascii_whitespace()/ascii_space(first)/;
        /bytes = rest;/i\
                proof! { assert(rest@ =~= input@.skip(input.len() as int - rest.len())); }'
      echo '}'
    } > "$out/trim_ascii_start.rs"
    {
      echo '{'
      sed -n '281,291p' "$trim" | sed '
        s/= self;/= input;/;
        /while let \[rest @ \.\., last\] = bytes {/c\
            #[verus_spec(\
                invariant bytes.len() <= input.len(), bytes@ == input@.take(bytes.len() as int),\
                    forall|i:int| bytes.len() <= i < input.len() ==> header::space(#[trigger] input@[i]),\
                ensures bytes.len() == 0 || !header::space(bytes@[bytes.len()-1]),\
                decreases bytes.len(),\
            )]\
            while bytes.len() > 0 {\
                let last = bytes[bytes.len()-1];\
                let rest = \&bytes[..bytes.len()-1];
        s/last.is_ascii_whitespace()/ascii_space(last)/;
        /bytes = rest;/i\
                proof! { assert(rest@ =~= input@.take(rest.len() as int)); }'
      echo '}'
    } > "$out/trim_ascii_end.rs"
    {
      echo '{'
      sed -n '315p' "$trim" | sed '
        s/self.trim_ascii_start().trim_ascii_end()/let suffix = trim_ascii_start(input); let result = trim_ascii_end(suffix);/;
        a\
            proof! {\
                let lo = input.len() as int - suffix.len();\
                let hi = lo + result.len();\
                assert(date_span(input@,lo,hi));\
                assert(result@ =~= input@.subrange(lo,hi));\
            }\
            result'
      echo '}'
    } > "$out/trim_ascii.rs"
    body "^    fn parse<'a>[(]" > parse
    cmp parse - <<'LAW'
  {
          ArchiveFile::parse(Snapshot {
              size,
              headers,
              table,
          })
          .ok()
      }
  LAW
    cat > "$out/parse.rs" <<'LAW'
  { object::parse_snapshot(size, &THIN_MAGIC, headers, table, self.snapshot) }
  LAW
    sed -n '/^fn malformed(/,/^}/p' "$src" > malformed
    cmp - malformed <<'LAW'
  fn malformed() -> io::Error {
      io::Error::new(io::ErrorKind::InvalidData, "malformed ar archive")
  }
  LAW
''
