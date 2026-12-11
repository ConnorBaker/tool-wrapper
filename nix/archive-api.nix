{ runCommand }:
runCommand "tool-wrapper-archive-api-source" { } ''
    src=${../src/archive.rs}
    mkdir -p "$out"
    sed -n '/^pub struct Archive</,/^}/p; /^const MAGIC_SIZE:/p' "$src" > "$out/layout.rs"
    awk '/^    pub fn open\(/ { print "{"; active = 1; next }
      active { print; if ($0 == "    }") exit }' "$src" |
      sed 's/read(\(.*\), \(.*\))?/observe(\&mut read, \1, \2, observed)?/;s/Self {/Archive {/g;/let mut magic =/a        proof! { assert_seqs_equal!(magic@ == Seq::new(8, |_| 0u8)); }' > "$out/open.rs"
    awk '/^    pub fn visit_headers\(/ { active = 1; next }
      active && /^    ) -> io::Result<ControlFlow/ { print "{"; body = 1; next }
      body { print; if ($0 == "    }") exit }' "$src" |
      sed 's/&mut visit,/visit,/' > "$out/headers.rs"
    body() {
      awk -v signature="$1" '$0 ~ signature { active = 1 }
        active && !body && /[{]$/ { print "{"; body = 1; next }
        body { print; if ($0 == "    }") exit }' "$src"
    }
    body '^    pub fn visit_thin_paths[(]' |
      sed 's/self.size/self.archive.size/g;s/self.thin/self.archive.thin/g;s/\&mut visit)/visit)/' > "$out/thin.rs"
    body '^    fn read[(]&mut self, start:' |
      sed 's/self.size/self.archive.size/g;s/malformed()/Error::Malformed/g;
          s/bytes.try_reserve_exact(\(.*\)).map_err(io::Error::other)/self.alloc.vector(\&mut bytes, \1, true).map_err(reserve_error)/;
          s/bytes.resize(\(.*\), 0)/self.alloc.resize_zeroed(\&mut bytes, \1)/;
          s/(self.read)(\(.*\), \&mut bytes)/self.table_bytes(\1, \&mut bytes).map_err(read_error)/;
          /Ok(bytes)/i\        proof! { if size == 0 { assert(self.image().subrange(start as int,start as int) =~= bytes@); } }' > "$out/table.rs"
    body '^    fn reserve_key[(]' |
      sed 's/seen.try_reserve(\(.*\)).map_err(io::Error::other)/self.alloc.keys(seen, \1).map_err(reserve_error)/' > "$out/reserve_key.rs"
    body '^    fn reserve[(]' |
      sed 's/headers.try_reserve(\(.*\)).map_err(io::Error::other)/self.alloc.vector(headers, \1, false).map_err(reserve_error)/' > "$out/reserve.rs"
    body '^    fn read_header[(]' |
      sed 's/\&mut self.read/\&mut self.archive.read/' > "$out/read_header.rs"
    body '^    fn len[(]self[)] -> Result<u64' > "$out/snapshot_len.rs"
    body '^    fn read_bytes_at[(]self' |
      sed 's/(self.table.start, \&self.table.bytes)/self.table/;s/\&THIN_MAGIC/self.magic/' > "$out/snapshot_read.rs"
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
