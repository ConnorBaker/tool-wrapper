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
    sed -n '/^fn malformed(/,/^}/p' "$src" > malformed
    cmp - malformed <<'LAW'
  fn malformed() -> io::Error {
      io::Error::new(io::ErrorKind::InvalidData, "malformed ar archive")
  }
  LAW
''
