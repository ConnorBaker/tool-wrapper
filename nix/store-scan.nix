{ runCommand }:
runCommand "native-store-scan-branches" { } ''
  # State for the proof of the Unix file adapter represents the same borrowed
  # file. Only the mutable proof receiver and exact-read call are introduced.
  awk '/^    fn read\(/,/^    }/' ${../src/nix_store.rs} > read
  awk '/^pub fn contains_store_hash_candidate\(/,/^}/' ${../src/nix_store.rs} > dispatch
  awk '/^    pub const fn size\(/,/^    }/' ${../src/artifact.rs} > size
  awk '/^    pub\(crate\) fn handle\(/,/^    }/' ${../src/artifact.rs} > handle
  mkdir -p "$out"
  {
    echo '{'
    sed '1d;$d;s/self\.0\.read_exact_at(/exact::exact(\&mut self.0, /' read
    echo '}'
  } > "$out/read.rs"
  {
    echo '{'
    sed '1d;$d;s/\&mut PositionedFile(open.handle())/open.handle()/' dispatch
    echo '}'
  } > "$out/dispatch.rs"
  {
    echo '{'
    sed '1d;$d' size
    echo '}'
  } > "$out/size.rs"
  {
    echo '{'
    sed '1d;$d;s/self\.file/\&mut self.file/' handle
    echo '}'
  } > "$out/handle.rs"
''
