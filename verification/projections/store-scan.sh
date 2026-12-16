# The scanner projects the borrowed file onto its existing artifact
# backing. The adapter on that backing verifies the Unix exact read.
awk '/^    fn read\(/,/^    }/' ${SOURCE}/src/nix_store.rs > read
awk '/^pub fn contains_store_hash_candidate\(/,/^}/' ${SOURCE}/src/nix_store.rs > dispatch
awk '/^    pub\(crate\) fn handle\(/,/^    }/' ${SOURCE}/src/artifact.rs > handle
mkdir -p "$out"
{
  echo '{'
  sed '1d;$d;s/self\.0\.read_exact_at(/self.read_into(/' read
  echo '}'
} > "$out/read.rs"
{
  echo '{'
  sed '1d;$d;s/\&mut PositionedFile(open.handle())/open.handle()/' dispatch
  echo '}'
} > "$out/dispatch.rs"
{
  echo '{'
  sed '1d;$d;s/self\.file/\&mut self.file/' handle
  echo '}'
} > "$out/handle.rs"
