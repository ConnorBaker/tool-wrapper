{ runCommand, src }:
runCommand "public-publication-branches" { } ''
  output=${src}/src/output.rs
  process=${src}/src/process.rs
  reservation=${src}/src/output/reservation.rs
  mkdir -p "$out"

  block() { awk -v start="$1" -v end="$2" '$0 ~ start { active=1 } active { print } active && $0 ~ end { exit }' "$3"; }
  body() { sed '1d;$d'; }
  block '^    pub fn new[(]destination:' '^    }' "$output" > new
  block '^    pub fn path[(]' '^    }' "$output" > path
  block '^    pub fn publish[(]' '^    }' "$output" > publish
  block '^pub[(]crate[)] fn produce[(]' '^}' "$output" > produce
  block '^    pub fn publish_output[(]' '^    }' "$process" > tool
  block '^pub[(]super[)] fn produce<A,' '^}' "$reservation" > owner_scope
  sha256sum --check <<'HASHES'
  25912f1c1aba36dade91fe4627c18faf212b2795f5f26bc117bff69d156910a7  new
  2ac8462d557d5ad05112f4eeaf0fd5c6409b0d1de722d5bb507742c30e04445c  path
  c21443eb3a1b85399443496d41c3c566d480f34d280e4eb3ab153012d69dc5fe  publish
  4d290be34a50d0c208acd17741d24bd18feee9b545352f164222bdde0cf3975b  produce
  ad0d5064f161ad5c127f277124ba2f2cefa58365fca635213673248fdb4d55ad  tool
  114cb970e0ec99ae865097b017f295fc25dbf4089451a5d155d0d00a791ae7a2  owner_scope
  HASHES
  grep -Fxq 'pub struct PendingOutput(reservation::Reserved<PathBuf, TempDir>);' "$output"
  grep -Fxq '    pub _directory: D,' "$reservation"
  block '^    fn discard[(]&mut self, callback: C[)]' '^    }' "$process" | body > discard
  test "$(cat discard)" = '        drop(callback);'
  test "$(block '^    fn release_scratch[(]&mut self, scratch: Self::Scratch[)]' '^    }' "$process" | body)" = '        drop(scratch);'
  sed 's/drop(callback);/retire_capture(callback)/' discard > "$out/discard-stage.rs"
  test "$(block '^    fn command[(]self, output: &O[)]' '^    }' "$process" | body)" = '        self(output)'

  # Give the two Filesystem values their observation histories. Unix paths
  # are interpreted by their raw byte view, and the Result map by its branches.
  body < new | sed 's/reservation::reserve(\&mut Filesystem, destination.as_os_str().as_bytes()).map(Self)/match reservation::reserve(fs, destination) { Ok(value) => Ok(Pending(value)), Err(e) => Err(e) }/' > "$out/new.rs"
  body < path > "$out/path.rs"
  sed -n '/^        publication::publish(/,/^        )/p' publish | sed 's/\&mut Filesystem/fs/' > "$out/publish.rs"
  sed -n '/^    reservation::produce(/,/^    )/p' produce | sed \
    -e '/^    reservation::produce(/ { n;s/\&mut Filesystem/reservation/;n;s/\&mut Filesystem/fs/; }' \
    -e 's/\&mut tool/tool/;s/\&mut RunCompletion/resources/;s/destination.as_os_str().as_bytes()/destination/' \
    -e 's/|staged: \&PathBuf| command(staged)/command/' > "$out/produce.rs"
  sed -n '/        |staged: \&PathBuf| command(staged),/s/.*| command(staged),/command(staged)/p' produce > "$out/build.rs"
  sed -n 's/crate::output::produce(self, destination, command, edit)/produce(reservation, fs, tool, resources, destination, command, edit)/p' tool > "$out/tool.rs"

  implementation() { block "$1" '^}' "$output" | head -n -2 | tail -n +3; }
  implementation '^impl std::error::Error for PublishError' | sed 's/Self::/PublicationError::/g;s/match self {/match this {/' > "$out/source.rs"
  implementation '^impl std::fmt::Display for PublicationOperation' |
    sed -e '/use PublicationOperation::\*;/d' -e 's/f.write_str(match self {/match operation {/' -e 's/^        })$/        }/' > "$out/operation.rs"
  # Formatting the cause uses its default Display and can stop after any
  # formatter failure. Preserve the literal arguments from the real branches.
  implementation '^impl std::fmt::Display for PublishError' |
    sed -e '/use UnpublishedCause::\*;/d' -e 's/Self::/PublicationError::/g;s/match self {/match this {/' -e 's/write!(f, "{operation}: {e}")/formatted(f, Some(*operation), ": ", e)/' \
      -e 's/write!(f, "\([^"]*\){e}")/formatted(f, None, "\1", e)/g' > "$out/display.rs"
  for entry in new path publish produce build tool source operation display; do
    test -s "$out/$entry.rs"
  done
''
