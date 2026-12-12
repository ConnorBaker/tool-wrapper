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
  block '^    fn discard[(]' '^    }' "$output" > discard
  block '^fn close_stage[(]' '^}' "$output" > close
  block '^    fn retire[(]' '^    }' "$output" > retire
  block '^impl producer::Runner for &Tool [{]$' '^}' "$process" > runner
  sha256sum --check --strict <<'HASHES'
  25912f1c1aba36dade91fe4627c18faf212b2795f5f26bc117bff69d156910a7  new
  2ac8462d557d5ad05112f4eeaf0fd5c6409b0d1de722d5bb507742c30e04445c  path
  9efd3f49f2876a770d57c3eab337acd4e272a0b707e3a277685f8eedebecc6d2  publish
  b6b23304658aa3cf043689e829eb5b3616825d8d989f3e54cfa9ef6d99077c7d  produce
  0a43a6e68d251e668a60a743e100f1614c0b59cb0a250abe01d1c1f4dbe51f8f  tool
  3c767b3343291cf0598ec60e8f1230b108c4bb21ccef5bd8eb2b44e99500a0d0  owner_scope
  4e23aa30ea4852ce14e4452ee642b2f82000604e9d207685c919ea2f8ca3722c  discard
  397896d94665da7f114fd97cfbdb5d0914197a3676b4f554581e3cb8a12d3bc2  close
  ef7e6de8bbd73dfa64d42cbefdf2491790b2a783719fc8a3e05ab7577e5938c0  retire
  e9074b1da456dbf058ef01443f028a336173b6bf744da1883eff43148bb73a1a  runner
  HASHES
  grep -Fxq 'pub struct PendingOutput(reservation::Reserved<PathBuf, TempDir>);' "$output"
  grep -Fxq '    pub _directory: D,' "$reservation"
  test "$(block '^    fn release_scratch[(]&mut self, scratch: Self::Scratch[)]' '^    }' "$output" | body)" = '        drop(scratch);'
  test "$(block '^    fn command[(]self, output: &O[)]' '^    }' "$process" | body)" = '        self(output)'
  body < close | sed 's/directory.close()/directory.close_native(actor,target)/' > "$out/close.rs"
  body < retire | sed 's/close_stage(directory)/close_native(directory,actor,target)/' > "$out/retire.rs"

  # Give the two Filesystem values their observation histories. Unix paths
  # are interpreted by their raw byte view, and the Result map by its branches.
  body < new | sed 's/reservation::reserve(\&mut Filesystem, destination.as_os_str().as_bytes()).map(Self)/match reserve_native(cwd,stat,mkdir,abi,destination) { Ok(value) => Ok(Pending(value)), Err(e) => Err(e) }/' > "$out/new.rs"
  body < path > "$out/path.rs"
  sed -n '/let outcome = publication::publish(/,/^        )/p' publish | sed \
    -e '1s/let outcome = //;$s/;$//' -e 's/\&mut Filesystem/fs/' > "$out/publish.rs"
  {
    echo '{'
    sed -n '/let cleanup = /,/^        PublishReport /p' publish | sed \
      -e 's/let cleanup = StagingCleanup::Attempted(close_stage(self.0._directory));/let (actor,reply,receipt) = close_native(self.0._directory,actor,target);\n        let cleanup = StagingCleanup::Attempted(reply);/' \
      -e 's/^        PublishReport { outcome, cleanup }$/        (PublicationReport { outcome, cleanup },actor,verus_exec_expr!(Ghost((closed,receipt@))))/'
    echo '}'
  } > "$out/publish-close.rs"
  {
    echo '{'
    sed -n '/let reply = /,/^        reply$/p' discard | sed \
      -e 's/let reply = close_stage(reserved._directory);/let (actor,reply,stage) = close_native(callback.pending.0._directory,actor,target);\n        let retired = verus_exec_expr!(Ghost((actor,stage@)));/' \
      -e 's/drop(editor);/let actor = callback.edit.drop_unused(actor);\n        proof! { let start = before.native.actor(); cleanup_retains(\&start,\&retired@.0,target,before.pending.0._directory.path@,retired@.1); native_commit::retain(\&start,\&retired@.0,\&actor); }/' \
      -e 's/^        reply$/        StageRetirement { before:verus_exec_expr!(Ghost(before)), stage:retired, reply, after:actor }/'
    echo '}'
  } > "$out/discard-stage.rs"
  sed -n 's/^    let target = reserve(reservation, input);$/native::reserve_native(cwd,stat,mkdir,abi,input)/p' owner_scope > "$out/producer-reserve.rs"
  sed -n 's/^        Err(e) => \(.*StagingCleanup::NoOwner)\),$/\1/p' owner_scope > "$out/reservation-rejected.rs"
  sed -n 's/^        Ok(reserved) => match build.command(\([^)]*\)) {$/build(mkdir,command,\1)/p' owner_scope > "$out/producer-build.rs"
  sed -n '/^            Err(e) => [(]$/,/^            ),$/p' owner_scope |
    sed -e '1s/^ *Err(e) => //' -e '$s/,$//' \
      -e 's/resources.retire(reserved._directory)/reply/' > "$out/builder-rejected.rs"
  block '^                    Err[(][(]report, reply[)][)] => [{]' '^                    }' owner_scope | body | sed '/proof!/d' > "$out/producer-rejected.rs"
  block '^                    Ok[(][(]reserved, editor[)][)] => [{]' '^                    }' owner_scope > producer-authorized
  sed -n '/let published = publication::publish(/,/^ *);$/p' producer-authorized |
    sed -e '1s/let published = //' -e 's/&reserved\./\&self.0./g' -e 's/reserved\.mode/self.0.mode/' \
      -e 's/editor,$/edit,/' -e '$s/;$//' | tr -d '[:space:]' > producer-publication
  tr -d '[:space:]' < "$out/publish.rs" | cmp - producer-publication
  test "$(sed -n '/let cleanup =/,/resources.retire(/p' producer-authorized | tr -d '[:space:]')" = \
    'letcleanup=StagingCleanup::Attempted(resources.retire(reserved._directory));'
  {
    echo '{'
    sed -n '/let outcome = match published {/,/(outcome, cleanup)/p' producer-authorized
    echo '}'
  } > "$out/producer-authorized.rs"
  sed -n '/^    PublicationReport { outcome, cleanup }$/p' owner_scope > "$out/producer-report.rs"
  sed -n '/^    reservation::produce(/,/^    )/p' produce | sed \
    -e '/^    reservation::produce(/ { n;s/\&mut Filesystem/reservation/;n;s/\&mut Filesystem/fs/; }' \
    -e 's/\&mut tool/tool/;s/\&mut OutputCompletion/resources/;s/destination.as_os_str().as_bytes()/destination/' \
    -e 's/|staged: \&PathBuf| command(staged)/command/' > "$out/produce.rs"
  sed -n '/        |staged: \&PathBuf| command(staged),/s/.*| command(staged),/command(staged)/p' produce > "$out/build.rs"
  sed -n '/        |staged: \&PathBuf| command(staged),/{n;s/^        \(.*\),$/\1/p;}' produce > "$out/producer-scratch.rs"
  {
    echo '('
    sed -n '/^                match producer::gate(/,/^                ) {$/p' owner_scope | sed '1,3d;$d'
    echo ')'
  } > "$out/producer-gate.rs"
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
  for entry in new path publish publish-close discard-stage close retire produce build tool source operation display producer-reserve producer-build producer-scratch producer-gate reservation-rejected builder-rejected producer-rejected producer-authorized producer-report; do
    test -s "$out/$entry.rs"
  done
''
