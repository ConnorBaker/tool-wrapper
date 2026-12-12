{
  runCommand,
  rustPlatform,
  staticRustLibSrc,
}:
runCommand "linux-report-cli" { } ''
  mkdir -p "$out"
  app=${../src/process.rs}
  # Inline only the exact public call. Keep project(), its error return
  # and the diagnostic arm intact when lifting terminal propagation.
  test "$(awk '/^    pub fn into_cli_status\(/,/^    }/' "$app" | sed '1d;$d')" = \
    '        completion::cli_status(self, &mut LinuxExit, &mut ReportLaunchFailure)'
  sed -n '/^pub(super) fn cli_status</,/^}$/p' ${../src/process/completion.rs} |
    sed -e '1,/ -> Result<i32, D::Error> {$/c\{' \
      -e 's/Ok(propagate(io, status))/Ok(signal::propagate_restored(signals, exit, status))/' \
      -e 's/Ok(LAUNCH_FAILED)/Ok(Some(LAUNCH_FAILED))/' > "$out/entry.rs"

  # Lower writeln!(stderr.lock(), "prefix{error}") to the writer contract.
  sed -n '/^impl completion::LaunchDiagnostic for ReportLaunchFailure /,/^}/p' "$app" |
    awk '/^    fn report\(/,/^    }/' |
    sed -e '1c\{' -e '$c\}' \
      -e '/^        let _ = writeln!($/d' \
      -e '/^            io::stderr().lock(),$/d' \
      -e 's/^            "\(.*\){error}"$/        self.stderr(b"\1", error);/' \
      -e '/^        );$/d' > "$out/writer.rs"
  test -s "$out/entry.rs"
  test -s "$out/writer.rs"

  child=${../src/process/child.rs}
  method() {
    sed -n "/^    $1(/,/^    }/p" "$2" | sed -e '1c\{' -e '$c\}'
  }
  method 'pub fn into_exit_status' "$child" | sed '/^        use /d; s/std::process::ExitStatus::from_raw/ExitStatus::from_raw/' > "$out/status-into.rs"
  method 'pub fn from_exit_status' "$child" | sed '/^        use /d' > "$out/status-from.rs"
  sed -n '/^impl<E: std::fmt::Display> std::fmt::Display for ChildCleanup<E>/,/^}/p' "$app" |
    sed -n '/^    fn fmt(/,/^    }/p' | sed -e '1c\{' -e '$c\}' \
      -e 's/write!(f, "\(.*\){}", s.into_exit_status())/f.emit(b"\1", Detail::Status(s.into_exit_status()))/' \
      -e 's/f.write_str("\(.*\)")/f.emit(b"\1", Detail::Literal)/' \
      -e 's/write!(f, "\(.*\){e}")/f.emit(b"\1", Detail::Error(e))/' > "$out/cleanup.rs"

  for source in ${rustPlatform.rustLibSrc} ${staticRustLibSrc}; do
    cd "$source/std/src"
    sha256sum --check --strict <<'HASHES'
  bdb7c2b35e531e63075cf71948872388a90589aa3b40fbe2788a13c0e5c8d9d1  os/unix/process.rs
  60b9f8098002b5388531f67e305637ce22b05b8b7e9388c2a93ddca542645f3b  process.rs
  1c0f874f1835e5befa6e8bdd65450903f475248b525d3b7b5e1ce861311a21d0  sys/process/unix/unix.rs
  HASHES
  done
  grep -Fxq 'pub struct ExitStatus(imp::ExitStatus);' process.rs
  grep -Fxq 'pub struct ExitStatus(c_int);' sys/process/unix/unix.rs
  sed -n '/^impl ExitStatusExt for process::ExitStatus {/,/^}/p' os/unix/process.rs > "$TMPDIR/exit-status-ext.rs"
  method 'fn from_raw' "$TMPDIR/exit-status-ext.rs" | sed 's/process::ExitStatus::from_inner(From::from(raw))/Self::from_inner(UnixStatus::from(raw))/' > "$out/std-status-from.rs"
  method 'fn into_raw' "$TMPDIR/exit-status-ext.rs" | sed 's/\.into()$//' > "$out/std-status-into.rs"
  sed -n '/^impl AsInner<imp::ExitStatus> for ExitStatus {/,/^}/p' process.rs | method 'fn as_inner' /dev/stdin > "$out/status-inner.rs"
  sed -n '/^impl FromInner<imp::ExitStatus> for ExitStatus {/,/^}/p' process.rs | method 'fn from_inner' /dev/stdin > "$out/status-wrap.rs"
  method 'pub fn into_raw' sys/process/unix/unix.rs > "$out/unix-status-into.rs"
  sed -n '/^impl From<c_int> for ExitStatus {/,/^}/p' sys/process/unix/unix.rs | method 'fn from' /dev/stdin | sed 's/ExitStatus(a)/Self(a)/' > "$out/unix-status-from.rs"
  for fragment in "$out"/*.rs; do test -s "$fragment"; done
''
