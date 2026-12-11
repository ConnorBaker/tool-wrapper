{ runCommand }:
runCommand "linux-report-cli" { } ''
  mkdir -p "$out"
  app=${../src/process.rs}
  awk '/^    pub fn into_cli_status\(/,/^    }/' "$app" |
    sed -e '1c\{' -e '$c\}' \
      -e 's/(self, \&mut LinuxExit, \&mut ReportLaunchFailure)/(report, exit, diagnostic)/' \
      > "$out/entry.rs"

  # Lower writeln!(stderr.lock(), "prefix{error}") to the writer contract.
  sed -n '/^impl completion::LaunchDiagnostic for ReportLaunchFailure /,/^}/p' "$app" |
    awk '/^    fn report\(/,/^    }/' |
    sed -e '1c\{' -e '$c\}' \
      -e '/^        let _ = writeln!($/d' \
      -e '/^            io::stderr().lock(),$/d' \
      -e 's/^            "\(.*\){error}"$/        self.writer.stderr(b"\1", error);/' \
      -e '/^        );$/d' > "$out/writer.rs"
  test -s "$out/entry.rs"
  test -s "$out/writer.rs"
''
