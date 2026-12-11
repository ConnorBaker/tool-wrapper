{ runCommand, src }:
runCommand "tool-wrapper-public-exec-source" { } ''
  mkdir -p "$out"
  reader=${src}/src/process.rs
  body() { sed -n "/^    $1(/,/^    }$/p" "$2" | sed '1d;$d'; }
  block() { echo 'verus_exec_expr!({'; cat; echo '})'; }
  test "$(body 'pub fn name' "$reader" | xargs)" = '&self.name'
  body 'pub fn exec' "$reader" |
    sed 's/&mut LinuxExec(Cow::Borrowed(self.name()))/\&mut io/' > "$out/tool_exec.rs"
  body 'pub fn forward' "$reader" | sed \
    -e 's/self.exec(/self.exec(kernel,/' \
    -e 's/self.vendor.as_os_str().as_bytes()/self.vendor.as_slice()/' \
    -e 's/self.argv0.as_bytes()/self.argv0.as_slice()/' \
    -e 's/caller_state()/native_invocation::load(word,permission)/' | block > "$out/forward.rs"

  sed -n '/^impl entry::Exec for LinuxExec/,/^}$/p' "$reader" > "$TMPDIR/impl.rs"
  body 'fn exec' "$TMPDIR/impl.rs" |
    sed 's/command.exec()/self.kernel.command_exec(command)/' > "$out/exec.rs"
  body 'fn release' "$TMPDIR/impl.rs" | sed \
    -e 's/command.get_program().as_bytes().to_vec()/copy_word(command.program_bytes())/' \
    -e 's/drop(command)/self.kernel.drop_command(command)/' | block > "$out/release.rs"
  body 'fn report' "$TMPDIR/impl.rs" | sed \
    -e 's/\&self.0, OsStr::from_bytes(\&program)/\&mut self.kernel, self.name, program.as_slice()/' \
    -e 's/;[[:space:]]*$//' > "$out/report.rs"
  grep -Fxq '        inputs.attach(self);' "$reader"
  reader=${src}/src/files.rs
  grep -Fxq '        unsafe { self.pre_exec(hook::callback(hook, LinuxDescriptors)) };' "$reader"
  body 'pub(crate) fn attach' "$reader" |
    sed 's/\&self.0/\&inputs.0/; s/;$//' > "$out/attach.rs"
  reader=${src}/src/files/hook.rs
  grep -Fxq '    move || installed.enable()' "$reader"
  {
    body 'fn drop' "$reader" |
      sed 's/let _ =/let receipt =/; s/self.hook/hook/; s/\&mut self.flags/flags/'
    echo 'receipt'
  } | block > "$out/installed_drop.rs"
  for fragment in "$out"/*.rs; do test -s "$fragment"; done
''
