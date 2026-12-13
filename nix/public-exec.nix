{ runCommand, src }:
runCommand "tool-wrapper-public-exec-source" { } ''
  mkdir -p "$out"
  reader=${src}/src/process.rs
  body() { sed -n "/^    $1(/,/^    }$/p" "$2" | sed '1d;$d'; }
  block() { echo 'verus_exec_expr!({'; cat; echo '})'; }
  test "$(body 'pub fn name' "$reader" | xargs)" = '&self.name'
  # Borrowed Unix strings and paths expose the complete Linux byte slice.
  for field in name argv0 vendor installed_path launcher_options; do
    body "pub fn $field" "$reader" | sed 's/^        \&self\.\([a-z0-9_]*\)$/self.\1.as_slice()/' > "$out/tool_$field.rs"
  done
  body 'pub const fn new' "$reader" > "$out/prepared.rs"
  body 'pub fn with_prepared_args' "$reader" | block > "$out/with_prepared.rs"
  body 'pub fn use_installed_name' "$reader" | sed 's/self.installed.clone().into_os_string()/copy_word(self.installed.as_slice())/' | block > "$out/use_installed.rs"
  body 'pub fn set_vendor' "$reader" | block > "$out/set_vendor.rs"
  body "pub fn command_from<'a>" "$reader" |
    sed -e 's/self.vendor.as_os_str().as_bytes()/self.vendor.as_slice()/' \
      -e 's/self.argv0.as_bytes()/self.argv0.as_slice()/' \
      -e 's/caller_state()/native_invocation::load(word,Tracked(permission.borrow()))/' \
      -e 's/args.into_iter()/observe(args,word,permission,received)/' | block > "$out/tool_command_from.rs"
  body 'pub fn command' "$reader" |
    sed 's/self.command_from(command_words::borrowed(args))/self.command_from(word,permission,Already(words),\&mut received)/' > "$out/tool_command.rs"
  body 'pub fn exec' "$reader" |
    sed 's/entry::overlay/attempt/;s/&mut LinuxExec(Cow::Borrowed(self.name()))/\&mut io/' > "$out/tool_exec.rs"
  body 'pub fn forward' "$reader" | sed \
    -e 's/self.exec(/self.exec(kernel,self.finish_command(identity,Ghost(capture),Ghost(words),/' \
    -e 's/^        ))$/        )))/' \
    -e 's/self.vendor.as_os_str().as_bytes()/self.vendor.as_slice()/' \
    -e 's/self.argv0.as_bytes()/self.argv0.as_slice()/' \
    -e 's/caller_state()/native_invocation::load(word,permission)/' | block > "$out/forward.rs"

  sed -n '/^impl entry::Exec for LinuxExec/,/^}$/p' "$reader" > "$TMPDIR/impl.rs"
  body 'fn exec' "$TMPDIR/impl.rs" |
    sed 's/command.exec()/command_exec(\&mut io.kernel,command)/' > "$out/exec.rs"
  # Rust resumes this continuation only when CommandExt::exec returns.
  test "$(sed -n '/^pub(super) fn overlay</,/^}$/p' "${src}/src/process/entry.rs" | sed '1d;$d')" = '    let error = io.exec(&mut command);
      after_failure(io, command, error)'
  sed -n '/^impl entry::ExecFailure for LinuxExec/,/^}$/p' "$reader" > "$TMPDIR/impl.rs"
  # The static command owns no descriptors. Moving it into the release
  # scope models drop because only the saved program is returned from there.
  body 'fn release' "$TMPDIR/impl.rs" |
    sed 's|; //.*|;|; s/command.get_program().as_bytes().to_vec()/copy_word(command.get_program())/' > "$TMPDIR/release"
  test "$(tail -2 "$TMPDIR/release")" = '        drop(command);
          program'
  sed 's/drop(command)/let _released = command/' "$TMPDIR/release" | block > "$out/release_empty.rs"
  sed -e 's/command.get_program()/command.program_word()/' \
    -e 's/drop(command)/drop_command(\&mut self.kernel,command)/' "$TMPDIR/release" | block > "$out/release.rs"
  body 'fn report' "$TMPDIR/impl.rs" | sed \
    -e 's/\&self.0, OsStr::from_bytes(\&program)/\&mut self.kernel, self.name, program.as_slice()/' \
    -e 's/;[[:space:]]*$//' > "$out/report.rs"
  grep -Fxq '        inputs.attach(self);' "$reader"
  reader=${src}/src/files.rs
  sed -n '/^    pub(crate) fn apply_args(/,/^    }$/p' "$reader" |
    sed '1,/^    ) {$/d;$d;s/crate::process::command_words/command_words/;
      s/prepared.map(|value| (value.args, value.inputs.0))/prepared.map(parts)/' | block > "$out/apply_args.rs"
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
