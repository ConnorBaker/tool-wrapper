{ runCommand }:
runCommand "tool-wrapper-native-parent" { } ''
  mkdir -p "$out"
  parent=${../src/process/linux.rs}
  files=${../src/files.rs}
  # Keep the production registration of the supervisor callback. Its actual
  # returning child body is checked by the pinned pre-exec refinement.
  sed -n '/^impl launch::Parent for LinuxLaunch/,/^}/p' "$parent" > "$TMPDIR/parent"
  sed -n '/^    fn attach_lease(/,/^    }/p' "$TMPDIR/parent" |
    sed '1d;$d;s/crate::files::inheritance::attach_lease(\&mut crate::files::LinuxDescriptors/files::attach_lease(\&mut self.pipes/' > "$out/attach.rs"
  sed -n '/^    fn install(/,/^    }/p' "$TMPDIR/parent" > "$TMPDIR/install"
  # Check registration and child execution from one complete install body.
  sed '1,/^    ) {$/d;$d;/^ *\/\//d' "$TMPDIR/install" > "$TMPDIR/capture"
  test "$(head -2 "$TMPDIR/capture" | xargs)" = 'unsafe { command.pre_exec(move || {'
  test "$(tail -2 "$TMPDIR/capture" | xargs)" = '}); }'
  sed -n 's/^            command.pre_exec(move || {$/crate::pre_exec::register(\&mut command.hooks,CommandHook::Supervisor(setup))/p' "$TMPDIR/capture" > "$out/install.rs"

  {
    echo '{'
    sed '1d;$d' "$TMPDIR/capture" | sed '1d;$d' | sed \
      -e 's/\&mut LinuxParentDeath, \&mut LinuxSignalIo, \&setup/death, signals, setup/' \
      -e 's/Ok(())/Ok(launch::ChildStep::Exec)/; s/libc::_exit(code)/Ok(launch::ChildStep::Exit(code))/'
    echo '}'
  } > "$out/hook.rs"

  sed -n '/^impl inheritance::HookTarget for Command/,/^}/p' "$files" |
    sed -n '/^    fn install(/,/^    }$/p' | sed '1d;$d;/^ *\/\//d' > "$TMPDIR/lease"
  test "$(wc -l < "$TMPDIR/lease")" = 1
  sed -n 's/^        unsafe { self.pre_exec(hook::callback(hook, LinuxDescriptors)) };$/crate::pre_exec::register(\&mut self.hooks,CommandHook::Lease(hook))/p' "$TMPDIR/lease" > "$out/lease.rs"
  hook=${../src/files/hook.rs}
  test "$(sed -n '/^pub(super) fn callback</,/^}$/p' "$hook" | sed '1,/) -> impl FnMut/d;$d' | xargs)" = \
    'let mut installed = Installed { hook, flags }; move || installed.enable()'
  sed -n '/^    fn enable(/,/^    }$/p' "$hook" |
    sed '1d;$d;s/self.hook.enable(\&mut self.flags)/hook.enable(flags)/' > "$out/enable.rs"
  for f in attach install hook lease enable; do test -s "$out/$f.rs"; done
''
