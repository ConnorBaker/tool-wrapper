{ runCommand }:
runCommand "tool-wrapper-native-parent" { } ''
  mkdir -p "$out"
  parent=${../src/process.rs}
  files=${../src/files.rs}
  # Keep the production registration of the supervisor callback. Its actual
  # returning child body is checked by the pinned pre-exec refinement.
  sed -n '/^impl launch::Parent for LinuxLaunch/,/^}/p' "$parent" > "$TMPDIR/parent"
  sed -n '/^    fn attach_lease(/,/^    }/p' "$TMPDIR/parent" |
    sed '1d;$d;s/crate::files::inheritance::attach_lease(\&mut crate::files::LinuxDescriptors/files::attach_lease(\&mut self.pipes/' > "$out/attach.rs"
  sed -n '/^    fn install(/,/^    }/p' "$TMPDIR/parent" > "$TMPDIR/install"
  test "$(sed -n '/^            command.pre_exec/p' "$TMPDIR/install")" = '            command.pre_exec(move || {'
  # The whole move closure captures only the copied setup value. Creating
  # Linux adapters is inside invocation and does not create captured fields.
  test "$(sed -n '/^            command.pre_exec/,/^            });/p' "$TMPDIR/install" | xargs)" = 'command.pre_exec(move || { match launch::before_exec(&mut LinuxParentDeath, &mut LinuxSignalIo, &setup)? { launch::ChildStep::Exec => Ok(()), launch::ChildStep::Exit(code) => libc::_exit(code), } });'
  sed -n 's/^            command.pre_exec(move || {/crate::pre_exec::register(\&mut command.hooks,CommandHook::Supervisor(setup))/p' "$TMPDIR/install" > "$out/install.rs"

  sed -n '/^impl inheritance::HookTarget for Command/,/^}/p' "$files" |
    sed -n 's/^        unsafe { self.pre_exec(hook::callback(hook, LinuxDescriptors)) };/crate::pre_exec::register(\&mut self.hooks,CommandHook::Lease(hook))/p' > "$out/lease.rs"
  hook=${../src/files/hook.rs}
  grep -Fxq '    move || installed.enable()' "$hook"
  sed -n '/^    fn enable(/,/^    }$/p' "$hook" |
    sed '1d;$d;s/self.hook.enable(\&mut self.flags)/hook.enable(flags)/' > "$out/enable.rs"
  for f in attach install lease enable; do test -s "$out/$f.rs"; done
''
