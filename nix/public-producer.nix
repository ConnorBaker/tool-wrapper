{
  runCommand,
  rustLibSrc,
}:
runCommand "linux-public-producer" { } ''
  mkdir -p "$out"
  process=${../src/process.rs}
  generated=${../src/files/generated.rs}

  method() {
    awk -v start="$1" -v end="$2" '$0 ~ start,$0 ~ end' "$3" |
      sed -e '1,/ -> .* {$/d' -e '$d'
  }

  {
    echo '{'
    method '^    pub fn run_then[(]' '^    }' "$process" |
      sed -e 's/let mut tool = self;/let tool = runner;/' \
        -e 's/\&mut tool,/tool,/; s/\&mut RunCompletion,/resources,/; s/\&mut LinuxExit,/exit,/'
    echo '}'
  } > "$out/run-then.rs"

  producer=${../src/process/producer.rs}
  awk '/^impl producer::Runner for &Tool [{]$/,/^}$/' "$process" > "$TMPDIR/runner"
  test "$(awk '/^    pub fn name[(]/,/^    }/' "$process" | sed '1d;$d')" = '        &self.name'
  {
    echo '{'
    method '^    fn supervise[(]' '^    }' "$TMPDIR/runner" |
      sed -e 's/Tool::run_command_report(/(/' \
        -e 's/scratch.as_ref().and_then(ScratchDirectory::lease)/match scratch { Some(value) => value.file_lease(), None => None }/' \
        -e 's/Some(self.name())/Some(name)/'
    echo '}'
  } > "$out/supervisor-inputs.rs"
  {
    echo '{'
    method '^pub[(]crate[)] fn gate<' '^}' "$producer" |
      sed -e 's/let report = io.supervise(/let supplied = (/' \
        -e 's/finish_gate(effects, report, scratch, callback)$/supplied/'
    echo '}'
  } > "$out/gate-inputs.rs"
  {
    echo '{'
    method '^pub[(]super[)] fn run<' '^}' "$producer" |
      sed -e 's/let report = io.supervise(command, \&scratch, true);/let (report,release,after) = native_supervise(pipes, name, command, \&scratch, true, signals, process, target);/' \
        -e 's/^    finish(effects, exit, report, scratch, callback)$/    finish_retired(after, original, release, name, target, signals, exit, report, scratch, callback)/'
    echo '}'
  } > "$out/native-run.rs"
  sed -e 's/let tool = runner;/let tool = name;/' \
    -e 's/producer::run(/native_run(pipes, signals, process, target,/' \
    -e '/^[[:space:]]*resources,$/d' \
    "$out/run-then.rs" > "$out/native-run-then.rs"
  {
    echo '{'
    method '^pub[(]super[)] fn finish<' '^}' "$producer" |
      sed -e 's/Ok(completion::propagate(exit, status))/{ proof! { assert(effects.state() is Discarded); } Ok(propagate_restored(signals, exit, status)) }/' \
        -e 's/Ok(0)$/Ok(Some(0))/; s/Ok(LAUNCH_FAILED)/Ok(Some(LAUNCH_FAILED))/'
    echo '}'
  } > "$out/native-finish.rs"
  grep -Fq 'Ok(propagate_restored(signals, exit, status))' "$out/native-finish.rs"
  for fragment in supervisor-inputs gate-inputs native-run native-run-then native-finish; do
    test "$(wc -l < "$out/$fragment.rs")" -gt 3
  done

  {
    echo '{'
    method '^    pub fn edit_output[(]' '^    }' "$process" |
      sed -e 's/^            \.get_current_dir()$/            .get_current_dir();/' \
        -e '/^            \.map(|dir| dir.as_os_str().as_bytes());$/d' \
        -e 's/PathBuf::from(OsString::from_vec(crate::unix_path::output_path(/crate::unix_path::output_path(/' \
        -e 's/output.into_os_string().into_vec(),/output,/' -e 's/^        )));$/        );/' \
        -e 's/crate::files::edit_after(self, /edit_after(fs, runner, resources, /'
    echo '}'
  } > "$out/edit-output.rs"

  {
    echo '{'
    method '^pub[(]crate[)] fn edit_after[(]' '^}' "$generated" |
      sed -e 's/let mut runner = tool;/let result =/' \
        -e 's/\&mut DirectOutput,/fs,/; s/\&mut runner,/runner,/; s/\&mut RunCompletion,/resources,/' \
        -e 's/^    )$/    );/' \
        -e 's/^    \.map_err(|cause| DirectEditError { path, cause })$/    match result { Ok(value) => Ok(value), Err(cause) => Err(DirectEditError { path, cause }) }/'
    echo '}'
  } > "$out/edit-after.rs"

  sed -e 's/edit_after(fs, runner, resources, /edit_after_native(actor, signals, process, target, /' \
    -e 's/\.get_current_dir()/\.get_cwd()/' \
    "$out/edit-output.rs" > "$out/native-edit-output.rs"
  sed -e '/^[[:space:]]*runner,$/d' -e '/^[[:space:]]*resources,$/d' \
    -e 's/direct::produce(/produce_native(/' \
    -e 's/(command, None),/command, signals, process, target, preflight, returned,/' \
    "$out/edit-after.rs" > "$out/native-edit-after.rs"

  {
    echo '{'
    awk '/^pub[(]super[)] fn produce</ { selected=1 }
         selected && /^{$/ { body=1; next }
         body && /^}$/ { exit }
         body { print }' ${../src/files/direct.rs} |
      sed -e 's/let seen = fs.lookup(path);/let seen = fs.lookup_path(path); proof! { fs.actor.unwrap().stderr_parent_context(); }/' \
        -e 's/let before = observe(seen)?;/let (before, command, editor) = preflight_result(fs, seen, command, editor, preflight)?;/' \
        -e 's/match producer::gate(/match gate_native(/' \
        -e '/^[[:space:]]*io,$/d; /^[[:space:]]*resources,$/d' \
        -e 's/launch\.0,/fs, command, signals, process, target, returned,/' \
        -e 's/launch\.1,/None,/' \
        -e 's/let result = edit(/let result = direct::edit(/'
    echo '}'
  } > "$out/native-direct-produce.rs"
  grep -Fq 'preflight_result(fs, seen, command, editor, preflight)?' "$out/native-direct-produce.rs"
  grep -Fq 'match gate_native(' "$out/native-direct-produce.rs"

  awk '/^    pub fn supervise[(]/,/^    }/' "$process" | sed '1d;$d' > "$TMPDIR/supervise"
  {
    echo 'verus_exec_expr!({'
    sed -E 's/^ *self.run_then\(self.command\(([^)]*)\), (.*), \|\| (.*)\)$/let command = self.build_for_supervise(word,permission,\1,identity); let ghost built = command; (native_run_then(pipes,signals,process,target,name,exit,command,\2,EmptyCompletion),Ghost(built))/' "$TMPDIR/supervise"
    echo '})'
  } > "$out/supervise.rs"
  {
    echo 'verus_exec_expr!({ || -> (r:Result<(),Error>) ensures r == Ok(()) {'
    sed -nE 's/^ .*self.run_then\(self.command\(([^)]*)\), (.*), \|\| (.*)\)$/\3/p' "$TMPDIR/supervise"
    echo '} })'
  } > "$out/supervise-callback.rs"
  grep -Fq 'self.build_for_supervise' "$out/supervise.rs"
  test "$(wc -l < "$out/supervise-callback.rs")" -eq 3

  sed -n '/^impl<C> completion::Resources<C> for RunCompletion {$/,/^}$/p; /^impl<C: FnOnce() -> io::Result<()>> completion::Completion<C> for RunCompletion {$/,/^}$/p' "$process" > "$TMPDIR/resources"
  for operation in release_scratch discard; do
    case "$operation" in
      release_scratch) argument=scratch ;;
      discard) argument=callback ;;
    esac
    body=$(awk -v method="^    fn $operation[(]" '$0 ~ method,/^    }/' "$TMPDIR/resources" | sed '1d;$d')
    test "$body" = "        drop($argument);"
  done
  {
    echo '{'
    awk '/^    fn complete[(]/,/^    }/' "$TMPDIR/resources" | sed '1d;$d'
    echo '}'
  } > "$out/complete.rs"

  (
    cd "${rustLibSrc}/std/src"
    test "$(sed -n '1312p' process.rs)" = '        self.inner.get_current_dir()'
    test "$(sed -n '278p' sys/process/unix/common.rs)" = \
      '        self.cwd.as_ref().map(|cs| Path::new(OsStr::from_bytes(cs.as_bytes())))'
  )

  for fragment in run-then edit-output edit-after complete; do
    test "$(wc -l < "$out/$fragment.rs")" -gt 2
  done
''
