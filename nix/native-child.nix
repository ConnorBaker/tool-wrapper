{
  runCommand,
  vendor,
  stdenv,
}:
runCommand "tool-wrapper-native-child" { } ''
  mkdir -p "$out"
  app=${../src/process/linux.rs}
  sed -n '/^impl supervision::DirectChild for LinuxChild/,/^}/p' "$app" > "$TMPDIR/child"
  body() {
    method=$1
    shift
    {
      echo '{'
      sed -n "/^    fn $method[(]/,/^    }/p" "$TMPDIR/child" | sed '1d;$d' | sed "$@"
      echo '}'
    } > "$out/$method.rs"
  }
  body receive 's/receive_signal(\&self.watched)/receive_signal(native, \&self.child.watched)/'
  body suspend 's/suspend_linux(signal, \&mut self.unrestored_stop)/run_stop(native, signal, \&mut self.child.unrestored_stop)/'
  body lost_child 's/error.raw_os_error()/raw_os_error(*error)/; s/libc::\(ECHILD\|ESRCH\)/\1/'
  body no_such_process 's/error.raw_os_error()/raw_os_error(*error)/; s/libc::\(ECHILD\|ESRCH\)/\1/'
  body terminate -E 's/kill_process\(Pid::from_child\(\&self.handle\), Signal::([A-Z]+)\)\.map_err\(io::Error::from\)/os_result(kill_process(native, id, SIG\1))/'
  # The shared driver gets a library InvalidInput value with this source-owned
  # diagnostic whenever the returned child has an implicit output pipe.
  test "$(sed -n '/^    fn pipe_error()/,/^    }/p' "$app")" = "$(printf '%s\n' \
    '    fn pipe_error() -> io::Error {' \
    '        io::Error::new(' \
    '            io::ErrorKind::InvalidInput,' \
    '            "supervision requires caller-owned stdout and stderr redirections",' \
    '        )' \
    '    }')"
  printf 'Error::ImplicitPipes\n' > "$out/pipe-error.rs"
  cpu=${stdenv.hostPlatform.parsed.cpu.name}
  abi=${vendor}/linux-raw-sys-0.12.1/src/$cpu
  sed -n 's/^pub const \(ECHILD\|ESRCH\): u32 = \(.*\);/const \1: i32 = \2;/p' "$abi/errno.rs" > "$out/constants.rs"
  sed -n 's/^pub const SIG\(KILL\|TERM\): u32 = \(.*\);/const SIG\1: i32 = \2;/p' "$abi/general.rs" >> "$out/constants.rs"
''
