{
  runCommand,
  rustPlatform,
  staticRustLibSrc,
}:
runCommand "rust-spawn-pipe-ownership" { } ''
  mkdir -p "$out"
  cat > "$TMPDIR/rust" <<'HASHES'
  58768a98842b356a37aaf8b0d61b52ffdf66d325f090f70f8eb60b8a4ca919d7  std/src/sys/pipe/unix.rs
  60b9f8098002b5388531f67e305637ce22b05b8b7e9388c2a93ddca542645f3b  std/src/process.rs
  1c0f874f1835e5befa6e8bdd65450903f475248b525d3b7b5e1ce861311a21d0  std/src/sys/process/unix/unix.rs
  44b7650a8fba666cd49bcf6af7e34c28a53bb0a49c2c6730f9516989db703bbd  std/src/sys/process/unix/common.rs
  baea17171eb861778e6b00c6998a16682449c9122f403401a39e1a6d1f6cfedc  std/src/os/fd/owned.rs
  2dab92cdbec51b006307496b24cc757d7b2bc4056eff156d0fff445f66c1d2f5  core/src/option.rs
  HASHES
  for source in ${rustPlatform.rustLibSrc} ${staticRustLibSrc}; do
    (cd "$source" && sha256sum --check) < "$TMPDIR/rust"
  done
  cd ${staticRustLibSrc}/std/src

  # Lower only pipe allocation's initialized descriptor output. Keep which
  # returned endpoint is moved into each parent and child field.
  {
    echo '{'
    sed -n '28,29p' sys/pipe/unix.rs | sed \
      -e 's/cvt(libc::pipe2(fds.as_mut_ptr(), libc::O_CLOEXEC))/let (fd0, fd1) = io.pipe2(524288)/' \
      -e 's/Pipe::from_raw_fd(fds\[\([01]\)\])/fd\1/g'
    echo '}'
  } > "$out/pipe.rs"

  common=sys/process/unix/common.rs
  test "$(sed -n '1597p' process.rs)" = '        Stdio(imp::Stdio::MakePipe)'
  for stream in stdin stdout stderr; do
    grep -Fxq "        self.inner.$stream(cfg.into().0);" process.rs
    grep -Fxq "        self.$stream = Some($stream);" "$common"
  done
  {
    echo '{'
    sed -n '404,432p;434,440p;444p' "$common" | sed \
      -e 's/match \*self/match *stdio/; s/libc::STDERR_FILENO/2/; s/fd.duplicate()/io.duplicate(fd)/' \
      -e 's/StaticFd(fd)/StaticFd(ref fd)/; s/FileDesc::from_inner(fd.try_clone_to_owned()?)/io.duplicate(fd)?/' \
      -e 's/= pipe()?/\= pipe(io)?/' \
      -e '/let mut opts = OpenOptions::new()/,+2d' \
      -e 's/File::open_c(DEV_NULL, \&opts)/io.open_null(readable)/; s/fd.into_inner()/fd/'
    echo '}'
  } > "$out/stdio.rs"

  {
    echo '{'
    sed -n '362,372p' "$common" | sed \
      -e 's/self\.\(stdin\|stdout\|stderr\)/command.\1/g' \
      -e 's/\(stdin\|stdout\|stderr\).to_child_stdio(/to_child_stdio(io, \1, /g'
    echo '}'
  } > "$out/setup.rs"
  test "$(sed -n '71p' sys/process/unix/unix.rs)" = '        let (ours, theirs) = self.setup_io(default, needs_stdin)?;'
  test "$(sed -n '140p' sys/process/unix/unix.rs)" = '                Ok(0) => return Ok((p, ours)),'
  {
    echo '{'
    sed -n '71s/self.setup_io(default, needs_stdin)/setup_io(io, command, default, needs_stdin)/p' sys/process/unix/unix.rs
    echo 'let p = io.start(theirs)?;'
    sed -n '140s/.*Ok(0) => return \(.*\),/\1/p' sys/process/unix/unix.rs
    echo '}'
  } > "$out/start.rs"

  {
    echo '{'
    sed -n '269,274p' process.rs | sed 's/io\.\(stdin\|stdout\|stderr\)\.map(Child\(Stdin\|Stdout\|Stderr\)::from_inner)/match io.\1 { Some(pipe) => Some(map_\L\2\E(pipe)), None => None }/'
    echo '}'
  } > "$out/child.rs"
  for stream in Stdin Stdout Stderr; do
    case "$stream" in Stdin) line=380;; Stdout) line=450;; Stderr) line=520;; esac
    sed -n "''${line}s/Child$stream/Endpoint/p" process.rs > "$out/$stream.rs"
  done
  sed -n '1097s/self.inner.spawn(imp::Stdio::Inherit, true).map(Child::from_inner)/match start(io, command, Stdio::Inherit, true) { Ok(pair) => Ok(from_inner(pair)), Err(error) => Err(error) }/p' process.rs > "$out/spawn.rs"
  test "$(sed -n '2370p' process.rs)" = '        self.handle.id()'
  test "$(sed -n '990p' sys/process/unix/unix.rs)" = '        self.pid as u32'
  test "$(sed -n '1901p' ../../core/src/option.rs)" = '        mem::replace(self, None)'
  sed -n '220s/let _ = libc::close(self.fd.as_inner());/io.close(end.inner)/p' os/fd/owned.rs > "$out/close.rs"

  app=${../src/process.rs}
  {
    echo '{'
    sed -n '/^impl launch::Parent for LinuxLaunch/,/^}/p' "$app" | \
      sed -n '/^    fn spawn(/,/^    }/p' | sed '1d;$d' | sed \
        -e 's/command.spawn()/spawn(io, command)/' \
        -e 's/drop(handle.\(stdin\|stdout\|stderr\).take())/close_input(io, handle.\1.take())/' \
        -e 's/unrestored_stop: None/unrestored_stop: false/'
    echo '}'
  } > "$out/adapter.rs"
  sed -n '/^impl supervision::DirectChild for LinuxChild/,/^}/p' "$app" | \
    sed -n '/^    fn has_output_pipes(/,/^    }/p' | sed '1d;$d' > "$out/admit.rs"
  sed -n '/^impl supervision::DirectChild for LinuxChild/,/^}/p' "$app" | \
    sed -n '/^    fn pid(/,/^    }/p' | sed '1d;$d' | \
    sed 's/Pid::from_child(\&self.handle).as_raw_pid()/pid(\&self.handle)/' > "$out/pid.rs"

  for f in pipe stdio setup start child close Stdin Stdout Stderr spawn adapter admit pid; do
    test -s "$out/$f.rs"
  done
''
