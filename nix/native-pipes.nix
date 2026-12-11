{
  runCommand,
  rustPlatform,
  staticRustLibSrc,
  vendor,
  muslSrc,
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
  6c706c9a79d6a6ca3870a605800d7a74ba98cf41764c12cd4538a37812bba6aa  std/src/sys/pal/unix/mod.rs
  7ae90a0b33ebe207a7025ea0637ea4b9be1ac15631079bb2ef1079a9c3d0142d  std/src/sys/fd/unix.rs
  61f4ef3a4b679a38182e76634f96e551ef0b21b06c5695f36187f557d1efc232  std/src/sys/fs/unix.rs
  78710ae8be5b0d60e00bc265e13e99ce3bbe7e43b597d4e415f84f8be827ee75  std/src/io/error.rs
  4ac04298541758028422e9460960618d460d7ea1b9d627a34d7e224809ed452d  std/src/sys/io/error/unix.rs
  f61c893fce373f4234a7a304ec1314984857189040431ff9a415b6a55b9fe8dc  core/src/io/error.rs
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
      -e 's/match \*self/match *stdio/; s/libc::STDERR_FILENO/2/; s/fd.duplicate()/duplicate(io,fd)/' \
      -e 's/StaticFd(fd)/StaticFd(ref fd)/; s/FileDesc::from_inner(fd.try_clone_to_owned()?)/duplicate(io,fd)?/' \
      -e 's/= pipe()?/\= pipe(io)?/' \
      -e 's/File::open_c(DEV_NULL, \&opts)/open_null(io, DEV_NULL, \&opts)/; s/fd.into_inner()/fd/'
    echo '}'
  } > "$out/stdio.rs"

  {
    echo '{'
    sed -n '362,372p' "$common" | sed \
      -e 's/self\.\(stdin\|stdout\|stderr\)/command.\1/g' \
      -e 's/stdin.to_child_stdio(true)?/step!(stdin, true)/' \
      -e 's/stdout.to_child_stdio(false)?/step!(stdout, false; s0, their_stdin, our_stdin)/' \
      -e 's/stderr.to_child_stdio(false)?/step!(stderr, false; s1, their_stdout, our_stdout; s0, their_stdin, our_stdin)/' \
      -e '/let (their_stdin,/a proof_decl! { let ghost s1 = io.stdio(); }' \
      -e '/let (their_stdout,/a proof_decl! { let ghost s2 = io.stdio(); }' \
      -e '/Ok((ours, theirs))/i proof! { account(s0, s1, s2, io.stdio(), ours, theirs); }'
    echo '}'
  } > "$out/setup.rs"
  test "$(sed -n '71p' sys/process/unix/unix.rs)" = '        let (ours, theirs) = self.setup_io(default, needs_stdin)?;'
  test "$(sed -n '140p' sys/process/unix/unix.rs)" = '                Ok(0) => return Ok((p, ours)),'
  {
    echo '{'
    sed -n '71s/self.setup_io(default, needs_stdin)/setup_io(io, command, default, needs_stdin)/p' sys/process/unix/unix.rs
    echo 'finish_spawn(io, verus_exec_expr!(Ghost(origin)), ours, theirs)'
    echo '}'
  } > "$out/start.rs"
  sed -n '140s/.*Ok(0) => return \(.*\),/\1/p' sys/process/unix/unix.rs > "$out/spawn-success.rs"
  # Every initialized stdio field is stored in an owning wrapper. Pair locals
  # unwind in reverse binding order while completed structs drop in field order.
  test "$(sed -n '114,118p' "$common" | paste -sd ' ')" = 'pub struct ChildPipes {     pub stdin: ChildStdio,     pub stdout: ChildStdio,     pub stderr: ChildStdio, }'
  test "$(sed -n '120,123p' "$common" | paste -sd ' ')" = 'pub enum ChildStdio {     Inherit,     Explicit(c_int),     Owned(FileDesc),'
  grep -Fxq 'pub type ChildPipe = crate::sys::pipe::Pipe;' "$common"
  grep -Fxq 'pub type Pipe = FileDesc;' sys/pipe/unix.rs
  grep -Fxq 'pub struct FileDesc(OwnedFd);' sys/fd/unix.rs
  test "$(sed -n '298,302p' process.rs | paste -sd ' ')" = 'pub(crate) struct StdioPipes {     pub stdin: Option<imp::ChildPipe>,     pub stdout: Option<imp::ChildPipe>,     pub stderr: Option<imp::ChildPipe>, }'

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
  sed -n '220s/let _ = libc::close(self.fd.as_inner());/io.close(end.inner, true)/p' os/fd/owned.rs > "$out/close.rs"

  sed 's/end.inner, true/owner/' "$out/close.rs" > "$out/holder-drop.rs"
  sed 's/end.inner, true/owner, false/' "$out/close.rs" > "$out/scope-drop.rs"

  grep -Fxq '        Ok(Self(self.0.try_clone()?))' sys/fd/unix.rs
  grep -Fxq '        self.as_fd().try_clone_to_owned()' os/fd/owned.rs
  {
    echo '{'
    sed -n '118p;128,129p' os/fd/owned.rs | sed \
      -e 's/libc::F_DUPFD_CLOEXEC/F_DUPFD_CLOEXEC/' \
      -e 's/cvt(unsafe { libc::fcntl(self.as_raw_fd(), cmd, 3) })/io.fcntl_duplicate(fd.as_raw_fd(), cmd, 3, fd)/' \
      -e 's/Ok(unsafe { OwnedFd::from_raw_fd(fd) })/Ok(fd)/'
    echo '}'
  } > "$out/duplicate.rs"

  # Preserve the pinned options and the exact std call to libc open. The
  # unreachable invalid/creation branches are outside stdio's option domain.
  fs=sys/fs/unix.rs
  sed -n '35s/\&CStr = c/\&[u8; 9] = b/p' "$common" > "$out/null-path.rs"
  {
    echo '{'
    sed -n '1113,1124p' "$fs"
    echo '}'
  } > "$out/null-options.rs"
  sed -n '1128s/;/ /p' "$fs" > "$out/null-read.rs"
  sed -n '1131s/;/ /p' "$fs" > "$out/null-write.rs"
  {
    echo '{'
    sed -n '1155,1157p' "$fs" | sed -e 's/Ok(libc::\(O_[A-Z]*\))/Some(\1)/'
    echo '_ => None,'
    echo '} }'
  } > "$out/null-access.rs"
  {
    echo '{'
    sed -n '1200,1201p' "$fs" | sed 's/Ok(match/Some(match/'
    echo '_ => return None,'
    echo '}) }'
  } > "$out/null-create.rs"
  grep -Fxq 'pub struct File(FileDesc);' "$fs"
  test "$(sed -n '1735p' "$fs")" = '        self.0'
  test "$(sed -n '38p' "$fs")" = '    lstat as lstat64, off_t as off64_t, open as open64, stat as stat64,'
  {
    echo '{'
    sed -n '1233,1236p;1241,1242p' "$fs" | sed \
      -e 's/libc:://g; s/ as c_int//g' \
      -e 's/opts.get_access_mode()?/access/; s/opts.get_creation_mode()?/creation/' \
      -e 's/cvt_r(|| unsafe { open64(path.as_ptr(), flags, opts.mode) })/retry_null(io,path,flags,opts.mode)/' \
      -e 's/Ok(File(unsafe { FileDesc::from_raw_fd(fd) }))/Ok(fd)/'
    echo '}'
  } > "$out/null-open.rs"
  libc=${vendor}/libc-0.2.191/src/unix/linux_like
  {
    echo 'vstd::prelude::verus! {'
    sed -n -E '/^pub const O_(RDONLY|WRONLY):/p' "$libc/mod.rs"
    sed -n -E '/^pub const O_(CLOEXEC|ACCMODE):/p' "$libc/linux/musl/mod.rs"
    sed -n '/^pub const EINTR:/p' "$libc/linux_l4re_shared.rs"
    echo '}'
  } | sed 's/pub const/pub(super) const/; s/c_int/i32/' > "$out/null-constants.rs"
  (cd ${muslSrc} && sha256sum --check) <<'HASHES'
  ada3215946a79da13834950cdacab667c0bffdbb6bd7fbbb348bd0bf82fe2c88  src/fcntl/open.c
  4f9158fa2a76d09d5e51c432c47f3ea67eb5ded62b3964cb277791a4997b79c8  src/internal/syscall.h
  d7d4192a8265f4d5ade02b9666b9cb4e164a734c49fec3f5eca965e91404dd98  src/internal/syscall_ret.c
  HASHES
  pal=sys/pal/unix/mod.rs
  {
    cat <<'VERUS'
    #[verus_spec(invariant
        null_interrupted::<K>(io.null_attempts(),start,path@,flags,mode), start == old(io).null_attempts(),
        path@ == b"/dev/null"@, flags == 0x80000 || flags == 0x80001, mode == 0o666,
        io.stdio() == old(io).stdio(), occupied(io.stdio(),3), io.null_device() == old(io).null_device(),
        io.allocated() == old(io).allocated(), io.closed_input() == old(io).closed_input(),
        io.launches() == old(io).launches(),
        decreases io.open_interruptions(),
    )]
    loop {
  VERUS
    echo 'proof_decl! { let ghost prior = io.null_attempts(); }'
    sed -n '250,253p' "$pal" | sed \
      -e 's/cvt(f())/io.raw_open_null(path, flags, mode)/' \
      -e 's/Err(ref e) if e.is_interrupted() => {}/Err(error) if interrupted(io, \&error) => { proof! { finish_open(io, start, prior, path@, flags, mode, Err(error)); } }/' \
      -e 's/other => return other/other => { proof! { finish_open(io, start, prior, path@, flags, mode, other); } return other; }/'
    echo '}'
  } > "$out/null-retry.rs"

  # The fork child uses the prepared peer descriptors before credentials,
  # group changes and hooks. Lower cvt_r's closure to an explicit source and
  # destination, retaining the retry and first-error branches from Rust.
  pal=sys/pal/unix/mod.rs
  grep -Fxq '        Error::from_raw_os_error(errno())' io/error.rs
  grep -Fxq '            ErrorData::Os(code) => is_interrupted(code),' ../../core/src/io/error.rs
  grep -Fxq '    errno == libc::EINTR' sys/io/error/unix.rs
  test "$(sed -n '104p' sys/process/unix/unix.rs)" = '            let Err(err) = unsafe { self.do_exec(theirs, envp.as_ref()) };'
  {
    echo '{'
    sed -n '484,487p;491p' "$common"
    echo '}'
  } > "$out/child-fd.rs"
  sed -n '240s/t.is_minus_one()/raw == -1/;240s/io::Error::last_os_error()/errno/;240s/Ok(t)/Ok(())/;240p' "$pal" > "$out/dup-cvt.rs"
  {
    cat <<'VERUS'
    #[verus_spec(invariant prefix(start,io.trace()), start == old(io).trace(),
        interrupts(io.trace(),start.len() as int,source,target), io.table() == old(io).table(),
        decreases io.interruptions(),
    )]
    loop {
  VERUS
    echo 'proof_decl! { let ghost prior = io.trace(); }'
    sed -n '250,253p' "$pal" | sed \
      -e 's/cvt(f())/dup2(io, source, target)/' \
      -e 's/Err(ref e) if e.is_interrupted() => {}/Err(e) if e == EINTR => { proof! { retain_interrupt(prior, io.trace(), start, source, target); } }/' \
      -e 's/other => return other/other => { proof! { finish_move(prior, io.trace(), start, source, target, other); } return other; }/'
    echo '}'
  } > "$out/dup-retry.rs"
  {
    echo '{'
    sed -n '290,298p' sys/process/unix/unix.rs | sed -E \
    -e 's/if let Some\(fd\) = stdio\.([a-z]+)\.fd\(\) \{/let fd = stdio.\1.fd();/' \
    -e 's/cvt_r\(\|\| libc::dup2\(fd, libc::STDIN_FILENO\)\)\?;/route!(0, fd, (), (s0), r0, s1);/' \
    -e 's/cvt_r\(\|\| libc::dup2\(fd, libc::STDOUT_FILENO\)\)\?;/route!(1, fd, (r0), (s0,s1), r1, s2);/' \
    -e 's/cvt_r\(\|\| libc::dup2\(fd, libc::STDERR_FILENO\)\)\?;/route!(2, fd, (r0,r1), (s0,s1,s2), r2, s3);/' \
    -e '/^[[:space:]]*}$/d'
    echo 'finished!(Ok(()), (s0,s1,s2,s3), (r0,r1,r2));'
    echo 'Ok(())'
    echo '}'
  } > "$out/remap.rs"

  guard=${../src/process/stdio.rs}
  grep -Fxq '    protect(&mut Native(command), 0)' "$guard"
  grep -Fxq '        self.0.spawn()' "$guard"
  {
    echo '{'
    sed -n '/^    fn reserve(/,/^    }/p' "$guard" | sed '1d;$d' | sed \
      -e 's/unsafe { libc::fcntl(slot as i32, libc::F_GETFD) }/io.getfd(slot, F_GETFD)/' \
      -e 's/io::Error::last_os_error()/io.errno()/' \
      -e 's/error.raw_os_error() != Some(libc::EBADF)/error != EBADF/' \
      -e 's@open(c"/", @io.open_root(@' \
      -e 's/OFlags::PATH/PATH_FLAG/; s/OFlags::CLOEXEC/CLOEXEC_FLAG/; s/Mode::empty()/0/' \
      -e 's/drop(owner)/close_holder(io, owner)/' \
      -e 's/io::Error::other(CONFLICT)/CONFLICT/'
    echo '}'
  } > "$out/reserve-stdio.rs"
  {
    echo '{'
    sed -n '/^    fn release(/,/^    }/p' "$guard" | sed '1d;$d; s/drop(owner)/close_holder(io, owner)/'
    echo '}'
  } > "$out/release-stdio.rs"
  app=${../src/process.rs}
  {
    echo '{'
    sed -n '/^impl launch::Parent for LinuxLaunch/,/^}/p' "$app" | \
      sed -n '/^    fn spawn(/,/^    }/p' | sed '1d;$d' | sed \
        -e 's/stdio::spawn(command)/spawn(io, command)/' \
        -e '/drop(handle.stdin.take())/i proof! { closed_input_frame(io.stdio(),initial,endpoint(handle.stdin),endpoint(handle.stdout),endpoint(handle.stderr)); }' \
        -e 's/drop(handle.\(stdin\|stdout\|stderr\).take())/close_input(io, handle.\1.take())/' \
        -e 's/unrestored_stop: None/unrestored_stop: false/'
    echo '}'
  } > "$out/adapter.rs"
  sed -n '/^impl supervision::DirectChild for LinuxChild/,/^}/p' "$app" | \
    sed -n '/^    fn has_output_pipes(/,/^    }/p' | sed '1d;$d' > "$out/admit.rs"
  sed -n '/^impl supervision::DirectChild for LinuxChild/,/^}/p' "$app" | \
    sed -n '/^    fn pid(/,/^    }/p' | sed '1d;$d' | \
    sed 's/Pid::from_child(\&self.handle).as_raw_pid()/pid(\&self.handle)/' > "$out/pid.rs"

  for f in pipe stdio setup start spawn-success child close Stdin Stdout Stderr spawn adapter admit pid reserve-stdio release-stdio holder-drop scope-drop child-fd dup-cvt dup-retry remap duplicate null-path null-options null-read null-write null-access null-create null-open null-constants null-retry; do
    test -s "$out/$f.rs"
  done
''
