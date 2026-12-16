{
  runCommand,
  rustLibSrc,
  stdenv,
  vendor,
}:
runCommand "linux-launch-group" { } ''
  mkdir -p "$out"
  app=${../src/process/linux.rs}
  sed -n '/^impl launch::Parent for LinuxLaunch/,/^}/p' "$app" > "$TMPDIR/parent"
  sed -n '/^impl group::Terminal for LinuxLaunch/,/^}/p' "$app" > "$TMPDIR/probes"

  # The observation proof substitutes these calls, so bind every omitted body.
  check_adapter() {
    sed -n "/^    fn $2(/,/^    }$/p" "$TMPDIR/$1" |
      sed '/^ *\/\//d' > "$TMPDIR/adapter"
    cmp -s "$TMPDIR/adapter" - || { echo "unexpected group adapter: $2" >&2; exit 1; }
  }
  check_adapter parent select_group <<'RS'
      fn select_group(&mut self) -> group::Group {
          group::choose(self)
      }
  RS
  check_adapter probes open_tty <<'RS'
      fn open_tty(&self) -> Option<File> {
          OpenOptions::new()
              .read(true)
              .custom_flags(libc::O_NOCTTY)
              .open("/dev/tty")
              .ok()
      }
  RS
  check_adapter probes process_group <<'RS'
      fn process_group(&self) -> i32 {
          unsafe { libc::getpgrp() }
      }
  RS
  check_adapter probes foreground_group <<'RS'
      fn foreground_group(&self, tty: File) -> Option<i32> {
          tcgetpgrp(tty).ok().map(Pid::as_raw_pid)
      }
  RS
  {
    echo '{'
    sed -n '/^    fn terminal_stream(/,/^    }$/p' "$TMPDIR/probes" | sed '1d;$d' | sed \
      's/tcgetpgrp(io::\(stdin\|stdout\|stderr\)())/tcgetpgrp(io, Probe::Standard(\1()))/'
    echo '}'
  } > "$out/observe-stream.rs"
  {
    echo '{'
    sed -n '/^pub(super) fn choose</,/^}/p' ${../src/process/group.rs} | sed '1d;$d' | sed \
      -e 's/let Some(tty) = io.open_tty() else {/let acquired = acquire(io,b"\/dev\/tty",O_NOCTTY); let Ok(tty) = acquired else { proof! { scope(\&before,io,io,io,acquired); }/' \
      -e 's/let pgid = io.process_group();/proof_decl! { let ghost opened = *io; } let pgid = crate::native_getpgrp::getpgrp(io); proof! { assert(io.history().take(opened.history().len() as int) =~= opened.history()); }/' \
      -e '/if pgid <= 0 {/a\        release_terminal(io,tty,verus_exec_expr!(Ghost(before)),verus_exec_expr!(Ghost(opened)));' \
      -e '/return Group::ChildLed;/i\        proof! { assert(selected(\&before,io,Group::ChildLed)); }' \
      -e 's/if io.foreground_group(tty) == Some(pgid)/let foreground = probe_terminal(io,tty,verus_exec_expr!(Ghost(before)),verus_exec_expr!(Ghost(opened))); proof_decl! { let ghost closed = *io; } let choice = if foreground == Some(pgid)/' \
      -e 's/io.terminal_stream(\(Stream::[A-Za-z]*\))/probe_stream(io,\1,verus_exec_expr!(Ghost(before)),verus_exec_expr!(Ghost(closed)))/g'
    cat <<'CHECK'
  ;
  proof! {
      let open = opened_cut(&before,&opened,Ok(tty));
      decision_cut(&before,&closed,io,open,tty);
      assert(selected(&before,io,choice));
  }
  choice
  }
  CHECK
  } > "$out/observe-choice.rs"

  {
    echo '{'
    sed -n '/^    fn configure(/,/^    }/p' "$TMPDIR/parent" | sed '1d;$d' | \
      sed 's/command.process_group(/process_group(command, /'
    echo '}'
  } > "$out/configure.rs"

  cd ${rustLibSrc}/std/src
  test "$(sed -n '263p' os/unix/process.rs)" = '        self.as_inner_mut().pgroup(pgroup);'
  test "$(sed -n '307p' sys/process/unix/common.rs)" = '        self.pgroup'
  { echo '{'; sed -n '216s/self.pgroup/command.pgroup/p' sys/process/unix/common.rs; echo '}'; } > "$out/set-group.rs"
  {
    echo '{'
    sed -n '346,348p' sys/process/unix/unix.rs | \
      sed 's/self.get_pgroup()/command.pgroup/; s/cvt(libc::setpgid(\(.*\)))/io.setpgid(\1)/'
    echo 'Ok(())'
    echo '}'
  } > "$out/child.rs"

  for stream in stdin stdout stderr; do
    case "$stream" in stdin) line=488;; stdout) line=505;; stderr) line=522;; esac
    sed -n "''${line}s/.*BorrowedFd::borrow_raw(\([0-9]\)).*/#[verus_spec(r => ensures r == \1,)] fn $stream() -> i32 { \1 }/p" os/fd/owned.rs
  done > "$out/streams.rs"
  for stream in stdin stdout stderr; do grep -Fq "fn $stream()" "$out/streams.rs"; done
  {
    echo '{'
    sed -n '1233,1236p' sys/fs/unix.rs | sed \
      -e 's/libc:://g; s/opts.get_access_mode()?/O_RDONLY/; s/opts.get_creation_mode()?/0/'
    cat <<'PROOF'
  let custom_flags = opts.custom_flags;
  proof! {
      assert(flags == (524288i32 | 0i32 | 0i32 | (custom_flags & !3i32)));
      assert(flags == 524544i32) by (bit_vector)
          requires flags == (524288i32 | 0i32 | 0i32 | (custom_flags & !3i32)), custom_flags == 256i32,
      {}
  }
  PROOF
    test "$(sed -n '1123p' sys/fs/unix.rs)" = '            mode: 0o666,'
    sed -n '1241s/.*open64(path.as_ptr(), flags, opts.mode as c_int).*/retry_device(io,path,flags,0o666)/p' sys/fs/unix.rs
    echo '}'
  } > "$out/open.rs"
  sed 's/let custom_flags = opts.custom_flags;/ /; s/opts.custom_flags/custom_flags/g' \
    "$out/open.rs" > "$out/observe-open.rs"
  grep -Fxq '            (true, false, false) => Ok(libc::O_RDONLY),' sys/fs/unix.rs
  grep -Fxq '        self.0.read(read);' fs.rs
  grep -Fxq '        self.as_inner_mut().custom_flags(flags);' os/unix/fs.rs

  cd ${vendor}/rustix-1.1.6
  sha256sum --check --strict <<'HASHES'
  b3a7d18ffad1fb1c8cecfd026b4582da8c3cdcd5d3f6048a7316836a2277f6a5  src/termios/tc.rs
  c1d42cfc87d65a737fb0c38c8e04bd7f25536bbaaf134050b5cd782985a3c4fd  src/backend/linux_raw/termios/syscalls.rs
  31b5cb3f0bb0674a07beb67026a23520d061217b034f40ccaa53c06ddff58336  src/pid.rs
  HASHES
  test "$(sed -n '73p' src/termios/tc.rs)" = '    backend::termios::syscalls::tcgetpgrp(fd.as_fd())'
  test "$(sed -n '72p;74p' src/termios/tc.rs | paste -sd ' ')" = 'pub fn tcgetpgrp<Fd: AsFd>(fd: Fd) -> io::Result<Pid> { }'
  test "$(sed -n '86p' src/pid.rs)" = '        self.0.get()'
  test "$(sed -n '62p' src/pid.rs)" = '        Self(NonZeroI32::new_unchecked(raw))'
  {
    echo '{'
    sed -n '105p;110,114p' src/backend/linux_raw/termios/syscalls.rs | sed \
      -e 's/let pid = result.assume_init();/let pid = raw?;/' \
      -e 's/io::Errno::OPNOTSUPP/OPNOTSUPP/; s/Pid::from_raw_unchecked(pid)/pid/'
    echo '}'
  } > "$out/ioctl.rs"

  sed -n  '104s/.*ret(syscall!(__NR_ioctl, fd, c_uint(c::TIOCGPGRP), \&mut result))?.*/io.ioctl(nr,fd,TIOCGPGRP)/p' \
    src/backend/linux_raw/termios/syscalls.rs > "$out/raw-ioctl.rs"

  cd ${vendor}/linux-raw-sys-0.12.1
  sha256sum --check --strict <<'HASHES'
  11ce9980908523605e6ce4c3bb5f1844d1cdd9f0633c1415070e07c084a725ae  src/aarch64/general.rs
  254249277e24d0a78c4e0c0b6f16f1c6584df42630680532e2688c4f1607c96e  src/x86_64/general.rs
  d0ce6571f20a29597adc663d65ed563a329d4d705c02251ff249dcd818510482  src/aarch64/ioctl.rs
  d0ce6571f20a29597adc663d65ed563a329d4d705c02251ff249dcd818510482  src/x86_64/ioctl.rs
  HASHES
  abi=src/${stdenv.hostPlatform.parsed.cpu.name}
  # The wrapper passes libc's flag into std, while the model reads linux-raw-sys.
  libc=${vendor}/libc-0.2.191/src/unix/linux_like/linux
  for cpu in aarch64 x86_64; do
    noctty=$(sed -n 's/^pub const O_NOCTTY: u32 = \([0-9]*\);$/\1/p' "src/$cpu/general.rs")
    test -n "$noctty"
    for variant in gnu musl; do
      grep -Fxq "pub const O_NOCTTY: c_int = $noctty;" "$libc/$variant/b64/$cpu/mod.rs"
    done
  done
  sed -n 's/^pub const \(O_ACCMODE\|O_CLOEXEC\|O_NOCTTY\|O_RDONLY\|TIOCGPGRP\): u32 = \(.*\);/const \1: i32 = \2;/p' \
    "$abi/general.rs" "$abi/ioctl.rs" > "$out/constants.rs"
  sed -n 's/^pub const EOPNOTSUPP: u32 = \(.*\);/const OPNOTSUPP: i32 = \1;/p' "$abi/errno.rs" >> "$out/constants.rs"
  sed -n 's/^pub const EINVAL: u32 = \(.*\);/pub(super) const EINVAL: i32 = \1;/p' "$abi/errno.rs" >> "$out/constants.rs"
  sed -n 's/^pub const __NR_ioctl: u32 = \(.*\);/const IOCTL_ARM: u32 = \1;/p' src/aarch64/general.rs >> "$out/constants.rs"
  sed -n 's/^pub const __NR_ioctl: u32 = \(.*\);/const IOCTL_X86: u32 = \1;/p' src/x86_64/general.rs >> "$out/constants.rs"
  for file in configure set-group child streams open raw-ioctl ioctl constants observe-choice observe-open observe-stream; do
    test -s "$out/$file.rs"
  done
''
