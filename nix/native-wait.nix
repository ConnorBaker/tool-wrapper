{
  runCommand,
  stdenv,
  vendor,
}:
runCommand "rustix-1.1.6-native-wait" { } ''
  cd ${vendor}/rustix-1.1.6
  sha256sum --check --strict <<'HASHES'
  6e9763df5e56390c55aa8028851f20391b104e93016fa0acacaf6063063576f6  src/process/wait.rs
  d014b6a4a4d92cda1e75873a074226101b58bccb4b787985ab00517a3dd9b926  src/io/errno.rs
  f2d930577d97dc9962f6f850d9b5c6fa058b3f15237d94e94543dbc7b33748eb  src/backend/linux_raw/process/syscalls.rs
  1bd94a915370530ef5883c16b984680c7dacb0100a660408716f4b86d0f5ea79  src/backend/linux_raw/conv.rs
  3e321750d91d77c835abd09b06b5851ebf3134d3affb3cce306e38329871bec4  src/backend/linux_raw/reg.rs
  556a8b7df8c1de133871b61afa8db60298ab9b0164c4efebac1cc9f4834f21d9  src/backend/linux_raw/io/errno.rs
  c1c90edeab2179280f86aeca0bd1b7237e1558645c80d98d9febb19b55f4c910  src/backend/linux_raw/process/wait.rs
  31b5cb3f0bb0674a07beb67026a23520d061217b034f40ccaa53c06ddff58336  src/pid.rs
  HASHES
  mkdir -p "$out"

  # Keep the production flags, owned PID, retry invocation and raw result.
  {
    echo '{'
    awk '/^    fn wait_raw\(&mut self\)/,/^    }/' ${../src/process/linux.rs} |
      sed '1d;$d' | sed \
        -e 's/Pid::from_child(\&self.handle)/pid_from_child(child_id)/' \
        -e 's/WaitOptions::/RUSTIX_/g' \
        -e 's/retry_on_intr(|| owned_wait(pid, flags))/retry_on_intr(io, Some(pid), flags)/' \
        -e 's/observed.map_err(io::Error::from)/convert_error(observed)/'
    echo '}'
  } > "$out/native.rs"

  test "$(sed -n '/^fn owned_wait(/,/^}$/p' ${../src/process/linux.rs})" = "$(printf '%s\n' \
    'fn owned_wait(pid: Pid, flags: WaitOptions) -> rustix::io::Result<Option<(i32, i32)>> {' \
    '    waitpid(Some(pid), flags)' \
    '        .map(|pair| pair.map(|(actual, status)| (actual.as_raw_pid(), status.as_raw())))' '}')"
  app=${../src/process/linux.rs}
  {
    echo '{'
    awk '/^    fn poll\(&mut self, _:/,/^    }/' "$app" | sed '1d;$d' | sed \
      -e 's/Pid::from_child(\&self.handle)/pid_from_child(child_id)/; s/WaitOptions::NOHANG/RUSTIX_NOHANG/' \
      -e 's/owned_wait(pid, RUSTIX_NOHANG)/waitpid(io, Some(pid), RUSTIX_NOHANG)/' \
      -e 's/let observed = \(.*\).map_err(io::Error::from);/let observed = convert_error(\1);/' \
      -e 's/pid.as_raw_pid()/pid/'
    echo '}'
  } > "$out/cleanup-probe.rs"
  # Retain every operation between the verified loop delimiters, including
  # any call before the first result binding or after the terminal branch.
  awk '/^    fn reap\(&mut self\)/,/^    }$/' "$app" > "$TMPDIR/reap"
  test "$(head -n 3 "$TMPDIR/reap")" = "$(printf '%s\n' \
    '    fn reap(&mut self) -> io::Result<child::WaitStatus> {' \
    '        let pid = Pid::from_child(&self.handle);' '        loop {')"
  test "$(tail -n 2 "$TMPDIR/reap")" = "$(printf '%s\n' '        }' '    }')"
  {
    echo '{'
    sed '1,3d;$d' "$TMPDIR/reap" | sed \
      -e '$d; s/retry_on_intr(|| owned_wait(pid, WaitOptions::empty()))/retry_on_intr(io, Some(pid), 0)/' \
      -e 's/observed.map_err(io::Error::from)/convert_error(observed)/; s/pid.as_raw_pid()/pid/' \
      -e '/let observed = /a\            proof! { wake::undrained_chain(boot, before, io.schedule()); carry(start, prior, io.chronology(), io.owner()); }'
    echo '}'
  } > "$out/cleanup-loop.rs"
  test "$(sed -n '26p' src/process/wait.rs)" = '        const NOHANG = bitcast!(backend::process::wait::WNOHANG);'
  test "$(sed -n '31p' src/process/wait.rs)" = '        const UNTRACED = bitcast!(backend::process::wait::WUNTRACED);'
  test "$(sed -n '37p' src/process/wait.rs)" = '        const CONTINUED = bitcast!(backend::process::wait::WCONTINUED);'
  test "$(sed -n '61p' src/io/errno.rs)" = '        Self::from_raw_os_error(err.raw_os_error() as _)'
  test "$(sed -n '432p' src/process/wait.rs)" = '    backend::process::syscalls::waitpid(pid, waitopts)'
  backend=src/backend/linux_raw/process/syscalls.rs
  sed -n '289s/_waitpid(Pid::as_raw(pid), waitopts)/wait4(io, raw_pid(pid), waitopts)/p' "$backend" > "$out/waitpid.rs"
  {
    echo '{'
    sed -n '303,311p' "$backend" | sed \
      -e 's/MaybeUninit::<i32>::uninit()/None/' \
      -e 's/ret_c_int(syscall!(/decode_c_int(io.wait4(/; s/__NR_wait4/RUSTIX_WAIT4/' \
      -e 's/c_int(pid as _)/pid/; s/c_int(waitopts.bits() as _)/waitopts/; s/zero()/0/' \
      -e 's/Ok(Pid::from_raw(pid).map(|pid| (pid, WaitStatus::new(status.assume_init()))))/read_status(pid, status)/'
    echo '}'
  } > "$out/wait4.rs"
  test "$(sed -n '86p' src/process/wait.rs)" = '        Self(status)'
  test "$(sed -n '92p' src/process/wait.rs)" = '        self.0'
  test "$(sed -n '86p' src/pid.rs)" = '        self.0.get()'
  {
    echo '{'
    sed -n '92,95p' src/pid.rs | sed 's/pid.0.get()/pid/'
    echo '}'
  } > "$out/raw-pid.rs"

  conv=src/backend/linux_raw/conv.rs
  reg=src/backend/linux_raw/reg.rs
  err=src/backend/linux_raw/io/errno.rs
  test "$(sed -n '358p' "$err")" = '    pub const INTR: Self = Self::from_errno(errno::EINTR);'
  test "$(sed -n '922p' "$conv")" = '    try_decode_c_int(raw)'
  test "$(sed -n '193p' "$reg")" = '        range.contains(&(self.raw as isize))'
  test "$(sed -n '134p' "$reg")" = '        let c_int_ = bits as c::c_int;'
  {
    echo '{'
    sed -n '105p;108,109p;111p' "$err" | sed \
      -e 's/raw.is_in_range(-4095\.\.0)/-4095 <= raw \&\& raw < 0/' \
      -e 's/unsafe { Errno(raw.decode_error_code()) }/errno(error_bits(raw))/' \
      -e 's/raw.decode_c_int()/raw as i32/'
    echo '}'
  } > "$out/reply.rs"
  {
    echo '{'
    sed -n '69,72p' src/io/errno.rs | sed \
      -e 's/match f()/match observed/; s/Errno::INTR/RUSTIX_EINTR/'
    echo '}'
  } > "$out/retry.rs"

  cd ${vendor}/linux-raw-sys-0.12.1
  sha256sum --check --strict <<'HASHES'
  11ce9980908523605e6ce4c3bb5f1844d1cdd9f0633c1415070e07c084a725ae  src/aarch64/general.rs
  254249277e24d0a78c4e0c0b6f16f1c6584df42630680532e2688c4f1607c96e  src/x86_64/general.rs
  a2be41bad1ccce448bd6d344936fb959217d1ea9047c97a9f460de3695dbcb51  src/aarch64/errno.rs
  a2be41bad1ccce448bd6d344936fb959217d1ea9047c97a9f460de3695dbcb51  src/x86_64/errno.rs
  HASHES
  arch=src/${stdenv.hostPlatform.parsed.cpu.name}
  sed -n \
    -e 's/pub const __NR_wait4: u32 = \(.*\);/const RUSTIX_WAIT4: u32 = \1;/p' \
    -e 's/pub const W\(NOHANG\|UNTRACED\|CONTINUED\): u32 = \(.*\);/const RUSTIX_\1: u32 = \2;/p' \
    "$arch/general.rs" > "$out/constants.rs"
  sed -n 's/pub const EINTR: u32 = \(.*\);/const RUSTIX_EINTR: i32 = \1;/p' "$arch/errno.rs" >> "$out/constants.rs"
  for fragment in native waitpid wait4 raw-pid reply retry constants cleanup-probe cleanup-loop; do
    test -s "$out/$fragment.rs"
  done
''
