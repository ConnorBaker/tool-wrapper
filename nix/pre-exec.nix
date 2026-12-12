{
  runCommand,
  rustPlatform,
  muslSrc,
  gnuSrc,
  staticRustLibSrc,
  vendor,
  xz,
}:
runCommand "rust-linux-pre-exec" { nativeBuildInputs = [ xz ]; } ''
  cat > expected <<'HASHES'
  1c0f874f1835e5befa6e8bdd65450903f475248b525d3b7b5e1ce861311a21d0  sys/process/unix/unix.rs
  44b7650a8fba666cd49bcf6af7e34c28a53bb0a49c2c6730f9516989db703bbd  sys/process/unix/common.rs
  bdb7c2b35e531e63075cf71948872388a90589aa3b40fbe2788a13c0e5c8d9d1  os/unix/process.rs
  c9997415bf1c89a9deb3d6f12840abfd58dc91b6e43c8a16095fc34dd216072c  sys/net/connection/socket/unix.rs
  7ae90a0b33ebe207a7025ea0637ea4b9be1ac15631079bb2ef1079a9c3d0142d  sys/fd/unix.rs
  6c706c9a79d6a6ca3870a605800d7a74ba98cf41764c12cd4538a37812bba6aa  sys/pal/unix/mod.rs
  ff3d8dab421d35123cce1a8fc54e579ed9f5a13b55f34c39d92be9371394e426  rt.rs
  HASHES
  for source in ${rustPlatform.rustLibSrc} ${staticRustLibSrc}; do
    (cd "$source/std/src" && sha256sum --check --strict) < expected
  done
  cd ${staticRustLibSrc}/std/src
  mkdir -p "$out"

  # Model the owned closure by its captured setup. Keep the body, including
  # the non-returning exit, as a separate checked transition.
  awk '/^            command.pre_exec\(move \|\| \{/,/^            \}\);/' ${../src/process.rs} > "$TMPDIR/hook"
  {
    echo '{'
    sed '1d;$d' "$TMPDIR/hook" | sed \
      -e 's/\&mut LinuxParentDeath, \&mut LinuxSignalIo, \&setup/death, signals, setup/' \
      -e 's/Ok(())/Ok(launch::ChildStep::Exec)/; s/libc::_exit(code)/Ok(launch::ChildStep::Exit(code))/'
    echo '}'
  } > "$out/hook.rs"
  test "$(head -n 1 "$TMPDIR/hook")" = '            command.pre_exec(move || {'
  test "$(sed -n '244p' os/unix/process.rs)" = '        self.as_inner_mut().pre_exec(Box::new(f));'
  sed -n '323s/self.closures.push(f);/command.push(hook)/p' sys/process/unix/common.rs > "$out/register.rs"

  reader=sys/process/unix/unix.rs
  sed -n '470s/.*|| !self.get_closures().is_empty()/!command.is_empty()/p' "$reader" > "$out/fork.rs"
  # Keep the sender's fallback, footer and packet bytes. Lower integer
  # endian operations and owned io::Error to their value views.
  sed -n '60s/.*\*b"\(.\)\(.\)\(.\)\(.\)";/[b\x27\1\x27, b\x27\2\x27, b\x27\3\x27, b\x27\4\x27]/p' "$reader" > "$out/footer.rs"
  {
    echo '{'
    sed -n '105,116p' "$reader" | sed \
      -e 's/err.raw_os_error()/raw/; s/libc::EINVAL/EINVAL/; s/as u32/#[verifier::truncate] as u32/' \
      -e 's/CLOEXEC_MSG_FOOTER/footer/g' \
      -e 's/let errno = errno.to_be_bytes()/let errno = encode_bytes(errno)/; s/\(raw.unwrap_or(EINVAL)\) #\[verifier::truncate\] as u32/#[verifier::truncate] (\1 as u32)/'
    echo 'bytes'
    echo '}'
  } > "$out/encode.rs"
  sed -n '148s/.*let errno = i32::from_be_bytes(errno.try_into().unwrap());/decode_bytes(errno)/p' "$reader" > "$out/decode.rs"
  test "$(sed -n '104p' "$reader")" = '            let Err(err) = unsafe { self.do_exec(theirs, envp.as_ref()) };'
  test "$(sed -n '120p' "$reader")" = '            rtassert!(output.write(&bytes).is_ok());'
  test "$(sed -n '121p' "$reader")" = '            unsafe { libc::_exit(1) }'
  test "$(sed -n '140p' "$reader")" = '                Ok(0) => return Ok((p, ours)),'
  test "$(sed -n '149p' "$reader")" = '                    assert!(p.wait().is_ok(), "wait() should either return Ok or panic");'
  test "$(sed -n '150p' "$reader")" = '                    return Err(Error::from_raw_os_error(errno));'
  test "$(sed -n '152p' "$reader")" = '                Err(ref e) if e.is_interrupted() => {}'
  muslSrc=${muslSrc}
  tar -xf ${gnuSrc} -C "$TMPDIR" glibc-2.44/sysdeps/unix/sysv/linux/{socketpair.c,kernel-features.h}
  gnuSrc="$TMPDIR/glibc-2.44"
  source ${./launch-channel.sh}

  # Keep the native arm and parent adapter around the two returning calls.
  # The raw backend returns a nonnegative parent number, with zero mapping
  # to absence. The prctl effect receives its Linux operation and signal.
  source=${../src/process.rs}
  {
    echo '{'
    awk '/^    fn arm_kill\(/,/^    }/' "$source" | sed '1d;$d' | sed \
      -e 's/rustix::process::set_parent_process_death_signal(/pdeath(\&mut self.0, /' \
      -e 's/Signal::KILL/SIGKILL/'
    echo '}'
  } > "$out/arm.rs"
  sed -n 's/rustix::process::getppid().map(Pid::as_raw_pid)/ppid(\&mut self.0)/p' "$source" > "$out/parent.rs"
  cd ${vendor}/rustix-1.1.6
  sha256sum --check --strict <<'HASHES'
  493da650e869e098c34390c2e9b9be8dfd7cfdfdf0139bbdae1f86639c5d9e92  src/process/prctl.rs
  71d82dcce9d3cad4bf4cbfa343be688146829e8d111934e16b5766e066ead36a  src/process/id.rs
  f2d930577d97dc9962f6f850d9b5c6fa058b3f15237d94e94543dbc7b33748eb  src/backend/linux_raw/process/syscalls.rs
  31b5cb3f0bb0674a07beb67026a23520d061217b034f40ccaa53c06ddff58336  src/pid.rs
  HASHES
  sed -n '54s/.*= \(.*\);/\1/p' src/process/prctl.rs > "$out/pdeath-constant.rs"
  {
    echo '{'
    sed -n '67,68p' src/process/prctl.rs | sed \
      -e 's/signal.map_or(0_usize, |signal| signal.as_raw() as usize)/signal.unwrap_or(0)/' \
      -e 's/unsafe { prctl_2args(PR_SET_PDEATHSIG, signal as \*mut _) }.map(|_r| ())/io.prctl(PR_SET_PDEATHSIG, signal)/'
    echo '}'
  } > "$out/prctl.rs"
  test "$(sed -n '138p' src/process/id.rs)" = '    backend::process::syscalls::getppid()'
  test "$(sed -n '64p' src/backend/linux_raw/process/syscalls.rs)" = '        let ppid = ret_c_int_infallible(syscall_readonly!(__NR_getppid));'
  test "$(sed -n '65p' src/backend/linux_raw/process/syscalls.rs)" = '        Pid::from_raw(ppid)'
  {
    echo '{'
    sed -n '45,48p' src/pid.rs | sed \
      -e 's/match NonZeroI32::new(raw)/match raw/; s/^ *None => None,/0 => None,/; s/Some(non_zero) => Some(Self(non_zero)),/pid if pid != 0 => Some(pid),/; s/0 => None,/_ => None,/'
    echo '}'
  } > "$out/pid.rs"
  for name in hook register fork footer encode decode arm parent pdeath-constant prctl pid; do
    test -s "$out/$name.rs"
  done
''
