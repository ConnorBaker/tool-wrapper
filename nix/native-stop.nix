{
  gnuSrc,
  muslSrc,
  runCommand,
  vendor,
  xz,
}:
runCommand "linux-native-stop" { nativeBuildInputs = [ xz ]; } ''
  mkdir -p "$out"
  app=${../src/process.rs}
  sed -n '/^impl LinuxStop/,/^}/p; /^impl signals::StopIo for LinuxStop/,/^}/p' "$app" > "$TMPDIR/stop"

  # Interpret C buffers as values and keep the operation, arguments and result
  # from each shipped call. Two-phase borrows are explicit in Verus.
  stop_body() {
    {
      echo '{'
      awk -v start="^    fn $1[(]" '$0 ~ start,/^    }/' "$TMPDIR/stop" | sed '1d;$d' | sed \
        -e 's/let only = unsafe {/let only = {/' \
        -e '/^        unsafe {$/d; /^        }$/d' \
        -e 's/let mut action: libc::sigaction = std::mem::zeroed()/let mut action = empty_action()/' \
        -e 's/let mut saved = std::mem::zeroed()/let mut saved = empty_action()/' \
        -e 's/std::mem::zeroed()/empty_mask()/' \
        -e 's/libc::SIG_DFL/0/' \
        -e 's/libc::sigemptyset(\&raw mut /sigemptyset(Libc::Musl, \&mut /' \
        -e 's/libc::sigaddset(\&raw mut /sigaddset(Libc::Musl, \&mut /' \
        -e 's/Self { signal, only }/only/' \
        -e 's/check_errno(libc::sigaction(/let raw = native.install(/' \
        -e 's/\&raw const action/\&action/; s/\&raw mut saved/\&mut saved/; s/))?;/); check_errno(native, raw)?;/' \
        -e 's/stop_syscall(libc::SYS_getpid,/stop_syscall(native, numbers.pid,/; s/stop_syscall(libc::SYS_gettid,/stop_syscall(native, numbers.tid,/; s/stop_syscall(libc::SYS_tgkill,/stop_syscall(native, numbers.send,/; s/as libc::c_long/as i64/' \
        -e 's/check_errno(unsafe {$/let raw = {/' \
        -e 's/libc::sigprocmask(/native.mask(signal, /; s/libc::SIG_/SIG_/' \
        -e 's/\&raw const self.only/only/; s/std::ptr::null_mut()/true/' \
        -e 's/^        })$/        }; check_errno(native, raw)/' \
        -e 's/check_errno(unsafe { libc::sigaction(self.signal, action, true) })/let raw = native.restore(signal, action, true); check_errno(native, raw)/' \
        -e 's/self.signal/signal/g'
      echo '}'
    } > "$out/$1.rs"
  }
  for method in new install_default raise unblock reblock restore; do
    stop_body "$method"
  done

  # Lower Result::map_err so the proof can name the mutable report slot.
  {
    echo '{'
    awk '/^fn suspend_linux\(/,/^}/' "$app" | sed '1,4d;$d' | sed \
      -e 's/signals::suspend(\&mut LinuxStop::new(signal)).map_err(|failure| {/let mut io = new_stop(native, signal); let driver = signals::suspend(\&mut io); proof! { assert(driver_result(io.phase(),driver)); } proof_decl! { let ghost original_driver = driver; } let outcome = match driver { Ok(()) => Ok(()), Err(failure) => {/' \
      -e 's/io::Error::from_raw_os_error(restore)/restore/; s/io::Error::from_raw_os_error(errno)/Err(errno)/' \
      -e 's/^    })$/    } }; proof! { assert(projected(original_driver,signal,before,*unrestored_stop,outcome)); report_law(io.phase(),original_driver,signal,before,*unrestored_stop,outcome); } (outcome, io)/'
    echo '}'
  } > "$out/report.rs"

  # Keep the argument order and error branch from the production syscall helper.
  grep -Fxq 'use libc::syscall as stop_syscall_abi;' "$app"
  {
    echo '{'
    sed -n '/^fn stop_syscall(/,/^}$/p' "$app" | sed '1d;$d' |
      sed -e 's/unsafe { stop_syscall_abi(/linux_call(native, /; s/) };/);/' \
          -e 's/as libc::c_long/as i64/g; s/as libc::c_int/as i32/g; s/check_errno(raw/check_errno(native, raw/'
    echo '}'
  } > "$out/syscall.rs"
  grep -Fq 'linux_call(native, number,' "$out/syscall.rs"

  cd "$TMPDIR"
  tar -xf ${gnuSrc} glibc-2.44/sysdeps/unix/sysv/linux/{aarch64,x86_64}/syscall.S
  sha256sum --check <<'HASHES'
  7387ad43c196848f31680d689be5a47319c2796a59cd2bd267dba2614a04fef5  glibc-2.44/sysdeps/unix/sysv/linux/aarch64/syscall.S
  7bf7a92bd5124fedd61240629ed24fa189c855e565066295e22eef494abe8ccc  glibc-2.44/sysdeps/unix/sysv/linux/x86_64/syscall.S
  HASHES
  libc=${vendor}/libc-0.2.191/src/unix/linux_like/linux
  for arch in aarch64 x86_64; do
    gnu_file="$libc/gnu/b64/$arch/mod.rs"
    if [ "$arch" = x86_64 ]; then gnu_file="$libc/gnu/b64/$arch/not_x32.rs"; fi
    musl_file="$libc/musl/b64/$arch/mod.rs"
    uapi=${vendor}/linux-raw-sys-0.12.1/src/$arch/general.rs
    {
      echo 'Numbers {'
      for pair in 'getpid pid' 'gettid tid' 'tgkill send'; do
        set -- $pair
        number=$(sed -n -E "s/^pub const __NR_$1: u32 = ([0-9]+);$/\1/p" "$uapi")
        test -n "$number"
        grep -Fxq "pub const SYS_$1: c_long = $number;" "$gnu_file"
        grep -Fxq "pub const SYS_$1: c_long = $number;" "$musl_file"
        echo "$2:''${number}i64,"
      done
      echo '}'
    } > "$out/$arch.rs"
  done

  cd ${muslSrc}
  sha256sum --check <<'HASHES'
  f886b08872fdd682257573c1808826553a76d7da57a9df0446a41082a4dcd970  src/misc/syscall.c
  5970af348d822761bd89c19c13c9f3eac14126a5ad328afb3cd7fa55ef09bb42  arch/aarch64/syscall_arch.h
  11982f6196c27975d0ab0c55e0810eaf8ff7abcf4d4166fc06917b30d025f306  arch/x86_64/syscall_arch.h
  HASHES
  grep -Fq 'return __syscall_ret(__syscall(n,a,b,c,d,e,f));' src/misc/syscall.c
  for fragment in new install_default raise unblock reblock restore report syscall aarch64 x86_64; do
    test -s "$out/$fragment.rs"
  done
''
