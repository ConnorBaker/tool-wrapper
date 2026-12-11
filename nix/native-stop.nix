{ muslSrc, runCommand }:
runCommand "linux-native-stop" { } ''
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
        -e 's/check_errno(unsafe { libc::raise(self.signal) })/let raw = native.raise(signal); check_errno(native, raw)/' \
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

  cd ${muslSrc}
  sha256sum --check <<'HASHES'
  f552c570774c9092b83cae411681e9036550dbf8078348b06a1abf8171ce3646  src/signal/sigaction.c
  48c66663ec46741ef28ff42d21a6bc61cf44d65896271c3515209872e9b1f6bf  src/signal/sigprocmask.c
  2c662f584cb042b82cf69608aeb11a27bde26066610877fbfc7a5f8de29d43fc  src/signal/raise.c
  a08decb52c73a8e01d47f1ff8afd9c18e7ac942a66037aba5402e5daa387b079  src/thread/pthread_sigmask.c
  HASHES
  for fragment in new install_default raise unblock reblock restore report; do
    test -s "$out/$fragment.rs"
  done
''
