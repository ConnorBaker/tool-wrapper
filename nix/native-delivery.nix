{
  muslSrc,
  runCommand,
  stdenv,
  vendor,
}:
runCommand "linux-native-delivery" { } ''
  mkdir -p "$out"
  app=${../src/process.rs}
  sed -n '/^const WATCHED:/,/^};/p' "$app" | sed 's/libc:://g' > "$out/watched.rs"

  # Pass the abstract signal set and receipt fields instead of C pointers.
  {
    echo '{'
    awk '/^fn receive_signal\(/,/^}/' "$app" | sed '1d;$d' | sed \
      -e 's/MaybeUninit::<libc::siginfo_t>::zeroed()/None/' \
      -e 's/unsafe { libc::sigwaitinfo(watched, info.as_mut_ptr()) }/io.wait(watched_set, \&mut info)/' \
      -e 's/check_errno(number)/check_errno(io, number)/; s/libc::EINTR/EINTR/; s/io::Error::from_raw_os_error(error)/error/' \
      -e 's/Signal::from_named_raw(number)/named(number)/' \
      -e 's/unsafe { info.assume_init_ref().si_code } == libc::SI_KERNEL/read_code(info) == SI_KERNEL/'
    echo '}'
  } > "$out/receive.rs"
  {
    echo '{'
    awk '/^fn check_errno\(/,/^}/' "$app" | sed '1d;$d' |       sed 's/unsafe { \*libc::__errno_location() }/io.errno()/'
    echo '}'
  } > "$out/errno.rs"
  {
    echo '{'
    awk '/^fn watched_signals\(/,/^}/' "$app" | sed '1d;$d' | sed \
      -e '/^    unsafe {$/d; /^    }$/d' \
      -e 's/std::mem::zeroed()/Mask { numbers: verus_exec_expr!(Ghost(Set::empty())) }/' \
      -e 's/libc::sigemptyset(\&raw mut watched);/sigemptyset(\&mut watched);/' \
      -e '/for number in WATCHED.members() {/c\        let members = WATCHED.members(); let mut i = 0; #[verus_spec(invariant i <= members.len(), members@ == seq![1,15,10,12,2,3,20,21,22,18,17], watched.numbers@ == prefix(members@, i as nat), decreases members.len() - i)] while i < members.len() { let number = members[i];' \
      -e 's/libc::sigaddset(\&raw mut watched, number);/sigaddset(\&mut watched, number); proof! { assert(prefix(members@,(i + 1) as nat) == prefix(members@,i as nat).insert(number)); } i += 1;/'
    echo '}'
  } > "$out/mask.rs"
  sed -i '/^        watched$/i\        proof! { complete_mask(members@); }' "$out/mask.rs"

  sed -n 's/completion::propagate(\&mut LinuxExit, status)/completion::propagate(io, status)/p' "$app" > "$out/exit.rs"
  sed -n '/^impl completion::ExitIo for LinuxExit/,/^}/p' "$app" > "$TMPDIR/exit"
  exit_body() {
    {
      echo '{'
      awk -v start="^    fn $1[(]" '$0 ~ start,/^    }/' "$TMPDIR/exit" | sed '1d;$d' | sed \
        -e 's/unsafe { libc::signal(signal, libc::SIG_DFL) }/self.native.reset(signal, 0)/' \
        -e 's/unsafe { libc::raise(signal) }/self.native.raise(signal)/' \
        -e '/^        unsafe {$/d; /^        }$/d' \
        -e 's/std::mem::zeroed()/Mask { numbers: verus_exec_expr!(Ghost(Set::empty())) }/' \
        -e 's/libc::sigemptyset(\&raw mut only)/self.native.empty(\&mut only)/' \
        -e 's/libc::sigaddset(\&raw mut only, signal)/self.native.add(\&mut only, signal)/' \
        -e 's/libc::sigprocmask(libc::SIG_UNBLOCK, \&raw const only, std::ptr::null_mut())/self.native.mask(SIG_UNBLOCK, \&only, true)/'
      echo '}'
    } > "$out/exit-$1.rs"
  }
  for method in reset unblock raise; do
    exit_body "$method"
  done

  # The active 64-bit musl route has no timeout and retries raw EINTR.
  (
    cd ${muslSrc}
    sha256sum --check <<'HASHES'
  81bb0d0abe09554c24ee017b7330294a32eaaa9fa1554c5fc14f826336616a5f  src/signal/sigwaitinfo.c
  b4a019683d8993f48d6337acb3587fa522c45bc02e138d7c78008bf7918f702f  src/signal/sigtimedwait.c
  9cd943f0b64dc05f8e4e6e44ed996c37c26e11a6fcbcb6c909efc74fa3fe63b3  src/signal/sigemptyset.c
  cd1ca87b0c108ddb9fbb90f0fb869c9f051aacb0b483d542d2a7588873f7e558  src/signal/sigaddset.c
  HASHES
    test "$(sed -n '5p' src/signal/sigwaitinfo.c)" = "$(printf '\treturn sigtimedwait(mask, si, 0);')"
    test "$(sed -n '30p' src/signal/sigtimedwait.c)" = "$(printf '\twhile (ret==-EINTR);')"
  )

  cd ${vendor}/rustix-1.1.6
  echo '666c0678a2da8bb309fade625016982c7dbe4313da9d74dfed99eac5d8c50a7c  src/signal.rs' | sha256sum --check
  test "$(sed -n '273p' src/signal.rs)" = '            Self::from_named_raw_nonzero(sig)'
  test "$(sed -n '204p' src/signal.rs)" = '        self.0.get()'
  signals='HUP INT QUIT USR1 USR2 TERM TSTP TTIN TTOU CONT CHLD'
  {
    echo '{ match number {'
    for s in $signals; do
      sed -n "s/^ *c::SIG$s => Some(Self::\([A-Z0-9]*\)),/SIG$s => Some(RUSTIX_\1),/p" src/signal.rs
    done
    echo '_ => None, } }'
  } > "$out/named.rs"
  for s in $signals; do
    sed -n "s/^ *pub const \([A-Z0-9]*\): Self = Self(unsafe { NonZeroI32::new_unchecked(c::SIG$s) });/const RUSTIX_\1: i32 = SIG$s;/p" src/signal.rs
  done > "$out/rustix.rs"

  cd ${vendor}/linux-raw-sys-0.12.1
  sha256sum --check <<'HASHES'
  11ce9980908523605e6ce4c3bb5f1844d1cdd9f0633c1415070e07c084a725ae  src/aarch64/general.rs
  254249277e24d0a78c4e0b6f16f1c6584df42630680532e2688c4f1607c96e  src/x86_64/general.rs
  a2be41bad1ccce448bd6d344936fb959217d1ea9047c97a9f460de3695dbcb51  src/aarch64/errno.rs
  a2be41bad1ccce448bd6d344936fb959217d1ea9047c97a9f460de3695dbcb51  src/x86_64/errno.rs
  HASHES
  abi=src/${stdenv.hostPlatform.parsed.cpu.name}
  for s in $signals; do
    sed -n "s/^pub const SIG$s: u32 = \(.*\);/const SIG$s: i32 = \1;/p" "$abi/general.rs"
  done > "$out/constants.rs"
  sed -n 's/^pub const SIG_\(BLOCK\|UNBLOCK\): u32 = \(.*\);/const SIG_\1: i32 = \2;/p' "$abi/general.rs" > "$out/mask-operations.rs"
  cat "$out/mask-operations.rs" >> "$out/constants.rs"
  sed -n 's/^pub const SI_KERNEL: u32 = \(.*\);/const SI_KERNEL: i32 = \1;/p' "$abi/general.rs" >> "$out/constants.rs"
  sed -n 's/^pub const EINTR: u32 = \(.*\);/const EINTR: i32 = \1;/p' "$abi/errno.rs" >> "$out/constants.rs"

  for fragment in watched receive errno mask named rustix constants exit exit-reset exit-unblock exit-raise; do
    test -s "$out/$fragment.rs"
  done
''
