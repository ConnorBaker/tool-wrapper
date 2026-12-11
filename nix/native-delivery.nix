{
  gnuSrc,
  muslSrc,
  runCommand,
  stdenv,
  vendor,
  xz,
}:
runCommand "linux-native-delivery" { nativeBuildInputs = [ xz ]; } ''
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
      -e 's/std::mem::zeroed()/Mask { word: 0 }/' \
      -e 's/libc::sigemptyset(\&raw mut watched);/sigemptyset(libc, \&mut watched);/' \
      -e '/for number in WATCHED.members() {/c\        let members = WATCHED.members(); let mut i = 0; #[verus_spec(invariant i <= members.len(), members@ == seq![1,15,10,12,2,3,20,21,22,18,17], watched.word == prefix(members@, i as nat), forall|j:int| 0 <= j < members.len() ==> 1 <= #[trigger] members@[j] < 32, decreases members.len() - i)] while i < members.len() { let number = members[i];' \
      -e 's/libc::sigaddset(\&raw mut watched, number);/sigaddset(libc, \&mut watched, number); proof! { assert(prefix(members@,(i + 1) as nat) == (prefix(members@,i as nat) | (1u64 << ((number - 1) as u32)))); } i += 1;/'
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
        -e 's/std::mem::zeroed()/Mask { word: 0 }/' \
        -e 's/libc::sigemptyset(\&raw mut only)/self.native.empty(\&mut only)/' \
        -e 's/libc::sigaddset(\&raw mut only, signal)/self.native.add(\&mut only, signal)/' \
        -e 's/libc::sigprocmask(libc::SIG_UNBLOCK, \&raw const only, std::ptr::null_mut())/self.native.mask(SIG_UNBLOCK, \&only, true)/'
      echo '}'
    } > "$out/exit-$1.rs"
  }
  for method in reset unblock raise; do
    exit_body "$method"
  done

  body() {
    local start="$1"
    shift
    echo '{'
    awk -v start="$start" '$0 ~ start,/^    }/' "$app" | sed '1d;$d' | sed "$@"
    echo '}'
  }
  body '^    pub fn run_command[(]' \
    's/Self::supervise_command(/supervise_command(parent, /;s/lease)/duplicate, lease, signals, kernel, arch, libc)/' > "$out/run-command.rs"
  body '^    fn supervise_command[(]' \
    -e 's/launch::run(/drive(/;s/\&mut LinuxLaunch { saved: \(.*\) },/parent, \1,/' \
    -e 's/\&crate::files::LinuxDescriptors,/duplicate,/;s/\&mut LinuxSignalIo,/signals,/' \
    -e 's/rustix::process::getpid().as_raw_pid()/getpid(kernel, arch)/' \
    -e 's/\&watched_signals(),/\&watched_signals(libc), expected,/' > "$out/supervise-command.rs"
  body '^    fn spawn[(]' \
    's/stdio::spawn(command)/io.stdio_spawn(command)/;s/drop(handle.stdin.take());/io.close_stdin(\&mut handle);/' > "$out/spawn-mask.rs"
  body '^    fn receive[(]' \
    's/receive_signal(\&self.watched)/receive_signal(io, \&child.watched)/' > "$out/child-receive.rs"

  body '^    fn protect[(]' 's/self.saved/*saved/' > "$out/protect-guard.rs"
  {
    echo '{'
    sed -n '/^impl launch::Parent for LinuxLaunch {$/,/^}$/p' "$app" |
      sed -n '/^    fn release[(]/,/^    }/p' | sed '1,/^    ) {/d;$d;s/self.saved/*saved/'
    echo '}'
  } > "$out/release-guard.rs"
  body '^    fn drop[(]' \
    's/self.saved.take()/saved.take()/;s/setup.restore(\&mut LinuxSignalIo)/setup.restore(signals)/' > "$out/drop-guard.rs"

  # The sigset_t buffer is 128 bytes. On LP64 Linux its first 64-bit
  # word contains the whole signal domain. Zeroed Rust storage supplies the tail.
  cd "$TMPDIR"
  tar -xf ${gnuSrc} --strip-components=1 --wildcards \
    '*/signal/sigempty.c' '*/signal/sigaddset.c' \
    '*/sysdeps/unix/sysv/linux/sigsetops.h' \
    '*/sysdeps/unix/sysv/linux/bits/types/__sigset_t.h' \
    '*/sysdeps/unix/sysv/linux/internal-signals.h' \
    '*/sysdeps/unix/sysv/linux/bits/signum-arch.h' '*/bits/signum-generic.h'
  sha256sum --check <<'HASHES'
  29ecbc1f5c91f6455904f2ba653744dac471be7ff49ee744fcdf03742ef69113  signal/sigempty.c
  dcb03249ef1d316ab1c228f6c7820cee3c3b4a816fc353edf49addfd3b8b1f94  signal/sigaddset.c
  f6a032b90f3ef436d337b0a1c3290fbea5ceccc142c989b2c4ba44f2f514896c  sysdeps/unix/sysv/linux/sigsetops.h
  05291a7d38bb1d0da1ed01c09fe85fa2b1f4d5bc708e06bb930efec672db08d5  sysdeps/unix/sysv/linux/bits/types/__sigset_t.h
  5e328843535217693bbe8b1e2fa3c393cb20cf637b49e0d3ace21b10ab7e261e  sysdeps/unix/sysv/linux/internal-signals.h
  HASHES
  grep -Eq '^#define __SIGRTMIN[[:space:]]+32$' sysdeps/unix/sysv/linux/bits/signum-arch.h
  grep -Eq '^#define __SIGRTMAX[[:space:]]+64$' sysdeps/unix/sysv/linux/bits/signum-arch.h
  grep -Eq '^#define _NSIG[[:space:]]+\(__SIGRTMAX \+ 1\)$' bits/signum-generic.h
  ops=sysdeps/unix/sysv/linux/sigsetops.h
  # Valid 1..31 excludes the range check, reserved signals, and a null pointer.
  # One iteration of the GNU clearing loop writes word zero.
  sed -n '54s/set->__val\[cnt\] = 0;/{ mask.word = 0; }/p' "$ops" > "$out/gnu-empty.rs"
  {
    echo '{'
    sed -n '102,104p' "$ops" | sed \
      -e 's/unsigned long int mask = __sigmask (sig);/let bit = 1u64 << (((number - 1) % 64) as u32);/' \
      -e 's/int word = __sigword (sig);/let word = (number - 1) \/ 64; proof! { assert(word == 0); }/' \
      -e 's/set->__val\[word\] |= mask;/mask.word |= bit;/'
    echo '}'
  } > "$out/gnu-add.rs"

  # The active 64-bit musl route has no timeout and retries raw EINTR.
  (
    cd ${muslSrc}
    sha256sum --check <<'HASHES'
  81bb0d0abe09554c24ee017b7330294a32eaaa9fa1554c5fc14f826336616a5f  src/signal/sigwaitinfo.c
  b4a019683d8993f48d6337acb3587fa522c45bc02e138d7c78008bf7918f702f  src/signal/sigtimedwait.c
  9cd943f0b64dc05f8e4e6e44ed996c37c26e11a6fcbcb6c909efc74fa3fe63b3  src/signal/sigemptyset.c
  cd1ca87b0c108ddb9fbb90f0fb869c9f051aacb0b483d542d2a7588873f7e558  src/signal/sigaddset.c
  HASHES
    for arch in aarch64 x86_64; do
      grep -Fxq '#define _NSIG 65' "arch/$arch/bits/signal.h"
    done
    sed -n '6s/set->__bits\[0\] = 0;/{ mask.word = 0; }/p' src/signal/sigemptyset.c > "$out/musl-empty.rs"
    {
      echo '{'
      sed -n '6p;11p' src/signal/sigaddset.c | sed \
        -e 's/unsigned s = sig-1;/let s = (number - 1) as u32;/' \
        -e 's@set->__bits\[s/8/sizeof \*set->__bits\] |= 1UL<<(s\&8\*sizeof \*set->__bits-1);@proof! { assert(s / 8 / 8 == 0); assert((s \& 63) == s) by (bit_vector) requires s < 64; } mask.word |= 1u64 << (s \& 63);@'
      echo '}'
    } > "$out/musl-add.rs"
    test "$(sed -n '5p' src/signal/sigwaitinfo.c)" = "$(printf '\treturn sigtimedwait(mask, si, 0);')"
    test "$(sed -n '30p' src/signal/sigtimedwait.c)" = "$(printf '\twhile (ret==-EINTR);')"
  )

  (
    cd ${vendor}/libc-0.2.191
    sha256sum --check <<'HASHES'
  4b6ba534576035f3dd89d6d89c520d4c0a98f3a3e24ece70dff5970d2047d446  src/unix/linux_like/linux/gnu/b64/mod.rs
  1ce1eee49b1c7c5c02fe04b1539a0316becf0295763e3e18b1088895ed937373  src/unix/linux_like/linux/musl/b64/mod.rs
  HASHES
  )

  cd ${vendor}/rustix-1.1.6
  echo '666c0678a2da8bb309fade625016982c7dbe4313da9d74dfed99eac5d8c50a7c  src/signal.rs' | sha256sum --check
  test "$(sed -n '273p' src/signal.rs)" = '            Self::from_named_raw_nonzero(sig)'
  test "$(sed -n '204p' src/signal.rs)" = '        self.0.get()'
  (
    cd src
    sha256sum --check <<'HASHES'
  71d82dcce9d3cad4bf4cbfa343be688146829e8d111934e16b5766e066ead36a  process/id.rs
  d0b5a911940a07bb333ed709e2ecda31965a1aa979689d788af2a063272b0f43  backend/linux_raw/pid/syscalls.rs
  31b5cb3f0bb0674a07beb67026a23520d061217b034f40ccaa53c06ddff58336  pid.rs
  1bd94a915370530ef5883c16b984680c7dacb0100a660408716f4b86d0f5ea79  backend/linux_raw/conv.rs
  HASHES
    sed -n '114s/backend::pid::syscalls::getpid()/raw_getpid(io, arch)/p' process/id.rs > "$out/getpid.rs"
    sed -n '62s/Self(NonZeroI32::new_unchecked(raw))/raw/p' pid.rs > "$out/new-pid.rs"
    sed -n '86s/self.0.get()/pid/p' pid.rs > "$out/pid-word.rs"
    {
      echo '{'
      sed -n '15,16p' backend/linux_raw/pid/syscalls.rs | sed \
        -e 's/ret_usize_infallible(syscall_readonly!(__NR_getpid))/io.syscall_getpid(arch, op)/' \
        -e 's/Pid::from_raw_unchecked/from_raw_unchecked/;s/as RawPid/as i32/'
      echo '}'
    } > "$out/raw-pid.rs"
  )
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
  254249277e24d0a78c4e0c0b6f16f1c6584df42630680532e2688c4f1607c96e  src/x86_64/general.rs
  a2be41bad1ccce448bd6d344936fb959217d1ea9047c97a9f460de3695dbcb51  src/aarch64/errno.rs
  a2be41bad1ccce448bd6d344936fb959217d1ea9047c97a9f460de3695dbcb51  src/x86_64/errno.rs
  HASHES
  sed -n 's/^pub const __NR_getpid: u32 = \(.*\);/const PID_AARCH64: u32 = \1;/p' src/aarch64/general.rs > "$out/pid-opcodes.rs"
  sed -n 's/^pub const __NR_getpid: u32 = \(.*\);/const PID_X86_64: u32 = \1;/p' src/x86_64/general.rs >> "$out/pid-opcodes.rs"
  abi=src/${stdenv.hostPlatform.parsed.cpu.name}
  for s in $signals; do
    sed -n "s/^pub const SIG$s: u32 = \(.*\);/const SIG$s: i32 = \1;/p" "$abi/general.rs"
  done > "$out/constants.rs"
  sed -n 's/^pub const SIG_\(BLOCK\|UNBLOCK\): u32 = \(.*\);/const SIG_\1: i32 = \2;/p' "$abi/general.rs" > "$out/mask-operations.rs"
  cat "$out/mask-operations.rs" >> "$out/constants.rs"
  sed -n 's/^pub const SI_KERNEL: u32 = \(.*\);/const SI_KERNEL: i32 = \1;/p' "$abi/general.rs" >> "$out/constants.rs"
  sed -n 's/^pub const EINTR: u32 = \(.*\);/const EINTR: i32 = \1;/p' "$abi/errno.rs" >> "$out/constants.rs"

  for fragment in watched receive errno mask gnu-empty gnu-add musl-empty musl-add named rustix constants exit exit-reset exit-unblock exit-raise new-pid getpid pid-word raw-pid pid-opcodes spawn-mask child-receive supervise-command run-command protect-guard release-guard drop-guard; do
    test -s "$out/$fragment.rs"
  done
''
