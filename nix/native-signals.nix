{
  runCommand,
  src,
  vendor,
}:
runCommand "tool-wrapper-native-signals" { } ''
  mkdir -p "$out"
  cd ${vendor}/libc-0.2.191
  gnu=src/new/glibc/sysdeps/unix/linux/bits
  musl=src/unix/linux_like/linux/musl/b64
  sha256sum --check --strict <<'HASHES'
  5983e1f99a999167c43249a3961a6db10290f6fb15b65ef285796dd05a034c2d  src/unix/mod.rs
  c6b0e26973a1a846f4fb56900319c931612fcf0c8c73099b057782f1238f44e2  src/new/glibc/sysdeps/unix/linux/bits/sigaction.rs
  bd0aab1a7482d63836612519a616ce8bb9e651f3c54072317e9028847f6c210a  src/new/glibc/sysdeps/unix/linux/bits/signum_arch.rs
  931ec26fa7829cdc7111f198e4aeb1ca1fca67765a0e6407022df16f48081e14  src/unix/linux_like/linux/musl/b64/aarch64/mod.rs
  03dc353645cc4d6169bd624e445a73d768bf8520ca2f2385a104882a75fe4d12  src/unix/linux_like/linux/musl/b64/x86_64/mod.rs
  HASHES
  constants() {
    sed -n 's/^pub const \(SIGCHLD\|SIG_BLOCK\|SIG_UNBLOCK\|SIG_SETMASK\): c_int = \(.*\);/pub const \1: i32 = \2;/p' "$@" |
      sed 's/= 0x000000;/= 0;/; s/= 0x01;/= 1;/' | sort
  }
  constants "$gnu/sigaction.rs" "$gnu/signum_arch.rs" > "$out/constants.rs"
  test "$(wc -l < "$out/constants.rs")" -eq 4
  constants "$musl/aarch64/mod.rs" | diff - "$out/constants.rs"
  constants "$musl/x86_64/mod.rs" | diff - "$out/constants.rs"
  sed -n 's/^pub const \(SIG_DFL\|SIG_IGN\): sighandler_t = \(.*\) as sighandler_t;/pub const \1: usize = \2;/p' \
    src/unix/mod.rs >> "$out/constants.rs"
  test "$(wc -l < "$out/constants.rs")" -eq 6
  sed -i '1iuse vstd::prelude::*; verus! {' "$out/constants.rs"
  echo '}' >> "$out/constants.rs"

  cd "$TMPDIR"
  reader=${src}/src/process/linux.rs
  grep -Fxq 'use libc::SIGCHLD;' "$reader"
  sed -n '/^impl signals::SignalIo for LinuxSignalIo {$/,/^}$/p' "$reader" > adapter.rs
  grep -Fxq '    type Mask = libc::sigset_t;' adapter.rs
  grep -Fxq '    type Child = libc::sigaction;' adapter.rs
  grep -Fxq '    type Error = io::Error;' adapter.rs
  # Interpret initialized raw out pointers as writable optional slots. Native
  # selectors, input values, return branches, and errno reads stay in the body.
  for method in block default_child restore_child restore_mask; do
    zero=zero_action
    if [ "$method" = block ]; then zero=zeroed; fi
    {
      echo '{'
      sed -n "/^    fn $method(/,/^    }$/p" adapter.rs | sed '1d;$d' | sed \
        -e '/^ *unsafe {$/d; /^        }$/d; s/unsafe { //g; s/ })/)/g' \
        -e "s/let mut original = std::mem::zeroed();/let mut original = Some($zero());/" \
        -e 's/let mut action: libc::sigaction = std::mem::zeroed();/let mut action: Action = zero_action();/' \
        -e 's/\&raw const action/\&action/; s/\&raw mut /\&mut /g; s/std::ptr::null_mut()/\&mut None/' \
        -e 's/libc::\(sigprocmask\|sigaction\|sigemptyset\)(/kernel.\1(/g' \
        -e 's/check(/checked!(kernel, /; s/Ok(original)/Ok(saved(original))/'
      echo '}'
    } > "$out/$method.rs"
    test "$(wc -l < "$out/$method.rs")" -gt 2
  done
  sed -n '/^fn check(result:/,/^}$/p' "$reader" | sed '1d;$d' |
    sed 's/check_errno(result)/check_errno(kernel, result)/; s/io::Error::from_raw_os_error/io::from_raw_os_error/' > "$out/check.rs"
  sed -n '/^fn check_errno(result:/,/^}$/p' "$reader" | sed '1d;$d' |
    sed 's/unsafe { \*libc::__errno_location() }/kernel.read_errno()/' > "$out/check_errno.rs"
''
