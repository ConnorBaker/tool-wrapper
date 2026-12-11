{
  runCommand,
  rustPlatform,
  src,
  staticRustLibSrc,
  vendor,
}:
runCommand "tool-wrapper-native-invocation" { } ''
  mkdir -p "$out"
  cd ${vendor}/libc-0.2.191
  sha256sum --check <<'HASHES'
  5983e1f99a999167c43249a3961a6db10290f6fb15b65ef285796dd05a034c2d  src/unix/mod.rs
  39afa8f72bdb7f6afa0dc9bed7e35ae0e78015dcbe520809a6324b8e58f3ca3c  src/unix/linux_like/mod.rs
  14b34f908d2cbd0a482c874ed3ed7fb7de0d5a31ab02bda509b7ff6afe061243  src/unix/linux_like/linux_l4re_shared.rs
  74a2f066d6de433e55895b8f266c1e548fe6b511e6eff31be29acd9d0b6ca296  src/unix/linux_like/linux/musl/mod.rs
  HASHES
  echo 'vstd::prelude::verus! {' > "$out/constants.rs"
  sed -n \
    -e 's/^ *pub const \(SIG_DFL\|SIG_IGN\|SIG_ERR\): sighandler_t = \(.*\) as sighandler_t;/pub const \1: usize = \2;/p' \
    -e 's/^ *pub const \(F_GETFD\|F_SETFD\|FD_CLOEXEC\|SIGPIPE\|EINTR\|EBADF\): c_int = \(.*\);/pub const \1: i32 = \2;/p' \
    src/unix/mod.rs src/unix/linux_like/mod.rs src/unix/linux_like/linux_l4re_shared.rs >> "$out/constants.rs"
  echo '}' >> "$out/constants.rs"
  test "$(wc -l < "$out/constants.rs")" -eq 11

  # Linux's std error reads the same thread-local slot as the explicit capture code.
  for platform in ${rustPlatform.rustLibSrc} ${staticRustLibSrc}; do
    (cd "$platform/std/src" && sha256sum --check) <<'HASHES'
  78710ae8be5b0d60e00bc265e13e99ce3bbe7e43b597d4e415f84f8be827ee75  io/error.rs
  f61c893fce373f4234a7a304ec1314984857189040431ff9a415b6a55b9fe8dc  ../../core/src/io/error.rs
  4ac04298541758028422e9460960618d460d7ea1b9d627a34d7e224809ed452d  sys/io/error/unix.rs
  HASHES
  done
  sed -n '44s/Error::from_raw_os_error(errno())/kernel.errno()/p' \
    ${staticRustLibSrc}/std/src/io/error.rs > "$out/last_error.rs"

  reader=${src}/src/process/invocation.rs
  grep -Fxq 'use libc::SIGPIPE;' "$reader"
  grep -Fxq 'use std::sync::atomic::{AtomicU8, Ordering};' "$reader"
  grep -Fxq 'impl caller::Capture for StartupQueries {' "$reader"
  grep -Fxq 'impl caller::RestoreIo for Restore {' "$reader"
  fragment() {
    echo '{'
    sed -n "$1" "$reader" | sed '1d;$d'
    echo '}'
  }

  # Interpret the single static by one PAtomic permission, in initializer order.
  test "$(sed '/^mod tests {$/,/^}$/d' "$reader" | awk '/\<INVOCATION\>/{n++} END {print n}')" -eq 3
  sed -n 's/^static INVOCATION: AtomicU8 = \(.*\);$/\1/p' "$reader" > "$out/word.rs"
  fragment '/^pub extern "C" fn save_invocation()/,/^}$/p' |
    sed 's/\&mut StartupQueries/\&mut io/' > "$out/capture.rs"
  fragment '/^    fn save(\&mut self, bits: u8)/,/^    }$/p' |
    sed 's/INVOCATION\.store(\(.*\), Ordering::Relaxed)/word.store(permission, \1)/'     > "$out/save.rs"
  fragment '/^pub fn caller_state()/,/^}$/p' |
    sed 's/INVOCATION\.load(Ordering::Relaxed)/word.load(permission)/' > "$out/load.rs"

  # Retain all literal operands, tests, and selected return values. Bind the
  # native output pointer to writable handler storage with the Rust field type.
  fragment '/^    fn query(\&mut self, probe: caller::Probe)/,/^    }$/p' | sed \
    -e '/const { assert!(libc::EINTR == caller::INTERRUPTED) }/d' \
    -e 's/unsafe { libc::fcntl(\(.*\)) }/kernel.get_flags(\1)/' \
    -e 's/MaybeUninit::<libc::sigaction>::uninit()/None/' \
    -e 's/unsafe { libc::sigaction(\(.*\), std::ptr::null(), action.as_mut_ptr()) }/kernel.sigaction(\1, None, \&mut action)/' \
    -e 's/unsafe { (\*action.as_ptr()).sa_sigaction }/handler_of(action)/' \
    -e 's/unsafe { \*libc::__errno_location() }/kernel.errno()/' > "$out/query.rs"
  fragment '/^pub fn set_descriptor_flags(/,/^}$/p' |
    sed 's/unsafe { libc::fcntl(\(.*\)) }/kernel.set_flags(\1)/' > "$out/set.rs"
  fragment '/^    fn close_on_exec(\&mut self, fd: u32)/,/^    }$/p' | sed \
    -e 's/set_descriptor_flags(fd/set_descriptor_flags(kernel, fd/' \
    -e 's/io::Error::last_os_error()/last_error(kernel)/' \
    -e 's/error.raw_os_error()/Some(error)/' > "$out/mark.rs"
  fragment '/^pub(super) fn ignore_sigpipe()/,/^}$/p' | sed \
    -e 's/unsafe { libc::signal(\(.*\)) }/kernel.signal(\1)/' \
    -e 's/io::Error::last_os_error()/last_error(kernel)/' > "$out/ignore.rs"
  sed -n 's/.*then_some(move || \(caller::restore(.*)\))/\1/p' "$reader" |
    sed 's/\&mut Restore, self/\&mut io, state/' > "$out/restore.rs"
  fragment '/^    fn ignore_pipe(\&mut self)/,/^    }$/p' |
    sed 's/ignore_sigpipe()/ignore_sigpipe(\&mut self.kernel)/' > "$out/restore_pipe.rs"
  for file in "$out"/*.rs; do test -s "$file"; done
''
