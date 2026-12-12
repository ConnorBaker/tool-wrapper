{
  runCommand,
  gnuSrc,
  muslSrc,
  xz,
  rustPlatform,
  src,
  staticRustLibSrc,
  vendor,
}:
runCommand "tool-wrapper-native-invocation" { } ''
  mkdir -p "$out"
  cd ${vendor}/libc-0.2.191
  sha256sum --check --strict <<'HASHES'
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

  (
    cd ${muslSrc}
    sha256sum --check --strict <<'HASHES'
  6dbdeac47ffce25607ce4b1ea6dcb6205ba7e03489ffc10e3ba5946a9c655cf7  src/fcntl/fcntl.c
  HASHES
    grep -Fq 'arg = va_arg(ap, unsigned long);' src/fcntl/fcntl.c
    for item in 'aarch64 25' 'x86_64 72'; do
      read -r arch code <<< "$item"
      grep -Eq "^#define __NR_fcntl[[:blank:]]+$code$" "arch/$arch/bits/syscall.h.in"
    done
    for header in arch/aarch64/bits/fcntl.h arch/generic/bits/fcntl.h; do
      grep -Eq '^#define F_GETFD[[:blank:]]+1$' "$header"
      grep -Eq '^#define F_SETFD[[:blank:]]+2$' "$header"
    done
    # Descriptor-flag commands take the default fcntl branch.
    sed -n '46s/return syscall(SYS_fcntl, fd, cmd, arg);/Request { opcode, fd, command, argument }/p' \
      src/fcntl/fcntl.c > "$out/musl-fcntl-call.rs"
  )

  (
    cd "$TMPDIR"
    tar --use-compress-program=${xz.bin}/bin/xz -xf ${gnuSrc} --strip-components=1 --wildcards \
      '*/sysdeps/unix/sysv/linux/fcntl64.c' '*/sysdeps/unix/sysv/linux/fcntl_nocancel.c' \
      '*/sysdeps/unix/sysv/linux/sysdep.h' '*/sysdeps/unix/sysv/linux/bits/fcntl-linux.h' \
      '*/sysdeps/unix/sysv/linux/bits/typesizes.h' '*/sysdeps/unix/sysv/linux/x86/bits/typesizes.h'
    cd sysdeps/unix/sysv/linux
    sha256sum --check --strict <<'HASHES'
  1a9e2c84a33536480b64ea3c4788ad458ae337bd11c937f8f892fa2b8e67678a  fcntl64.c
  039109d85b5bf40f746b48fd64ce406f07129728f3025d61362e2c02633b6d1a  fcntl_nocancel.c
  8f16f3485c532be1030c90a86770d19dcf74674d4480e2348b274b1ef3174c83  sysdep.h
  33ca5fffcf66a26c3c115c82ef3458f0147c86a4c6932645839d800a657222a3  bits/fcntl-linux.h
  bc1bd0286ad232605bd7a48e516714ffd20a03c7fdfd8808ad96620449759342  bits/typesizes.h
  a52fb9d6cca3d305618b036183fe11fbb1789afea64f5436197bbb058e5edf0f  x86/bits/typesizes.h
  HASHES
    # The LP64 alias and flag commands reach the noncancelling inline syscall.
    grep -Fxq 'weak_alias (__libc_fcntl64, fcntl)' fcntl64.c
    grep -Fq 'arg = va_arg (ap, void *);' fcntl64.c
    grep -Fxq '  return __fcntl64_nocancel_adjusted (fd, cmd, arg);' fcntl64.c
    grep -Eq '^#define F_GETFD[[:blank:]]+1[[:blank:]]' bits/fcntl-linux.h
    grep -Eq '^#define F_SETFD[[:blank:]]+2[[:blank:]]' bits/fcntl-linux.h
    sed -n '63s/return INLINE_SYSCALL_CALL (fcntl64, fd, cmd, (void \*) arg);/Request { opcode, fd, command, argument }/p' \
      fcntl_nocancel.c > "$out/gnu-fcntl-call.rs"
    {
      echo '{'
      sed -n '45,47p' sysdep.h | sed \
        -e 's/[[:blank:]]*\\$//' \
        -e 's/__glibc_unlikely (INTERNAL_SYSCALL_ERROR_P (sc_ret))/if (raw as u64) > 0xfffffffffffff000u64 {/' \
        -e 's/? SYSCALL_ERROR_LABEL (INTERNAL_SYSCALL_ERRNO (sc_ret))/(-1, -(raw as i32)) }/' \
        -e 's/: sc_ret;/else { (raw as i32,0) }/'
      echo '}'
    } > "$out/gnu-fcntl-return.rs"
  )

  # Linux's std error reads the same thread-local slot as the explicit capture code.
  for platform in ${rustPlatform.rustLibSrc} ${staticRustLibSrc}; do
    (cd "$platform/std/src" && sha256sum --check --strict) <<'HASHES'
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

  # Keep the source operand and lower LP64 pointers and longs to their bits.
  grep -Fxq '    unsafe { libc::fcntl(fd, command, argument) }' "$reader"
  fragment '/^fn descriptor_control(/,/^}$/p' | sed -n \
    's/let argument = \(.*\) as usize as \*mut libc::c_void;/\1 as u64/p' > "$out/gnu-fcntl-arg.rs"
  fragment '/^fn descriptor_control(/,/^}$/p' | sed -n \
    's/let argument = \(.*\) as libc::c_ulong;/\1 as u64/p' > "$out/musl-fcntl-arg.rs"
  fragment '/^pub(super) fn descriptor_flags(/,/^}$/p' | sed \
    's/descriptor_control(/fcntl(kernel, /' > "$out/get.rs"

  # Retain all literal operands, tests, and selected return values. Bind the
  # native output pointer to writable handler storage with the Rust field type.
  fragment '/^    fn query(\&mut self, probe: caller::Probe)/,/^    }$/p' |
    sed -z 's/\n        const {\n            assert!(libc::EINTR == caller::INTERRUPTED);\n        }\n/\n/; t; q 1' | sed \
    -e 's/descriptor_flags(fd)/descriptor_flags(kernel, fd)/' \
    -e 's/MaybeUninit::<libc::sigaction>::uninit()/None/' \
    -e 's/unsafe { libc::sigaction(\(.*\), std::ptr::null(), action.as_mut_ptr()) }/kernel.sigaction(\1, None, \&mut action)/' \
    -e 's/unsafe { (\*action.as_ptr()).sa_sigaction }/handler_of(action)/' \
    -e 's/unsafe { \*libc::__errno_location() }/kernel.errno()/' > "$out/query.rs"
  fragment '/^pub fn set_descriptor_flags(/,/^}$/p' |
    sed 's/descriptor_control(/fcntl(kernel, /' > "$out/set.rs"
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
