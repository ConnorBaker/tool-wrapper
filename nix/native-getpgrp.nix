{
  runCommand,
  gnuSrc,
  muslSrc,
  xz,
}:
runCommand "native-process-group-number" { nativeBuildInputs = [ xz ]; } ''
  mkdir -p "$out"
  cd "$TMPDIR"
  tar -xf ${gnuSrc} glibc-2.44/{posix/getpgrp.c,sysdeps/unix/{make-syscalls.sh,syscall-template.S,sysv/linux/{syscalls.list,aarch64/{arch-syscall.h,sysdep.h},x86_64/{64/arch-syscall.h,sysdep.h}}}}
  cd glibc-2.44
  sha256sum --check --strict <<'HASHES'
  ea89b73b1bec261985201e9474716c19ca424f2890edfe71d1a4e94fff78c10e  posix/getpgrp.c
  5bf8c9eb6fcccad5ffa16409b95689d613b954c3beecb271392bb62c6a3a9250  sysdeps/unix/make-syscalls.sh
  93d2c8438888861ecbf31a8038fc6ef475f91ceec505ec038a15702d15f9e85c  sysdeps/unix/syscall-template.S
  03f686b820b2bff6b4e19ca0463267148ab2e49386ea58abca6dc7fcd0725660  sysdeps/unix/sysv/linux/syscalls.list
  707c3d64c74fd30c0d74c6c7e9109a683b46573241ccd3999cd0423b0f24577b  sysdeps/unix/sysv/linux/aarch64/sysdep.h
  aaef8552a67a3ddec15707ec70cb74197c6b25bb34f319756b74e9a090d64d79  sysdeps/unix/sysv/linux/x86_64/sysdep.h
  HASHES
  linux=sysdeps/unix/sysv/linux
  arm="$linux/aarch64/arch-syscall.h"
  x86="$linux/x86_64/64/arch-syscall.h"
  if grep -Eq '^#define __NR_getpgrp[[:blank:]]' "$arm"; then exit 1; fi

  # No __NR_getpgrp on arm64 leaves the ordinary C call to the encoded
  # getpgid stub. x86-64 generates the getpgrp Ei: no-errno wrapper.
  grep -Eq '^getpgid[[:blank:]]+-[[:blank:]]+getpgid[[:blank:]]+i:i[[:blank:]]+__getpgid[[:blank:]]+getpgid$' "$linux/syscalls.list"
  grep -Eq '^getpgrp[[:blank:]]+-[[:blank:]]+getpgrp[[:blank:]]+Ei:[[:blank:]]+getpgrp$' "$linux/syscalls.list"
  arm_nr=$(sed -nE 's/^#define __NR_getpgid[[:blank:]]+([0-9]+)$/\1/p' "$arm")
  x86_nr=$(sed -nE 's/^#define __NR_getpgrp[[:blank:]]+([0-9]+)$/\1/p' "$x86")
  sed -nE "s/.*return __getpgid \(([0-9]+)\);/($arm_nr,Some(\1))/p" posix/getpgrp.c > "$out/gnu-arm-request.rs"
  printf '(%s,None)\n' "$x86_nr" > "$out/gnu-x86-request.rs"

  # AArch64 PSEUDO tests the carry from cmn x0,#4095 and its libc handler
  # stores errno and sets x0 to -1. The plain return leaves x0 unchanged.
  arm_asm="$linux/aarch64/sysdep.h"
  threshold=$(sed -nE 's/^[[:blank:]]+cmn x0, #([0-9]+);.*/\1/p' "$arm_asm")
  failure=$(sed -nE 's/^[[:blank:]]+mov[[:blank:]]+x0, (-[0-9]+);.*/\1/p' "$arm_asm" | sort -u)
  grep -Fq 'b.cs .Lsyscall_error;' "$arm_asm"
  printf 'if (#[verifier::truncate] (raw as u64)) >= u64::MAX - (%su64 - 1) { %s } else { raw as i32 }\n' \
    "$threshold" "$failure" > "$out/gnu-arm-reply.rs"
  sed -nE 's/^# define ret_NOERRNO ret$/raw as i32/p' "$linux/x86_64/sysdep.h" > "$out/gnu-x86-reply.rs"

  cd ${muslSrc}
  sha256sum --check --strict <<'HASHES'
  3a8bf0f553b8be229bd5b7ceb182486c3400e54364322a1febfd9d66386db7c9  src/unistd/getpgrp.c
  4f9158fa2a76d09d5e51c432c47f3ea67eb5ded62b3964cb277791a4997b79c8  src/internal/syscall.h
  HASHES
  for arch in arm x86; do
    machine=aarch64
    if test "$arch" = x86; then machine=x86_64; fi
    nr=$(sed -nE 's/^#define __NR_getpgid[[:blank:]]+([0-9]+)$/\1/p' "arch/$machine/bits/syscall.h.in")
    sed -nE "s/.*return __syscall\(SYS_getpgid, ([0-9]+)\);/($nr,Some(\1))/p" \
      src/unistd/getpgrp.c > "$out/musl-$arch-request.rs"
  done
  sed -nE 's/.*return __syscall\(SYS_getpgid, [0-9]+\);/raw as i32/p' \
    src/unistd/getpgrp.c > "$out/musl-reply.rs"
  for fragment in gnu-arm-request gnu-x86-request gnu-arm-reply gnu-x86-reply musl-arm-request musl-x86-request musl-reply; do
    test -s "$out/$fragment.rs"
  done
''
