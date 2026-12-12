set -euo pipefail

gnu=$1
rust=$2/std/src/sys/fs/unix.rs
musl=$3
out=$4

# First select the fd, then finish the stream allocation and close the
# original fd. The GNU libc lock belongs to the same allocation.
grep -Fxq '  __libc_lock_fini (dirp->lock);' "$gnu/closedir.c"
grep -Fxq '#define __libc_lock_fini(NAME) ((void) 0)' "$gnu/sysdeps/nptl/libc-lockP.h"
{
  echo '{'
  sed -n '44p;50p;52p' "$gnu/closedir.c" | sed \
    -e 's/fd = dirp->fd;/let fd = io.stored(dir);/' \
    -e 's/free ((void \*) dirp);/let _ = io.free_stream(dir,0);/' \
    -e 's/return __close_nocancel (fd);/syscall_gnu(io,abi,fd,verus_exec_expr!(Ghost(Some(dir))))/'
  echo '}'
} > "$out/gnu-closedir.rs"
sed -n '26s/return INLINE_SYSCALL_CALL (close, fd);/io.kernel_close(opcode,fd)/p' \
  "$gnu/close_nocancel.c" > "$out/gnu-stream-close-syscall.rs"
grep -Fxq 'weak_alias (__close, close)' "$gnu/close.c"
sed -n '27s/return SYSCALL_CANCEL (close, fd);/io.kernel_close(opcode,fd)/p' \
  "$gnu/close.c" > "$out/gnu-raw-close-syscall.rs"
sed -n '27s/return dirp->fd;/io.stored(dir)/p' "$gnu/dirfd.c" > "$out/gnu-stream-dirfd.rs"

(
  cd "$musl"
  sha256sum --check --strict <<'HASHES'
c236260612a87f37a444fb91beac28ef742149e94dc657940b03187db226ff69  src/malloc/free.c
c8c06d9847b3cfce57fd1067e8c886370bdfb81c0d198573871721b20a7e817b  src/malloc/mallocng/free.c
56268d71ebb44e1b105850c57c7d47657b984a308df6575e6e6979f7c67363c6  src/malloc/mallocng/glue.h
ad3997af84eacba8b1c232ce5e7d6fdd82a664e2bf521b5dc945817d38d699b7  src/malloc/oldmalloc/malloc.c
a094ee091f0afc34789be384d450e8c5960d14d651ee924f6e08542554202ca4  src/aio/aio.c
HASHES
  grep -Eq '^#define __NR_close[[:space:]]+57$' arch/aarch64/bits/syscall.h.in
  grep -Eq '^#define __NR_close[[:space:]]+3$' arch/x86_64/bits/syscall.h.in
  grep -Fxq 'weak_alias(dummy, __aio_close);' src/unistd/close.c
  # Both variants return their input; successful termination of POSIX AIO
  # activity owned by another caller is excluded from this release port.
  test "$(sed -n '402p' src/aio/aio.c | tr -d '[:blank:]')" = 'returnfd;'
  sed -n '8s/return fd;/fd/p' src/unistd/close.c > "$out/stream-close-aio.rs"
  sed -n '6s/return d->fd;/io.stored(dir)/p' src/dirent/dirfd.c > "$out/musl-stream-dirfd.rs"
  {
    echo '{'
    sed -n '8,10p' src/dirent/closedir.c | sed \
      -e 's/int ret = close(dir->fd);/let fd = io.stored(dir); let (raw,ret,errno) = syscall_musl(io,abi,fd,verus_exec_expr!(Ghost(Some(dir))));/' \
      -e 's/free(dir);/let kept = io.free_stream(dir,errno);/' \
      -e 's/return ret;/(raw,ret,kept)/'
    echo '}'
  } > "$out/musl-closedir.rs"
  {
    echo '{'
    sed -n '15,18p' src/unistd/close.c | sed \
      -e 's/fd = __aio_close(fd);/let fd = aio_slot(fd);/' \
      -e 's/int r = __syscall_cp(SYS_close, fd);/let raw = io.kernel_close(opcode,fd); let mut r = raw;/' \
      -e 's/if (r == -EINTR) r = 0;/if r == -(EINTR as i64) { r = 0; }/' \
      -e 's/return __syscall_ret(r);/let (value,errno) = musl_return(r); (raw,value,errno)/'
    echo '}'
  } > "$out/musl-stream-close-syscall.rs"
  test "$(sed -n '125p;149p' src/malloc/mallocng/free.c | tr -d '[:blank:]')" = "$(printf '%s\n%s' 'errno=e;' 'errno=e;')"
  test "$(sed -n '491p;506p' src/malloc/oldmalloc/malloc.c | tr -d '[:blank:]')" = "$(printf '%s\n%s' 'errno=e;' 'errno=e;')"
)
grep -Fxq '            let fd = unsafe { libc::dirfd(self.0) };' "$rust"
grep -Fxq '            debug_assert_fd_is_open(fd);' "$rust"
grep -Fxq '        let r = unsafe { libc::closedir(self.0) };' "$rust"

# Thread the directory owner through the same syscall projections used for
# plain files. This argument is ghost state and changes no native operand.
for call in gnu-stream gnu-raw musl-stream; do
  sed 's/io.kernel_close(opcode,fd)/io.kernel_close(opcode,fd,stream)/' \
    "$out/$call-close-syscall.rs" > "$out/$call-close-scoped.rs"
done
