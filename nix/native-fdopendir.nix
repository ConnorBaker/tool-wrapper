{
  runCommand,
  gnuSrc,
  muslSrc,
  xz,
}:
runCommand "native-fdopendir" { } ''
  mkdir -p "$out" gnu
  tar --use-compress-program=${xz.bin}/bin/xz -xf ${gnuSrc} -C gnu --strip-components=5 --wildcards \
    '*/sysdeps/unix/sysv/linux/fdopendir.c' '*/sysdeps/unix/sysv/linux/opendir.c' \
    '*/sysdeps/unix/sysv/linux/fcntl_nocancel.c'
  (cd gnu && sha256sum --check) <<'HASHES'
  9ea17b6bc45c770c3dc2ad8bc13c38e8e4cb8a631de87c2300765fa5875dcfcc  fdopendir.c
  0177f7f7c7f9bf084f3047fd100d3e396417994a08b16adf3c0b0dd7fb89f4b8  opendir.c
  HASHES
  (cd ${muslSrc}/src && sha256sum --check) <<'HASHES'
  69ba74ce4ae269d0bb545a21be68328254b42e780f9563f138784cafb2d23201  dirent/fdopendir.c
  HASHES
  grep -Fq 'arg = va_arg (ap, void *);' gnu/fcntl_nocancel.c
  grep -Fq 'return INLINE_SYSCALL_CALL (fcntl64, fd, cmd, (void *) arg);' gnu/fcntl_nocancel.c
  musl=${muslSrc}/src
  grep -Fq 'arg = va_arg(ap, unsigned long);' "$musl/fcntl/fcntl.c"
  grep -Fq 'return syscall(SYS_fcntl, fd, cmd, arg);' "$musl/fcntl/fcntl.c"
  grep -Fq '((size_t) statp->st_blksize, (size_t)' gnu/opendir.c
  grep -Fq 'allocation_size), (size_t) max_buffer_size);' gnu/opendir.c
  min=$(sed -n 's/.*enum { allocation_size = \([0-9]*\) };$/\1/p' gnu/opendir.c)
  max=$(sed -n 's/.*enum { max_buffer_size = \([0-9]*\) };$/\1/p' gnu/opendir.c)
  printf 'if hint < %s { %s } else if hint > %s { %s } else { hint }\n' "$min" "$min" "$max" "$max" > "$out/clamp.rs"
  grep -Fq 'if (__glibc_unlikely (__fstat64_time64 (fd, &statbuf) < 0))' gnu/fdopendir.c
  grep -Fq '&& __glibc_unlikely (__fcntl64_nocancel (fd, F_SETFD, FD_CLOEXEC) < 0))' gnu/opendir.c
  grep -Fq 'if (close_fd)' gnu/opendir.c
  grep -Fq 'if (fstat(fd, &st) < 0) {' "$musl/dirent/fdopendir.c"

  # Project the C guards in order. The proof statements record the exact
  # call prefix that reaches each early return.
  {
    echo '{'
    sed -n 's/^  if (__glibc_unlikely (! S_ISDIR (statbuf.st_mode)))$/if !directory_mode(info) {/p;
      s/^      __set_errno (ENOTDIR);$/return Err(ENOTDIR); }/p;
      s/^  int flags = __fcntl64_nocancel (fd, F_GETFL);$/let (flags, error, raw) = getfl(io, target, fd);/p;
      s/^  if (__glibc_unlikely (flags == -1))$/proof! { assert(io.events().skip(start@) =~= seq![Event::Status(fd, status), get_flags(target, fd, raw@)]); } if flags == -1 { return Err(error); }/p;
      s/^  if (__glibc_unlikely (flags \& O_PATH))$/if flags \& O_PATH != 0 {/p;
      s/^      __set_errno (EBADF);$/return Err(EBADF); }/p;
      s/^  if (__glibc_unlikely ((flags \& O_ACCMODE) == O_WRONLY))$/if flags \& O_ACCMODE == O_WRONLY {/p;
      s/^      __set_errno (EINVAL);$/return Err(EINVAL); }/p' gnu/fdopendir.c
    cat <<'RUST'
    let (installed, marked) = cloexec(io,target,fd);
    proof! { assert(io.events().skip(start@) =~= seq![Event::Status(fd,status),get_flags(target,fd,raw@),mark(target,fd,marked@)]); }
    installed?;
  RUST
    sed -n 's/^  return __alloc_dir (fd, false, flags, \&statbuf);$/let size = clamp(info); let r = io.allocate(fd,target,size);/p' gnu/fdopendir.c
    cat <<'RUST'
    proof! { assert(io.events().skip(start@) =~= seq![Event::Status(fd,status),get_flags(target,fd,raw@),mark(target,fd,marked@),Event::Allocate(fd,size,unit(r))]); }
    r }
  RUST
  } > "$out/gnu.rs"
  {
    echo '{'
    sed -n 's/^[[:space:]]*if (fcntl(fd, F_GETFL) \& O_PATH) {$/let (flags, _, raw)=getfl(io,target,fd); proof! {assert(io.events().skip(start@) =~= seq![Event::Status(fd,status),get_flags(target,fd,raw@)]);} if flags \& O_PATH != 0 {/p;
      s/^[[:space:]]*errno = EBADF;$/return Err(EBADF); }/p;
      s/^[[:space:]]*if (!S_ISDIR(st.st_mode)) {$/if !directory_mode(info) {/p;
      s/^[[:space:]]*errno = ENOTDIR;$/return Err(ENOTDIR); }/p;
      s/^[[:space:]]*if (!(dir = calloc(1, sizeof \*dir))) {$/let allocated = io.allocate(fd,target,2048);/p' "$musl/dirent/fdopendir.c"
    cat <<'RUST'
    proof! { assert(io.events().skip(start@) =~= seq![Event::Status(fd,status),get_flags(target,fd,raw@),Event::Allocate(fd,2048,unit(allocated))]); }
    let stream = allocated?;
  RUST
    sed -n 's/^[[:space:]]*fcntl(fd, F_SETFD, FD_CLOEXEC);$/let (_, marked) = cloexec(io,target,fd);/p' "$musl/dirent/fdopendir.c"
    cat <<'RUST'
    proof! { assert(io.events().skip(start@) =~= seq![Event::Status(fd,status),get_flags(target,fd,raw@),Event::Allocate(fd,2048,Ok(())),mark(target,fd,marked@)]); }
    Ok(stream) }
  RUST
  } > "$out/musl.rs"
''
