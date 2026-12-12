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
    '*/sysdeps/unix/sysv/linux/fcntl_nocancel.c' '*/sysdeps/unix/sysv/linux/fstat64.c'
  (cd gnu && sha256sum --check --strict) <<'HASHES'
  9ea17b6bc45c770c3dc2ad8bc13c38e8e4cb8a631de87c2300765fa5875dcfcc  fdopendir.c
  0177f7f7c7f9bf084f3047fd100d3e396417994a08b16adf3c0b0dd7fb89f4b8  opendir.c
  d07cbc24e18293529f05730d14aa01383b6a06cbc547959675ee3ac01a577a12  fstat64.c
  HASHES
  (cd ${muslSrc}/src && sha256sum --check --strict) <<'HASHES'
  69ba74ce4ae269d0bb545a21be68328254b42e780f9563f138784cafb2d23201  dirent/fdopendir.c
  1cacf94233df48ff4cbddb4050704ed91f07f7148fa333ae062161a2784a76b6  stat/fstat.c
  735486ee5c43ee405bc1d0b713d676ac66ef681572e2d93440c8125534df8fc3  stat/fstatat.c
  87152d06fc7821873c5be9584dfa2180eba472ca195e1a77519825969688fc78  internal/procfdname.c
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
      s/^  if (__glibc_unlikely (flags == -1))$/proof! { assert(seq![Event::Status(fd,status)] + io.context().events.skip(start@) =~= seq![Event::Status(fd, status), get_flags(target, fd, raw@)]); } if flags == -1 { return Err(error); }/p;
      s/^  if (__glibc_unlikely (flags \& O_PATH))$/if flags \& O_PATH != 0 {/p;
      s/^      __set_errno (EBADF);$/return Err(EBADF); }/p;
      s/^  if (__glibc_unlikely ((flags \& O_ACCMODE) == O_WRONLY))$/if flags \& O_ACCMODE == O_WRONLY {/p;
      s/^      __set_errno (EINVAL);$/return Err(EINVAL); }/p' gnu/fdopendir.c
    cat <<'RUST'
    let (installed, marked) = cloexec(io,target,fd);
    proof! { assert(seq![Event::Status(fd,status)] + io.context().events.skip(start@) =~= seq![Event::Status(fd,status),get_flags(target,fd,raw@),mark(target,fd,marked@)]); }
    installed?;
  RUST
    sed -n 's/^  return __alloc_dir (fd, false, flags, \&statbuf);$/let size = clamp(info); let r = io.allocate(fd,target,size);/p' gnu/fdopendir.c
    cat <<'RUST'
    proof! { assert(seq![Event::Status(fd,status)] + io.context().events.skip(start@) =~= seq![Event::Status(fd,status),get_flags(target,fd,raw@),mark(target,fd,marked@),Event::Allocate(fd,size,unit(r))]); }
    r }
  RUST
  } > "$out/gnu.rs"
  {
    echo '{'
    sed -n 's/^[[:space:]]*if (fcntl(fd, F_GETFL) \& O_PATH) {$/let (flags, _, raw)=getfl(io,target,fd); proof! {assert(seq![Event::Status(fd,status)] + io.context().events.skip(start@) =~= seq![Event::Status(fd,status),get_flags(target,fd,raw@)]);} if flags \& O_PATH != 0 {/p;
      s/^[[:space:]]*errno = EBADF;$/return Err(EBADF); }/p;
      s/^[[:space:]]*if (!S_ISDIR(st.st_mode)) {$/if !directory_mode(info) {/p;
      s/^[[:space:]]*errno = ENOTDIR;$/return Err(ENOTDIR); }/p;
      s/^[[:space:]]*if (!(dir = calloc(1, sizeof \*dir))) {$/let allocated = io.allocate(fd,target,2048);/p' "$musl/dirent/fdopendir.c"
    cat <<'RUST'
    proof! { assert(seq![Event::Status(fd,status)] + io.context().events.skip(start@) =~= seq![Event::Status(fd,status),get_flags(target,fd,raw@),Event::Allocate(fd,2048,unit(allocated))]); }
    let stream = allocated?;
  RUST
    sed -n 's/^[[:space:]]*fcntl(fd, F_SETFD, FD_CLOEXEC);$/let (_, marked) = cloexec(io,target,fd);/p' "$musl/dirent/fdopendir.c"
    cat <<'RUST'
    proof! { assert(seq![Event::Status(fd,status)] + io.context().events.skip(start@) =~= seq![Event::Status(fd,status),get_flags(target,fd,raw@),Event::Allocate(fd,2048,Ok(())),mark(target,fd,marked@)]); }
    Ok(stream) }
  RUST
  } > "$out/musl.rs"

  grep -Fq 'return INLINE_SYSCALL_CALL (fstat, fd, buf);' gnu/fstat64.c
  grep -Fq 'return __fstatat(fd, "", st, AT_EMPTY_PATH);' "$musl/stat/fstat.c"
  grep -Fq 'if (flag==AT_EMPTY_PATH && fd>=0 && !*path) {' "$musl/stat/fstatat.c"
  grep -Fq 'ret = __syscall(SYS_fstat, fd, &kst);' "$musl/stat/fstatat.c"
  grep -Fq 'if (ret==-EBADF && __syscall(SYS_fcntl, fd, F_GETFD)>=0) {' "$musl/stat/fstatat.c"
  grep -Fq 'if (ret==-EINVAL) {' "$musl/stat/fstatat.c"
  grep -Fq '__procfdname(buf, fd);' "$musl/stat/fstatat.c"
  grep -Fq 'ret = __syscall(SYS_stat, buf, &kst);' "$musl/stat/fstatat.c"
  grep -Fq 'ret = __syscall(SYS_fstatat, AT_FDCWD, buf, &kst, 0);' "$musl/stat/fstatat.c"
  grep -Fq '#define SYS_fstatat SYS_newfstatat' "$musl/internal/syscall.h"
  grep -Fq 'if (sizeof((struct kstat){0}.st_atime_sec) < sizeof(time_t))' "$musl/stat/fstatat.c"
  grep -Fq '.st_dev = kst.st_dev,' "$musl/stat/fstatat.c"
  grep -Fq '.st_ino = kst.st_ino,' "$musl/stat/fstatat.c"
  grep -Fq 'for (i=0; (buf[i] = "/proc/self/fd/"[i]); i++);' "$musl/internal/procfdname.c"
  grep -Fq 'for (; fd; fd/=10) buf[--i] = '"'"'0'"'"' + fd%10;' "$musl/internal/procfdname.c"
  (
    cd ${muslSrc}
    sha256sum --check --strict <<'HASHES'
  be6e67c66f879ec8365f40305fe770c2e79bf5580b10981a4426715ae2aac9b4  arch/aarch64/kstat.h
  7c1fca63f2aeb85bfa2343d42e73a80c8ce42c84f4dbfacaed43864da5f2bb85  arch/x86_64/kstat.h
  HASHES
  )
  for arch in aarch64 x86_64; do
    grep -Fq 'long st_atime_sec;' ${muslSrc}/arch/$arch/kstat.h
    grep -Fq '#define _Int64 long' ${muslSrc}/arch/$arch/bits/alltypes.h.in
    numbers=${muslSrc}/arch/$arch/bits/syscall.h.in
    for call in fstat stat newfstatat; do
      key=$call
      if [ "$call" = newfstatat ]; then key=fstatat; fi
      sed -n "s/^#define __NR_$call[[:space:]]\+\([0-9]*\)$/\1/p" "$numbers" > "$out/stat-$arch-$key.rs"
    done
  done
  grep -Fq 'TYPEDEF _Int64 time_t;' ${muslSrc}/include/alltypes.h.in
  cat > "$out/stat-musl.rs" <<'RUST'
  {
      if first.word != -(EBADF as i64) { return done(target,first); }
      let request = native_fcntl::request(target,fd,1,0);
      let flag = io.probe(request.opcode,fd,1);
      proof! {
          assert(io.metadata().skip(start@) =~= seq![Call::Direct(fstat,fd,first),tested(abi,fd,flag)]);
      }
      if flag < 0 { return done(target,first); }
      let next = io.statat(fstatat,fd,b"",AT_EMPTY_PATH);
      proof! {
          assert(b""@ =~= Seq::<u8>::empty());
          assert(io.metadata().skip(start@) =~= seq![Call::Direct(fstat,fd,first),tested(abi,fd,flag),
              Call::At(fstatat,fd,Seq::empty(),AT_EMPTY_PATH,next)]);
      }
      if next.word != -(EINVAL as i64) { return done(target,next); }
      let path = descriptor_path::<K>(fd);
      let last = match abi {
          Abi::Arm => io.statat(fstatat,AT_FDCWD,path.as_slice(),0),
          Abi::X86 => io.stat(pinned!("x86_64-stat"),path.as_slice()),
      };
      proof! {
          let final_call = if abi is Arm { Call::At(fstatat,AT_FDCWD,path@,0,last) } else { Call::Path(4,path@,last) };
          assert(io.metadata().skip(start@) =~= seq![Call::Direct(fstat,fd,first),tested(abi,fd,flag),
              Call::At(fstatat,fd,Seq::empty(),AT_EMPTY_PATH,next),final_call]);
      }
      done(target,last)
  }
  RUST
''
