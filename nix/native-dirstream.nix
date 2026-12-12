{
  runCommand,
  fetchurl,
  rustPlatform,
  staticRustLibSrc,
  gnuSrc,
  muslSrc,
  xz,
}:
let
  rustLibc = fetchurl {
    url = "https://static.crates.io/crates/libc/libc-0.2.189.crate";
    hash = "sha256-Pq8+3j/ubbGkwu4JG/iotNzNxtF/ZW+weJbucoZ2EvI=";
  };
in
runCommand "linux-recursive-directory-stream" { } ''
  cat > rust-hashes <<'HASHES'
  61f4ef3a4b679a38182e76634f96e551ef0b21b06c5695f36187f557d1efc232  std/src/sys/fs/unix.rs
  baea17171eb861778e6b00c6998a16682449c9122f403401a39e1a6d1f6cfedc  std/src/os/fd/owned.rs
  4ac04298541758028422e9460960618d460d7ea1b9d627a34d7e224809ed452d  std/src/sys/io/error/unix.rs
  6c706c9a79d6a6ca3870a605800d7a74ba98cf41764c12cd4538a37812bba6aa  std/src/sys/pal/unix/mod.rs
  59c4767c527acfe425121a0826ba2e7b4329d2dce00e976ae56df0e0babaf2a0  alloc/src/ffi/c_str.rs
  HASHES
  for source in ${rustPlatform.rustLibSrc} ${staticRustLibSrc}; do
    (cd "$source" && sha256sum --check --strict) < rust-hashes
  done

  # Bind the four Linux Rust-libc layouts selected by the pinned std lock.
  for source in ${rustPlatform.rustLibSrc} ${staticRustLibSrc}; do
    grep -A3 -Fx 'name = "libc"' "$source/Cargo.lock" |
      grep -Fxq 'checksum = "3eaf3ede3fee6db1a4c2ee091bf8a8b4dccdc6d17f656fb07896ee72867612f2"'
  done
  tar -xf ${rustLibc}
  libc=libc-0.2.189/src/unix/linux_like
  grep -Fxq 'pub const O_RDONLY: c_int = 0;' "$libc/mod.rs"
  grep -Fxq 'pub const O_CLOEXEC: c_int = 0x80000;' "$libc/linux/musl/mod.rs"
  for arch in aarch64 x86_64; do
    for env in gnu musl; do
      file="$libc/linux/$env/b64/$arch/mod.rs"
      if test "$arch" = aarch64; then directory=0x4000; nofollow=0x8000
      else directory=0x10000; nofollow=0x20000; fi
      grep -Fxq "pub const O_DIRECTORY: c_int = $directory;" "$file"
      grep -Fxq "pub const O_NOFOLLOW: c_int = $nofollow;" "$file"
      if test "$env" = gnu; then grep -Fxq 'pub const O_CLOEXEC: c_int = 0x80000;' "$file"; fi
    done
  done

  mkdir gnu "$out"
  tar --use-compress-program=${xz.bin}/bin/xz -xf ${gnuSrc} -C gnu --strip-components=5 --wildcards \
    '*/sysdeps/unix/sysv/linux/fdopendir.c' '*/sysdeps/unix/sysv/linux/opendir.c' \
    '*/sysdeps/unix/sysv/linux/readdir64.c' '*/sysdeps/unix/sysv/linux/closedir.c' \
    '*/sysdeps/unix/sysv/linux/dirfd.c' '*/sysdeps/unix/sysv/linux/close_nocancel.c' \
    '*/sysdeps/unix/sysv/linux/close.c' \
    '*/sysdeps/unix/sysv/linux/dirstream.h' '*/sysdeps/unix/sysv/linux/bits/dirent.h' '*/sysdeps/unix/sysv/linux/getdents64.c' '*/sysdeps/unix/sysv/linux/aarch64/arch-syscall.h' \
    '*/sysdeps/unix/sysv/linux/x86_64/64/arch-syscall.h'
  (cd gnu && sha256sum --check --strict) <<'HASHES'
  9ea17b6bc45c770c3dc2ad8bc13c38e8e4cb8a631de87c2300765fa5875dcfcc  fdopendir.c
  0177f7f7c7f9bf084f3047fd100d3e396417994a08b16adf3c0b0dd7fb89f4b8  opendir.c
  bb42589fc309e38eb18d7cd608d1d72f3740f5d815199ebee34cee61b6de3fbb  readdir64.c
  ffce60290826c3a9c37063c43bbad13867ed41fe316a63ba3ee544d9371f03dc  closedir.c
  2ce50bfa83d9a14bea643bbdd268794c547523bba0126ad76d0a65affe85583d  dirfd.c
  20de82d3d162085cefc716c0a04ccb8a5fac1ca443402ed306f9837af993bbb2  close_nocancel.c
  eb96884c93506922ee82072032337a7b80888c8c75b1346b871c955477d43c5d  close.c
  a01521e13e87e4aed1ded478cd6396c07d00706b1e0e7152a1bbba95e9855e68  getdents64.c
  4fa363b7517129ddbae5c30e92b3a7bb81bd5a686c0646b65b36acd04d36717d  bits/dirent.h
  d8a235b2ab259cbb17ffe540d2bbb8c2eb787b6263c1900c3f9c87c4ec1344f7  dirstream.h
  HASHES
  (cd ${muslSrc}/src && sha256sum --check --strict) <<'HASHES'
  69ba74ce4ae269d0bb545a21be68328254b42e780f9563f138784cafb2d23201  dirent/fdopendir.c
  e3f239d10c9305f61949f8f70b0ff138f6d9eef19e43a89889380f3fcb6ed743  dirent/readdir.c
  66e394f7f0b6921e15af4f81b6a5f9fd21345b9810272012eed6821e1b1166b3  dirent/__dirent.h
  6aa80e09176c48e3f1097ca385cc3092a82b10be020ff40e874d707c3f167184  dirent/closedir.c
  7a2f2895d724ada2c6bd3c27cefff3b11a220f83b97fecdb5fad11f094a71198  dirent/dirfd.c
  0a287fdef55394bdedfafc924efcec2d27e584a252cd2c71553fae0bb8ec9672  unistd/close.c
  HASHES

  (
    cd gnu
    tar --use-compress-program=${xz.bin}/bin/xz -xf ${gnuSrc} --strip-components=1 --wildcards \
      '*/sysdeps/unix/sysv/linux/openat64.c' '*/nptl/cancellation.c' \
      '*/sysdeps/unix/sysv/linux/aarch64/syscall_cancel.S' '*/sysdeps/unix/sysv/linux/x86_64/syscall_cancel.S' \
      '*/sysdeps/unix/sysv/linux/sysdep-cancel.h' '*/sysdeps/unix/sysdep.h' \
      '*/io/fcntl.h' '*/sysdeps/nptl/libc-lockP.h' '*/sysdeps/unix/sysv/linux/aarch64/bits/fcntl.h' \
      '*/sysdeps/unix/sysv/linux/x86/bits/fcntl.h' '*/sysdeps/unix/sysv/linux/bits/fcntl-linux.h'
    sha256sum --check --strict <<'HASHES'
  5ecf3aa54378b9e6febb92ddc79a415edcc414f9f5e137b38c309d890e0ef84a  sysdeps/unix/sysv/linux/openat64.c
  cd92028ed11c634751d7fca1f5114c4de0fd0dc3092cf5e435560af0b0965443  nptl/cancellation.c
  f0ecf5320282f50e2e3e750268061c404a499045f7ef0e487242b89977b0e8e2  sysdeps/unix/sysv/linux/aarch64/syscall_cancel.S
  61fb63f8b6e3a139a8e3c2f5f3a3f8971817ba463f54eeb905c661015fa44018  sysdeps/unix/sysv/linux/x86_64/syscall_cancel.S
  a1ddf1eb71a446f988cc232431d72050bff3ca8274bd51bfe7b266a871c1e8ec  sysdeps/unix/sysv/linux/sysdep-cancel.h
  386a679967870ed6dbec6fff5b0120d1b865a6e422575792b6eee374e8b873da  sysdeps/unix/sysdep.h
  91c6a8ff5eee5863af4f6b15b325741ef28c61c9ba5fe6c4e0168d3ecdabd254  io/fcntl.h
  14ced066d3ef7c3fb79266598f879a9cbd1d7805099a7067a481e6bd515520b4  sysdeps/nptl/libc-lockP.h
  fdfba4a3e1d7f6ce33fcab50a6c2ef80917a1c1bbd97f22deadfb697defe477d  sysdeps/unix/sysv/linux/aarch64/bits/fcntl.h
  385d7a9118790e783bb2c6273602faca25ffe71046606d1e3afbe19d5d67d4a8  sysdeps/unix/sysv/linux/x86/bits/fcntl.h
  33ca5fffcf66a26c3c115c82ef3458f0147c86a4c6932645839d800a657222a3  sysdeps/unix/sysv/linux/bits/fcntl-linux.h
  HASHES
    {
      echo '{'
      sed -n '30,32p;35p;37p;39p' sysdeps/unix/sysv/linux/openat64.c | sed \
        -e 's/mode_t mode = 0;/let mut mode = 0u32;/' \
        -e 's/if (__OPEN_NEEDS_MODE (oflag))/if (flag \& 0o100) != 0 || (flag \& tmpfile) == tmpfile/' \
        -e 's/va_arg (arg, mode_t)/absent_variadic_mode()/' \
        -e 's/return SYSCALL_CANCEL (openat, fd, file, oflag | O_LARGEFILE, mode);/OpenRequest { opcode, start: Some(fd), path, flags: flag | large, mode }/'
      echo '}'
    } > "$out/gnu-open.rs"
    grep -Fxq 'weak_alias (__libc_openat64, openat64)' sysdeps/unix/sysv/linux/openat64.c
    grep -Fq '((oflag) & __O_TMPFILE) == __O_TMPFILE' io/fcntl.h
    for arch in aarch64 x86; do
      grep -Eq '^# *define __O_LARGEFILE[[:blank:]]+0$' "sysdeps/unix/sysv/linux/$arch/bits/fcntl.h"
    done
    grep -Fq 'if (SINGLE_THREAD_P || !cancel_enabled (ch) || cancel_exiting (ch))' nptl/cancellation.c
    sed -n '60s/.*if (result == -EINTR .*$/raw == -(EINTR as i64) \&\& enabled \&\& pending/p' nptl/cancellation.c > "$out/gnu-cancel.rs"
  )
  (
    cd ${muslSrc}
    sha256sum --check --strict <<'HASHES'
  95b55f682229c3f360d55179470944425d1527a127b7695cd10af17d34000568  src/fcntl/openat.c
  9bf39f2e3d932dcee04e145bc7fce93f2f6908d08f3a0512a20d642450c437c2  src/thread/__syscall_cp.c
  aedb26402bbafc18e00129040379d906f9e391302e41752584e3ac1ac3259fb1  src/thread/pthread_cancel.c
  5216f39b30b3a5ba66cbba9b1d5096f76de744110977d6be84b08d5fbc033a53  src/thread/aarch64/syscall_cp.s
  3d84c844e6a26b934f80fd35e0c7d814b184e489fdd71cd95b176b8ed15be618  src/thread/x86_64/syscall_cp.s
  4f9158fa2a76d09d5e51c432c47f3ea67eb5ded62b3964cb277791a4997b79c8  src/internal/syscall.h
  66c37030b995805fb951315d3b0935d5fb6d0c3e1ddcf651ddf42c6e418b61b7  arch/aarch64/bits/fcntl.h
  3526dbb894665ab3b155a60d730c8527edce4fa597b3d5e51364a345d0cbdaeb  arch/generic/bits/fcntl.h
  HASHES
    grep -Eq '^#define __NR_openat[[:space:]]+56$' arch/aarch64/bits/syscall.h.in
    grep -Eq '^#define __NR_openat[[:space:]]+257$' arch/x86_64/bits/syscall.h.in
    grep -Fxq '#define syscall_cp(...) __syscall_ret(__syscall_cp(__VA_ARGS__))' src/internal/syscall.h
    grep -Eq '^#define O_LARGEFILE[[:blank:]]+0400000$' arch/aarch64/bits/fcntl.h
    grep -Eq '^#define O_LARGEFILE[[:blank:]]+0100000$' arch/generic/bits/fcntl.h
    grep -Eq '^#define O_TMPFILE[[:blank:]]+020040000$' arch/aarch64/bits/fcntl.h
    grep -Eq '^#define O_TMPFILE[[:blank:]]+020200000$' arch/generic/bits/fcntl.h
    {
      echo '{'
      sed -n '7p;9p;12p;14p;16p' src/fcntl/openat.c | sed \
        -e 's/mode_t mode = 0;/let mut mode = 0u32;/' \
        -e 's/if ((flags \& O_CREAT) || (flags \& O_TMPFILE) == O_TMPFILE)/if (flag \& 0o100) != 0 || (flag \& tmpfile) == tmpfile/' \
        -e 's/va_arg(ap, mode_t)/absent_variadic_mode()/' \
        -e 's/return syscall_cp(SYS_openat, fd, filename, flags|O_LARGEFILE, mode);/OpenRequest { opcode, start: Some(fd), path, flags: flag | large, mode }/'
      echo '}'
    } > "$out/musl-open.rs"
    # The selected syscall is openat, so the close exception is false.
    sed -n '34,35p' src/thread/pthread_cancel.c | tr '\n' ' ' | sed -E \
      's/.*if \(r==-EINTR \&\& nr!=SYS_close \&\& self->cancel \&\&[[:space:]]+self->canceldisable != PTHREAD_CANCEL_DISABLE\).*/raw == -(EINTR as i64) \&\& pending \&\& enabled/' > "$out/musl-cancel.rs"
  )

  musl=${muslSrc}
  test "$(sed -n 's/^#define SYS_getdents \(.*\)$/\1/p' "$musl/src/internal/syscall.h")" = SYS_getdents64
  test "$(sed -n 's/^[[:space:]]*char buf\[\([0-9]*\)\];$/\1/p' "$musl/src/dirent/__dirent.h")" = 2048
  for arch in aarch64 x86_64; do
    gnu_arch=$arch
    if [ "$arch" = x86_64 ]; then gnu_arch=x86_64/64; fi
    sed -n 's/^#define __NR_getdents64[[:space:]]\+\([0-9]*\)$/\1/p' "gnu/$gnu_arch/arch-syscall.h" > "$out/readdir-$arch.rs"
    test -s "$out/readdir-$arch.rs"
    sed -n 's/^#define __NR_getdents64[[:space:]]\+\([0-9]*\)$/\1/p' "$musl/arch/$arch/bits/syscall.h.in" | cmp "$out/readdir-$arch.rs" -
  done
  grep -Fq 'return INLINE_SYSCALL_CALL (getdents64, fd, buf, nbytes);' gnu/getdents64.c
  sed -n 's/^  if (nbytes > INT_MAX)$/if allocation > MAX_COUNT { MAX_COUNT } else { allocation }/p'     gnu/getdents64.c > "$out/readdir-gnu-count.rs"
  grep -Fxq '    nbytes = INT_MAX;' gnu/getdents64.c
  grep -Fq 'bytes = __getdents64 (dirp->fd, dirp->data, maxread);' gnu/readdir64.c
  grep -Fq 'if (dirp->offset >= dirp->size)' gnu/readdir64.c
  grep -Fq 'dirp->size = (size_t) bytes;' gnu/readdir64.c
  grep -Fq 'dirp->offset = 0;' gnu/readdir64.c
  grep -Fq 'dp = (struct dirent64 *) &dirp->data[dirp->offset];' gnu/readdir64.c
  grep -Fq 'char data[0] __attribute__ ((aligned (__alignof__ (long double))));' gnu/dirstream.h
  grep -Fq 'weak_alias (__readdir64, readdir)' gnu/readdir64.c
  grep -Fq '#define readdir64 readdir' "$musl/include/dirent.h"
  grep -Fq 'int len = __syscall(SYS_getdents, dir->fd, dir->buf, sizeof dir->buf);' "$musl/src/dirent/readdir.c"
  grep -Fq 'if (dir->buf_pos >= dir->buf_end)' "$musl/src/dirent/readdir.c"
  grep -Fq 'dir->buf_end = len;' "$musl/src/dirent/readdir.c"
  grep -Fq 'dir->buf_pos = 0;' "$musl/src/dirent/readdir.c"
  grep -Fq 'de = (void *)(dir->buf + dir->buf_pos);' "$musl/src/dirent/readdir.c"
  sed -n 's/^[[:space:]]*dp = (struct dirent64 \*) \&dirp->data\[dirp->offset\];$/offset/p' \
    gnu/readdir64.c > "$out/readdir-gnu-base.rs"
  sed -n 's@^[[:space:]]*de = (void \*)(dir->buf + dir->buf_pos);$@offset@p' \
    "$musl/src/dirent/readdir.c" > "$out/readdir-musl-base.rs"
  bash ${./native-dirent-layout.sh} "$PWD/gnu/bits/dirent.h" "$musl" "$libc" "$out"
  {
    echo '{'
    sed -n 's/^[[:space:]]*if (bytes <= 0)$/if word <= 0 {/p;       s/^[[:space:]]*if (bytes == 0 || errno == ENOENT)$/if word == 0 || io.errno() == ENOENT {/p;       s/^[[:space:]]*__set_errno (saved_errno);$/io.set_errno(saved); }/p;       s/^[[:space:]]*return NULL;$/return None; }/p' gnu/readdir64.c | head -4
    echo 'Some(word as usize) }'
  } > "$out/readdir-gnu-end.rs"
  {
    echo '{'
    sed -n 's/^[[:space:]]*if (len <= 0) {/if word <= 0 {/p;       s/^[[:space:]]*if (len < 0 \&\& len != -ENOENT) errno = -len;$/if word < 0 \&\& word != -ENOENT { io.set_errno(-word); }/p;       s/^[[:space:]]*return 0;$/return None;/p' "$musl/src/dirent/readdir.c"
    echo '} Some(word as usize) }'
  } > "$out/readdir-musl-end.rs"
  {
    echo '{ let mut next = loc;'
    sed -n 's/^[[:space:]]*dirp->offset += dp->d_reclen;$/next.offset += row.reclen as usize;/p;       s/^[[:space:]]*dirp->filepos = dp->d_off;$/next.tell = row.tell;/p' gnu/readdir64.c
    echo 'next }'
  } > "$out/readdir-gnu-advance.rs"
  {
    echo '{ let mut offset = loc.offset as i32; let mut next = loc;'
    sed -n 's/^[[:space:]]*dir->buf_pos += de->d_reclen;$/offset += row.reclen as i32; next.offset = offset as usize;/p;       s/^[[:space:]]*dir->tell = de->d_off;$/next.tell = row.tell;/p' "$musl/src/dirent/readdir.c"
    echo 'next }'
  } > "$out/readdir-musl-advance.rs"

  bash ${./native-dirstream-close.sh} "$PWD/gnu" ${staticRustLibSrc} ${muslSrc} "$out"

  cd ${staticRustLibSrc}
  rust=std/src/sys/fs/unix.rs
  # The loop's iterator consumes ReadDir. Each loop-local child holds a new
  # strong occurrence and a CString, and the parent borrow is used in-place.
  grep -Fxq '        Self { inner: Arc::new(inner), end_of_stream: false }' "$rust"
  grep -Fxq '                let name = CStr::from_ptr((&raw const (*entry_ptr).d_name).cast());' "$rust"
  grep -Fxq '                    d_ino: (*entry_ptr).d_ino as u64,' "$rust"
  grep -Fxq '                    d_type: (*entry_ptr).d_type as u8,' "$rust"
  grep -Fxq '                    name: name.to_owned(),' "$rust"
  grep -Fxq '                    dir: Arc::clone(&self.inner),' "$rust"
  {
    echo '{'
    sed -n '867,868p' "$rust" | sed \
      -e 's/set_errno(0)/scan.set_errno(0)/' \
      -e 's/let entry_ptr: \*const dirent64 = readdir64(self.inner.dirp.0);/crate::native_readdir::read(scan)/'
    echo '}'
  } > "$out/read-with-reset.rs"
  grep -Fxq '        let (dir, fd) = fdreaddir(fd)?;' "$rust"
  grep -Fxq '        for child in dir {' "$rust"
  grep -Fxq '            let child = child?;' "$rust"
  grep -Fxq '                        remove_dir_all_recursive(Some(fd), &child.name)?;' "$rust"
  grep -Fxq '                        cvt(unsafe { unlinkat(fd, child.name.as_ptr(), 0) })?;' "$rust"
  grep -Fxq '            unlinkat(parent_fd.unwrap_or(libc::AT_FDCWD), path.as_ptr(), libc::AT_REMOVEDIR)' "$rust"
  grep -Fxq '        ManuallyDrop::new(self).fd.as_inner()' std/src/os/fd/owned.rs
  sed -n '220s/let _ = libc::close(self.fd.as_inner());/close_raw(io,target,fd)/p' \
    std/src/os/fd/owned.rs > "$out/drop-raw-owner.rs"
  grep -Fxq '    errno == libc::EINTR' std/src/sys/io/error/unix.rs

  # Model a NULL pointer and its sampled errno as Err. Only the returning
  # non-null path consumes OwnedFd and exposes the relative directory number.
  {
    echo '{'
    sed -n '2367,2369p;2372p;2377p' "$rust" |
      sed -e 's/ptr.is_null()/let Err(error) = ptr/' \
        -e 's/io::Error::last_os_error()/error/' \
        -e 's/dir_fd.into_raw_fd()/into_raw_fd(dir_fd)/' \
        -e 's/Ok((ReadDir::new(inner), new_parent_fd))/Ok(new_parent_fd)/'
    echo '}'
  } > "$out/adopt.rs"
  # Preserve the Rust ordering of errno capture, failed raw owner drop,
  # and successful transfer into the one newly allocated DIR.
  {
    echo 'verus_exec_expr!({'
    sed -n '2366,2369p;2372p;2377p' "$rust" |
      sed -e 's/unsafe { fdopendir(dir_fd.as_raw_fd()) }/native_fdopendir::fdopendir(io,target,fd)/' \
        -e '/let ptr =/a\    proof { native_fdopendir::physical_view(io); } let ghost sampled = ptr; let ghost observed = io.context(); let ghost cut = io.history().len() as int; let ghost metadata = io.metadata(); let ghost after_admission = io.events();' \
        -e 's/ptr.is_null()/let Err(error) = ptr/' \
        -e 's@return Err(io::Error::last_os_error());@let raw = release::drop_raw_owner(io,target,fd); return (Err(error),Ghost(Admission { sampled, observed, cut, metadata, after_admission, raw_close: Some(raw) }));@' \
        -e 's/dir_fd.into_raw_fd()/into_raw_fd(fd)/' \
        -e 's/Ok((ReadDir::new(inner), new_parent_fd))/(Ok(NativeDirectory { fd: new_parent_fd, scan: ptr.unwrap(), was: Ghost(expected) }),Ghost(Admission { sampled, observed, cut, metadata, after_admission, raw_close: None }))/'
    echo '})'
  } > "$out/fdreaddir.rs"
  {
    echo '{'
    sed -n '996s/,\s*$//p' "$rust" |
      sed 's/crate::io::Error::last_os_error().is_interrupted()/errno == EINTR/'
    echo '}'
  } > "$out/close.rs"
  # Both open and final removal use the enclosing base, with the same
  # cwd sentinel for the initial pathname. Keep the actual open expression.
  test "$(sed -n '2357p' "$rust" | tr -d '[:space:]')" = 'parent_fd.unwrap_or(libc::AT_FDCWD),'
  {
    echo '{'
    sed -n '2357s/libc::AT_FDCWD/AT_FDCWD/;2357s/,$//p' "$rust"
    echo '}'
  } > "$out/base.rs"
  grep -Fxq '    use libc::{fdopendir, openat64 as openat, unlinkat};' "$rust"
  grep -Fxq '    use libc::{fdopendir, openat, unlinkat};' "$rust"
  grep -Fxq '        Self { fd: ValidRawFd::new(fd).expect("fd != -1") }' std/src/os/fd/owned.rs
  {
    echo '{'
    sed -n '2355p;2357,2359p;2361,2362p' "$rust" | sed \
      -e 's/cvt_r(|| unsafe {/retry_open(io, target,/' \
      -e 's/libc:://g; s/p.as_ptr()/p/' \
      -e 's/})?/captured_parent)?/' \
      -e 's/Ok(unsafe { OwnedFd::from_raw_fd(fd) })/Ok(fd)/'
    echo '}'
  } > "$out/std-open.rs"
  pal=std/src/sys/pal/unix/mod.rs
  sed -n '240s/t.is_minus_one()/raw == -1/;240s/io::Error::last_os_error()/error/;240s/Ok(t)/Ok(raw)/;240p' "$pal" > "$out/open-cvt.rs"
  {
    cat <<'VERUS'
  verus_exec_expr!({
      loop invariant interrupted(call,start,io.history()),
          native_commit::retains(old(io),io),
          io.slots() == old(io).slots(), io.allocations() == old(io).allocations(),
          io.returning_context(),
          io.frame() == old(io).frame(),
          decreases io.interruptions_left(call),
      {
          let ghost prior = *io;
          let reply = try_open(io, target, base, path, flags, parent);
          proof {
              extend(call,start,prior.history(),fd_reply(reply));
              native_commit::retain(old(io),&prior,io);
          }
  VERUS
    sed -n '250,254p' "$pal" |
      sed 's/match cvt(f())/match reply/;s/Err(ref e) if e.is_interrupted()/Err(EINTR)/'
    echo '})'
  } > "$out/open-retry.rs"

  # Vec's slice-copy contract models the owned slice inside CString.
  {
    echo '{'
    sed -n '1076p' alloc/src/ffi/c_str.rs |
      sed 's/CString { inner: self.to_bytes_with_nul().into() }/copy_bytes(bytes)/'
    echo '}'
  } > "$out/name.rs"
''
