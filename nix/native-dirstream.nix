{
  runCommand,
  rustPlatform,
  staticRustLibSrc,
  gnuSrc,
  muslSrc,
  xz,
}:
runCommand "linux-recursive-directory-stream" { } ''
  cat > rust-hashes <<'HASHES'
  61f4ef3a4b679a38182e76634f96e551ef0b21b06c5695f36187f557d1efc232  std/src/sys/fs/unix.rs
  baea17171eb861778e6b00c6998a16682449c9122f403401a39e1a6d1f6cfedc  std/src/os/fd/owned.rs
  4ac04298541758028422e9460960618d460d7ea1b9d627a34d7e224809ed452d  std/src/sys/io/error/unix.rs
  59c4767c527acfe425121a0826ba2e7b4329d2dce00e976ae56df0e0babaf2a0  alloc/src/ffi/c_str.rs
  HASHES
  for source in ${rustPlatform.rustLibSrc} ${staticRustLibSrc}; do
    (cd "$source" && sha256sum --check) < rust-hashes
  done

  mkdir gnu "$out"
  tar --use-compress-program=${xz.bin}/bin/xz -xf ${gnuSrc} -C gnu --strip-components=5 --wildcards \
    '*/sysdeps/unix/sysv/linux/fdopendir.c' '*/sysdeps/unix/sysv/linux/opendir.c' \
    '*/sysdeps/unix/sysv/linux/readdir64.c' '*/sysdeps/unix/sysv/linux/closedir.c' \
    '*/sysdeps/unix/sysv/linux/dirfd.c' '*/sysdeps/unix/sysv/linux/close_nocancel.c'
  (cd gnu && sha256sum --check) <<'HASHES'
  9ea17b6bc45c770c3dc2ad8bc13c38e8e4cb8a631de87c2300765fa5875dcfcc  fdopendir.c
  0177f7f7c7f9bf084f3047fd100d3e396417994a08b16adf3c0b0dd7fb89f4b8  opendir.c
  bb42589fc309e38eb18d7cd608d1d72f3740f5d815199ebee34cee61b6de3fbb  readdir64.c
  ffce60290826c3a9c37063c43bbad13867ed41fe316a63ba3ee544d9371f03dc  closedir.c
  2ce50bfa83d9a14bea643bbdd268794c547523bba0126ad76d0a65affe85583d  dirfd.c
  20de82d3d162085cefc716c0a04ccb8a5fac1ca443402ed306f9837af993bbb2  close_nocancel.c
  HASHES
  (cd ${muslSrc}/src && sha256sum --check) <<'HASHES'
  69ba74ce4ae269d0bb545a21be68328254b42e780f9563f138784cafb2d23201  dirent/fdopendir.c
  e3f239d10c9305f61949f8f70b0ff138f6d9eef19e43a89889380f3fcb6ed743  dirent/readdir.c
  6aa80e09176c48e3f1097ca385cc3092a82b10be020ff40e874d707c3f167184  dirent/closedir.c
  7a2f2895d724ada2c6bd3c27cefff3b11a220f83b97fecdb5fad11f094a71198  dirent/dirfd.c
  0a287fdef55394bdedfafc924efcec2d27e584a252cd2c71553fae0bb8ec9672  unistd/close.c
  HASHES

  cd ${staticRustLibSrc}
  rust=std/src/sys/fs/unix.rs
  # The loop's iterator consumes ReadDir. Each loop-local child holds a new
  # strong occurrence and a CString, and the parent borrow is used in-place.
  grep -Fxq '        Self { inner: Arc::new(inner), end_of_stream: false }' "$rust"
  grep -Fxq '                    name: name.to_owned(),' "$rust"
  grep -Fxq '                    dir: Arc::clone(&self.inner),' "$rust"
  grep -Fxq '        let (dir, fd) = fdreaddir(fd)?;' "$rust"
  grep -Fxq '        for child in dir {' "$rust"
  grep -Fxq '            let child = child?;' "$rust"
  grep -Fxq '                        remove_dir_all_recursive(Some(fd), &child.name)?;' "$rust"
  grep -Fxq '                        cvt(unsafe { unlinkat(fd, child.name.as_ptr(), 0) })?;' "$rust"
  grep -Fxq '            unlinkat(parent_fd.unwrap_or(libc::AT_FDCWD), path.as_ptr(), libc::AT_REMOVEDIR)' "$rust"
  grep -Fxq '        ManuallyDrop::new(self).fd.as_inner()' std/src/os/fd/owned.rs
  grep -Fxq '                let _ = libc::close(self.fd.as_inner());' std/src/os/fd/owned.rs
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
  # Vec's slice-copy contract models the owned slice inside CString.
  {
    echo '{'
    sed -n '1076p' alloc/src/ffi/c_str.rs |
      sed 's/CString { inner: self.to_bytes_with_nul().into() }/copy_bytes(bytes)/'
    echo '}'
  } > "$out/name.rs"
''
