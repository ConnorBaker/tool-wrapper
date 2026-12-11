{
  runCommand,
  rustPlatform,
  staticRustLibSrc,
  stdenv,
  vendor,
}:
runCommand "rust-linux-scratch-lease" { } ''
  mkdir -p "$out"
  local_source=${../src/scratch.rs}
  # Only the two public ownership entry points are guarded as a whole. All
  # native arguments and result branches below are compiled by Verus.
  body() {
    awk -v start="$1" -v end="$2" '$0 ~ start { active=1; next } active && $0 ~ end { exit } active { print }' "$local_source"
  }
  body '^    pub fn release[(]mut self[)]' '^    }$' > release
  body '^    fn drop[(]' '^    }$' > destructor
  sha256sum --check <<'HASHES'
  adaed7acebee806c7a375e0638a5204634bf34b7773ac75ca6793b3801d0e46f  release
  1862853a975d768d0f9904a77ccef13f8f2812f14d4aad479cf53a18ee008ca2  destructor
  HASHES

  cat > expected <<'HASHES'
  9d6d8134748d4fa301339478ed6fdeb5fa6f555d4c39a83d66aefbdf744f4054  fs.rs
  61f4ef3a4b679a38182e76634f96e551ef0b21b06c5695f36187f557d1efc232  sys/fs/unix.rs
  7ae90a0b33ebe207a7025ea0637ea4b9be1ac15631079bb2ef1079a9c3d0142d  sys/fd/unix.rs
  4ac04298541758028422e9460960618d460d7ea1b9d627a34d7e224809ed452d  sys/io/error/unix.rs
  baea17171eb861778e6b00c6998a16682449c9122f403401a39e1a6d1f6cfedc  os/fd/owned.rs
  HASHES
  for source in ${rustPlatform.rustLibSrc} ${staticRustLibSrc}; do
    (cd "$source/std/src" && sha256sum --check) < expected
  done
  cd ${staticRustLibSrc}/std/src
  test "$(sed -n '136p' fs.rs)" = '    inner: fs_imp::File,'
  test "$(sed -n '92p' sys/fs/unix.rs)" = 'pub struct File(FileDesc);'
  test "$(sed -n '72p' sys/fd/unix.rs)" = 'pub struct FileDesc(OwnedFd);'
  test "$(sed -n '186p' sys/io/error/unix.rs)" = '        x if x == libc::EAGAIN || x == libc::EWOULDBLOCK => WouldBlock,'
  test "$(sed -n '977p' fs.rs)" = '        self.inner.try_lock()'
  test "$(sed -n '860p' fs.rs)" = '        self.inner.lock()'
  test "$(sed -n '1336p' sys/fs/unix.rs)" = '                cvt(unsafe { libc::flock(self.as_raw_fd(), libc::LOCK_EX) })?;'
  {
    echo '{'
    sed -n '1384,1393p' sys/fs/unix.rs | sed \
      -e 's/let result = cvt(unsafe { libc::flock(self.as_raw_fd(), \(.*\)) })/let raw = file.flock(\1); let kernel = \&*file; let result = include!(concat!(env!("RUST_UNIX_FILE_EXT"),"\/cvt.rs"))/' -e 's/libc:://g' \
      -e 's/err.kind() == io::ErrorKind::WouldBlock/err == EWOULDBLOCK/'
    echo '}'
  } > "$out/flock.rs"
  sed -n '220s/let _ = libc::close(self.fd.as_inner());/{ let _ = io.close(owner.slot); }/p' os/fd/owned.rs > "$out/close.rs"

  abi=${vendor}/linux-raw-sys-0.12.1/src/${stdenv.hostPlatform.parsed.cpu.name}
  for flag in O_RDONLY O_DIRECTORY O_NOFOLLOW O_CLOEXEC O_LARGEFILE LOCK_EX LOCK_NB; do
    sed -n "s/^pub const $flag: u32 = \([0-9]*\);$/\1/p" "$abi/general.rs" > "$out/$flag.rs"
    test -s "$out/$flag.rs"
  done
  for error in EINTR EAGAIN EWOULDBLOCK; do
    sed -n "s/^pub const $error: u32 = \([0-9]*\);$/\1/p" "$abi/errno.rs" > "$out/$error.rs"
    test -s "$out/$error.rs"
  done
  cmp "$out/EAGAIN.rs" "$out/EWOULDBLOCK.rs"
  cd ${vendor}/rustix-1.1.6
  sha256sum --check <<'HASHES'
  1b1a17f596b2c53e5ea146b56cc845aaa8a605a27c2a9577db1a657c5d05ce6a  src/fs/at.rs
  d014b6a4a4d92cda1e75873a074226101b58bccb4b787985ab00517a3dd9b926  src/io/errno.rs
  0fc8f16a123444562f93659c30a61196483e2808f88efae86c90e7a7c8a27c93  src/backend/linux_raw/fs/syscalls.rs
  HASHES
  for flag in RDONLY DIRECTORY NOFOLLOW CLOEXEC LARGEFILE; do
    grep -Fqx "        const $flag = linux_raw_sys::general::O_$flag;" src/backend/linux_raw/fs/types.rs
  done
  test "$(sed -n '61p' src/io/errno.rs)" = '        Self::from_raw_os_error(err.raw_os_error() as _)'
  test "$(sed -n '91p' src/fs/at.rs)" = '        backend::fs::syscalls::openat(dirfd.as_fd(), path, oflags, create_mode)'
  test "$(sed -n '77p' src/backend/linux_raw/fs/syscalls.rs)" = '    let flags = flags | OFlags::LARGEFILE;'
  test "$(sed -n '79p' src/backend/linux_raw/fs/syscalls.rs)" = '    unsafe { ret_owned_fd(syscall_readonly!(__NR_openat, dirfd, path, flags, mode)) }'
  sed -n '69,72p' src/io/errno.rs | sed -e 's/f()/io.openat(at,path,flags | OFlags::LARGEFILE,mode)/' \
    -e 's/Errno::INTR/EINTR/' > "$out/retry.rs"

  {
    echo '{'
    body '^fn open_directory[(]' '^}$' | sed \
      's/Ok(retry_on_intr(|| openat(\&at, path, flags, Mode::empty()))?.into())/retry_open(io, at, path, flags, 0)/'
    echo '}'
  } > "$out/open.rs"
  {
    echo '{'
    body '^    fn independent[(]' '^    }$' | sed -e 's/open_directory(/open_directory(\&mut self.kernel, /' \
      -e 's/Path::new("\([^"]*\)")/b"\1"/' -e 's/self\.0/self.path/'
    echo '}'
  } > "$out/independent.rs"
  {
    echo '{'
    body '^    fn relinquish[(]' '^    }$' | sed 's/drop(lease)/close_owned(\&mut self.kernel, lease)/'
    echo '}'
  } > "$out/relinquish.rs"
  {
    echo '{'
    body '^    fn try_lock[(]' '^    }$' | sed 's/self.file.try_lock()/std_try_lock(\&mut self.file)/;s/fs::TryLockError/TryLockError/g'
    echo '}'
  } > "$out/probe.rs"
''
