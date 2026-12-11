{
  runCommand,
  rustPlatform,
  staticRustLibSrc,
  muslSrc,
  vendor,
  src,
}:
runCommand "native-publication-commit" { } ''
  mkdir -p "$out"
  cd ${vendor}/linux-raw-sys-0.12.1/src
  sha256sum --check <<'HASHES'
  11ce9980908523605e6ce4c3bb5f1844d1cdd9f0633c1415070e07c084a725ae  aarch64/general.rs
  254249277e24d0a78c4e0c0b6f16f1c6584df42630680532e2688c4f1607c96e  x86_64/general.rs
  HASHES
  for arch in aarch64 x86_64; do
    grep -Fxq 'pub const EINTR: u32 = 4;' "$arch/errno.rs"
    {
      echo 'vstd::prelude::verus! {'
      sed -n -E '/^(pub const (O_(RDONLY|NONBLOCK|CLOEXEC|DIRECTORY|LARGEFILE)|AT_FDCWD|RENAME_NOREPLACE|__NR_(open|openat|renameat|renameat2|fsync))): /p' "$arch/general.rs" | sed -E 's/__NR_([[:alnum:]]+)/__NR_\U\1/'
      echo '}'
    } > "$out/$arch.rs"
  done

  for platform in ${rustPlatform.rustLibSrc} ${staticRustLibSrc}; do
    (cd "$platform/std/src" && sha256sum --check) <<'HASHES'
  9d6d8134748d4fa301339478ed6fdeb5fa6f555d4c39a83d66aefbdf744f4054  fs.rs
  baea17171eb861778e6b00c6998a16682449c9122f403401a39e1a6d1f6cfedc  os/fd/owned.rs
  61f4ef3a4b679a38182e76634f96e551ef0b21b06c5695f36187f557d1efc232  sys/fs/unix.rs
  7ae90a0b33ebe207a7025ea0637ea4b9be1ac15631079bb2ef1079a9c3d0142d  sys/fd/unix.rs
  4ac04298541758028422e9460960618d460d7ea1b9d627a34d7e224809ed452d  sys/io/error/unix.rs
  f61c893fce373f4234a7a304ec1314984857189040431ff9a415b6a55b9fe8dc  ../../core/src/io/error.rs
  6c706c9a79d6a6ca3870a605800d7a74ba98cf41764c12cd4538a37812bba6aa  sys/pal/unix/mod.rs
  HASHES
  done
  cd ${staticRustLibSrc}/std/src
  block() { { echo '{'; sed -n "$1" "$2"; echo '}'; }; }
  # The verified scalar is the same OwnedFd held by the three move-only wrappers.
  sed -n '343p' os/fd/owned.rs | sed 's/Self::from_inner(FromInner::from_inner(FromInner::from_inner(owned_fd)))/File { descriptor: fd }/' > "$out/owned-file.rs"
  block '1265,1266p' sys/fs/unix.rs | sed 's/cvt_r(|| unsafe { os_fsync(self.as_raw_fd()) })/cvt_r(io, abi, file.descriptor)/' > "$out/std-fsync.rs"
  sed -n '775p' fs.rs | sed 's/self.inner.fsync()/std_fsync(io, abi, file)/' > "$out/sync-all.rs"
  grep -Fxq '            libc::fsync(fd)' sys/fs/unix.rs
  grep -Fxq '    errno == libc::EINTR' sys/io/error/unix.rs
  grep -Fxq 'pub const EINTR: c_int = 4;' ${vendor}/libc-0.2.191/src/unix/linux_like/linux_l4re_shared.rs
  # cvt's -1 and errno pair is supplied as the returning kernel observation;
  # keep the std comparison and the first-terminal loop.
  retry() {
    echo 'verus_exec_expr!({'
    echo 'loop'
    echo 'invariant interrupted(call,start,io.history()),'
    echo '{'
    echo 'let ghost prior = io.history();'
    echo "let reply = $1;"
    echo "proof { extend(call,start,prior,$2(reply)); }"
    sed -n "$3" "$4" | sed "$5"
    echo '})'
  }
  retry 'musl_fsync(io, abi, fd)' unit_reply '250,254p' sys/pal/unix/mod.rs \
    's/match cvt(f())/match reply/;s/Err(ref e) if e.is_interrupted()/Err(4)/' > "$out/std-retry.rs"

  cd ${muslSrc}
  sha256sum --check <<'HASHES'
  260ca42e18a364b8fd0a2e8ce1a35b73ee1e7657bf2c1014d4de760f855b78fe  src/unistd/fsync.c
  d7d4192a8265f4d5ade02b9666b9cb4e164a734c49fec3f5eca965e91404dd98  src/internal/syscall_ret.c
  HASHES
  test "$(sed -n -E 's/^#define __NR_fsync[[:space:]]+([0-9]+)$/\1/p' arch/aarch64/bits/syscall.h.in)" = 82
  test "$(sed -n -E 's/^#define __NR_fsync[[:space:]]+([0-9]+)$/\1/p' arch/x86_64/bits/syscall.h.in)" = 74
  sed -n '6p' src/unistd/fsync.c | sed 's/return syscall_cp(SYS_fsync, fd);/io.fsync(opcode, fd)/' > "$out/musl-fsync.rs"

  # The thread-local errno write and std's -1 check carry this exact cause.
  block '6,10p' src/internal/syscall_ret.c | sed \
    -e 's/if (r > -4096UL)/if (raw as u64) > 0xfffffffffffff000u64/' \
    -e 's/errno = -r;/let errno = -(raw as i32);/;s/return -1;/return Err(errno);/' \
    -e 's/return r;/Ok(())/' > "$out/decode-musl.rs"

  cd ${vendor}/rustix-1.1.6/src
  sha256sum --check <<'HASHES'
  393c537e13cd1436b88fdc8fe124f5cfa4f53d7914c9d291fb265fe2afbede02  fs/abs.rs
  1b1a17f596b2c53e5ea146b56cc845aaa8a605a27c2a9577db1a657c5d05ce6a  fs/at.rs
  0fc8f16a123444562f93659c30a61196483e2808f88efae86c90e7a7c8a27c93  backend/linux_raw/fs/syscalls.rs
  d014b6a4a4d92cda1e75873a074226101b58bccb4b787985ab00517a3dd9b926  io/errno.rs
  bafbc54acc499e0d0602eb4c15bc4f781f402443742f4346355c8a160df6fc2d  path/arg.rs
  1bd94a915370530ef5883c16b984680c7dacb0100a660408716f4b86d0f5ea79  backend/linux_raw/conv.rs
  3e321750d91d77c835abd09b06b5851ebf3134d3affb3cce306e38329871bec4  backend/linux_raw/reg.rs
  556a8b7df8c1de133871b61afa8db60298ab9b0164c4efebac1cc9f4834f21d9  backend/linux_raw/io/errno.rs
  550d4fbe0038b4a5deeaf11d36fe65f3a6529ff0b7f458166bc00d5344b92298  backend/linux_raw/fs/types.rs
  4fb09337169a48a2f1032487885f68acddf10d130ada2117e3027eb0846e1c12  fs/special.rs
  f7609b919173e7121493266d0f89db724a1e47bb105ebd05397f869639603eec  ../build.rs
  HASHES
  reader=backend/linux_raw/io/errno.rs
  sed -n '75p' "$reader" | sed 's/self.0/raw as u16/;s/(raw as u16 as i16 as i32).wrapping_neg()/-(raw as u16 as i16 as i32)/' > "$out/decode-errno.rs"
  decode() {
    echo '{'
    sed -n "$1" "$reader" | sed \
      -e 's/raw.is_negative()/raw < 0/;s/raw.is_nonzero()/raw != 0/' \
      -e 's/return Err(Errno(raw.decode_error_code()));/return Err(errno(raw));/' \
      -e 's/Ok(raw.decode_raw_fd())/Ok(raw as i32)/; /raw.decode_void();/d'
    echo '}'
  }
  decode '185p;195,198p' > "$out/decode-fd.rs"
  decode '214p;224,229p' > "$out/decode-unit.rs"
  # Unix Arg supplies a C string preserving the admitted NUL-free bytes.
  sed -n '47p' fs/abs.rs | sed 's/path.into_with_c_str(|path| backend::fs::syscalls::open(path, flags, mode))/linux_open(io, abi, path, flags, mode)/' > "$out/rustix-open.rs"
  {
    echo '{'
    sed -n '57p' backend/linux_raw/fs/syscalls.rs | sed 's/OFlags::LARGEFILE/large/'
    echo 'if matches!(abi, Abi::Arm) {'
    sed -n '61p' backend/linux_raw/fs/syscalls.rs | sed 's/openat(CWD, path, flags, mode)/at_open(io, path, flags, mode)/'
    echo '} else {'
    sed -n '65p' backend/linux_raw/fs/syscalls.rs | sed 's/ret_owned_fd(syscall_readonly!(__NR_open, path, flags, mode))/owned_fd(io.open(x86::__NR_OPEN, None, path, flags, mode))/'
    echo '} }'
  } > "$out/linux-open.rs"
  block '77,79p' backend/linux_raw/fs/syscalls.rs | sed \
    -e 's/OFlags::LARGEFILE/large/' \
    -e 's/unsafe { ret_owned_fd(syscall_readonly!(__NR_openat, dirfd, path, flags, mode)) }/io.open(arm::__NR_OPENAT, Some(arm::AT_FDCWD), path, flags, mode)/' > "$out/linux-openat.rs"
  retry 'try_open(io, abi, path, flags, mode)' fd_reply '69,73p' io/errno.rs \
    's/match f()/match reply/;s/Err(Errno::INTR)/Err(4)/' > "$out/retry-open.rs"


  # The public Rustix functions encode the admitted names, borrow the same
  # descriptors, and forward the operands in source order to the raw backend.
  block '278,283p' fs/at.rs | sed \
    -e 's/backend::fs::syscalls::renameat(/linux_rename(io, abi,/' \
    -e 's/old_dirfd.as_fd()/old_dirfd/;s/new_dirfd.as_fd()/new_dirfd.descriptor/' > "$out/rustix-rename.rs"
  block '311,317p' fs/at.rs | sed \
    -e 's/backend::fs::syscalls::renameat2(/linux_exclusive(io, abi,/' \
    -e 's/old_dirfd.as_fd()/old_dirfd/;s/new_dirfd.as_fd()/new_dirfd.descriptor/' > "$out/rustix-exclusive.rs"
  block '1176,1182p' backend/linux_raw/fs/syscalls.rs | sed \
    -e 's/ret(syscall_readonly!(/io.rename(/;s/__NR_renameat,/opcode,/;s/))$/     , None)/' > "$out/linux-rename.rs"
  block '1195,1202p' backend/linux_raw/fs/syscalls.rs | sed \
    -e 's/ret(syscall_readonly!(/io.rename(/;s/__NR_renameat2,/opcode,/;s/^            flags$/            Some(flags)/;s/))$/)/' > "$out/linux-exclusive.rs"

  output=${src}/src/output.rs
  awk '/^    fn parent\(&mut self, directory:/,/^    }/' "$output" | sed '1d;$d' | sed \
    -e 's/open_nonblocking(/open_nonblocking(io, abi,/' \
    -e 's/OsStr::from_bytes(directory)/directory_path/;s/OFlags::RDONLY/rdonly/;s/OFlags::DIRECTORY/directory/' > "$out/parent.rs"
  awk '/^    fn sync\(&mut self, file:/,/^    }/' "$output" | sed '1d;$d;s/file.sync_all()/sync_all(io, abi, file)/' > "$out/adapter-sync.rs"
  {
    echo '{'
    awk '/^pub\(crate\) fn open_nonblocking\(/,/^}/' ${src}/src/files.rs | sed '1d;$d' | sed \
      -e 's/OFlags::NONBLOCK/nonblock/;s/OFlags::CLOEXEC/cloexec/' \
      -e 's/retry_on_intr(|| rustix::fs::open(path.as_ref(), flags, Mode::empty()))/retry_open(io, abi, path, flags, 0)/' \
      -e 's/File::from(fd)/from_owned_fd(fd)/'
    echo '}'
  } > "$out/nonblocking.rs"
  {
    echo '{'
    awk '/^    fn rename\(/,/^    }/' "$output" | sed '1,/^    ) -> io::Result<()>/d;$d' | sed \
      -e 's/let name = OsStr::from_bytes(name);/let name = name;/' \
      -e 's/renameat_with(CWD, /renameat_with(io, abi, cwd, /;s/renameat(CWD, /renameat(io, abi, cwd, /' \
      -e 's/RenameFlags::NOREPLACE/noreplace/;s/RenameFlags::empty()/0/; /\.map_err(io::Error::from)/d'
    echo '}'
  } > "$out/adapter-rename.rs"
  for file in "$out"/*.rs; do test -s "$file"; done
''
