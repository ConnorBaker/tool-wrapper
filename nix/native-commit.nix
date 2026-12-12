{
  runCommand,
  rustPlatform,
  staticRustLibSrc,
  muslSrc,
  gnuSrc,
  xz,
  vendor,
  src,
}:
runCommand "native-publication-commit" { } ''
  mkdir -p "$out"
  cd ${vendor}/linux-raw-sys-0.12.1/src
  sha256sum --check --strict <<'HASHES'
  11ce9980908523605e6ce4c3bb5f1844d1cdd9f0633c1415070e07c084a725ae  aarch64/general.rs
  254249277e24d0a78c4e0c0b6f16f1c6584df42630680532e2688c4f1607c96e  x86_64/general.rs
  HASHES
  for arch in aarch64 x86_64; do
    grep -Fxq 'pub const EINTR: u32 = 4;' "$arch/errno.rs"
    grep -Fxq 'pub const ENOENT: u32 = 2;' "$arch/errno.rs"
    grep -Fxq 'pub const EINVAL: u32 = 22;' "$arch/errno.rs"
    {
      echo 'vstd::prelude::verus! {'
      sed -n -E '/^(pub const (O_(RDONLY|RDWR|NOFOLLOW|NOCTTY|NONBLOCK|CLOEXEC|DIRECTORY|LARGEFILE)|AT_FDCWD|AT_SYMLINK_NOFOLLOW|S_IFMT|S_IFREG|RENAME_NOREPLACE|__NR_(open|openat|renameat|renameat2|fsync|fcntl|newfstatat|fstat|unlinkat|close))): /p' "$arch/general.rs" | sed -E 's/__NR_([[:alnum:]]+)/__NR_\U\1/'
      echo '}'
    } > "$out/$arch.rs"
  done

  for platform in ${rustPlatform.rustLibSrc} ${staticRustLibSrc}; do
    (cd "$platform/std/src" && sha256sum --check --strict) <<'HASHES'
  918a4e12fdb6786d3ec600dd4b699230b640889f4e5ef4b56671772107f42a40  ../../core/src/ffi/c_str.rs
  59c4767c527acfe425121a0826ba2e7b4329d2dce00e976ae56df0e0babaf2a0  ../../alloc/src/ffi/c_str.rs
  9d6d8134748d4fa301339478ed6fdeb5fa6f555d4c39a83d66aefbdf744f4054  fs.rs
  baea17171eb861778e6b00c6998a16682449c9122f403401a39e1a6d1f6cfedc  os/fd/owned.rs
  9e9ec27df0d0a27257d09c7590a523a87c013d735708b81914fc5ca026064baf  os/fd/raw.rs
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
  block '1265,1266p' sys/fs/unix.rs | sed 's/cvt_r(|| unsafe { os_fsync(self.as_raw_fd()) })/cvt_r(io, target, file.descriptor)/' > "$out/std-fsync.rs"
  sed -n '775p' fs.rs | sed 's/self.inner.fsync()/std_fsync(io, target, file)/' > "$out/sync-all.rs"
  grep -Fxq '            libc::fsync(fd)' sys/fs/unix.rs
  grep -Fxq '    errno == libc::EINTR' sys/io/error/unix.rs
  grep -Fxq '        self.into_inner().into_inner().into_raw_fd()' os/fd/raw.rs
  grep -Fxq '        self.0.into_raw_fd()' sys/fd/unix.rs
  grep -Fxq '        ManuallyDrop::new(self).fd.as_inner()' os/fd/owned.rs
  sed -n '153p' sys/io/error/unix.rs | sed 's/libc::EINTR => Interrupted,/errno == EINTR/' > "$out/direct-interrupted.rs"
  sed -n '157p' sys/io/error/unix.rs | sed 's/libc::ENOENT => NotFound,/errno == 2/' > "$out/not-found.rs"
  grep -Fq 'Self::from_raw_os_error(err.raw_os_error() as _)' ${vendor}/rustix-1.1.6/src/io/errno.rs
  block '220p' os/fd/owned.rs | sed 's/libc::close(self.fd.as_inner())/io.kernel_close(opcode, file.descriptor)/' > "$out/drop-file.rs"

  grep -Fxq 'pub const EINTR: c_int = 4;' ${vendor}/libc-0.2.191/src/unix/linux_like/linux_l4re_shared.rs
  # cvt's -1 and errno pair is supplied as the returning kernel observation;
  # keep the std comparison and the first-terminal loop.
  retry() {
    echo 'verus_exec_expr!({'
    echo 'loop'
    echo 'invariant interrupted(call,start,io.history()), unchanged_slots(&baseline, io),'
    echo 'decreases io.interruptions_left(call),'
    echo '{'
    echo 'let ghost prior = io.history(); let ghost before = *io;'
    echo "let reply = $1;"
    if test "$2" = fd_reply; then
      echo 'proof { extend_opening(&baseline, &before, io, call, fd_reply(reply)); }'
    else
      echo 'proof { frame_slots(&baseline, &before, io); }'
    fi
    echo "proof { extend(call,start,prior,$2(reply)); }"
    sed -n "$3" "$4" | sed "$5"
    echo '})'
  }
  retry 'fsync_attempt(io, target, fd)' unit_reply '250,254p' sys/pal/unix/mod.rs \
    's/match cvt(f())/match reply/;s/Err(ref e) if e.is_interrupted()/Err(4)/' > "$out/std-retry.rs"

  tar --use-compress-program=${xz.bin}/bin/xz -xOf ${gnuSrc} glibc-2.44/sysdeps/unix/sysv/linux/fsync.c > "$TMPDIR/gnu-fsync.c"
  echo "15c43f9e7625b1dc35da867ae62b2759838c0094d93085b5d983d118ff48d989  $TMPDIR/gnu-fsync.c" | sha256sum --check --strict
  grep -Fxq 'libc_hidden_def (fsync)' "$TMPDIR/gnu-fsync.c"
  sed -n 's/^  return SYSCALL_CANCEL (fsync, fd);$/io.fsync(opcode, fd)/p' "$TMPDIR/gnu-fsync.c" > "$out/gnu-fsync.rs"

  cd ${muslSrc}
  sha256sum --check --strict <<'HASHES'
  260ca42e18a364b8fd0a2e8ce1a35b73ee1e7657bf2c1014d4de760f855b78fe  src/unistd/fsync.c
  d7d4192a8265f4d5ade02b9666b9cb4e164a734c49fec3f5eca965e91404dd98  src/internal/syscall_ret.c
  HASHES
  test "$(sed -n -E 's/^#define __NR_fsync[[:space:]]+([0-9]+)$/\1/p' arch/aarch64/bits/syscall.h.in)" = 82
  test "$(sed -n -E 's/^#define __NR_fsync[[:space:]]+([0-9]+)$/\1/p' arch/x86_64/bits/syscall.h.in)" = 74
  sed -n '6p' src/unistd/fsync.c | sed 's/return syscall_cp(SYS_fsync, fd);/io.fsync(opcode, fd)/' > "$out/musl-fsync.rs"

  # The thread-local errno write and std's -1 check carry this exact cause.
  block '6,10p' src/internal/syscall_ret.c | sed \
    -e 's/if (r > -4096UL)/if (raw as u64) > 0xfffffffffffff000u64/' \
    -e 's/errno = -r;/let errno = -(raw as i32);/;s/return -1;/return (-1,errno);/' \
    -e 's/return r;/(raw as i32,0)/' > "$out/decode-musl.rs"

  cd ${vendor}/rustix-1.1.6/src
  sha256sum --check --strict <<'HASHES'
  393c537e13cd1436b88fdc8fe124f5cfa4f53d7914c9d291fb265fe2afbede02  fs/abs.rs
  1b1a17f596b2c53e5ea146b56cc845aaa8a605a27c2a9577db1a657c5d05ce6a  fs/at.rs
  41246b5cd4faaa19b38ec21613fc246c46e1d65e3960d8b5330c367e097e528a  fs/fd.rs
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
  block '120p;123,126p' "$reader" | sed \
    -e 's/raw.is_in_range(-4095..0)/raw < 0/' \
    -e 's/Err(unsafe { Errno(raw.decode_error_code()) })/Err(Error::Os(errno(raw)))/' \
    -e 's/Ok(raw.decode_c_uint())/Ok(raw as u32)/' > "$out/decode-status-flags.rs"
  grep -Fxq '    backend::fs::syscalls::fcntl_getfl(fd.as_fd())' fs/fcntl.rs
  grep -Fxq '        ret_c_uint(syscall_readonly!(__NR_fcntl, fd, c_uint(F_GETFL))).map(OFlags::from_bits_retain)' backend/linux_raw/fs/syscalls.rs
  grep -Fxq '        Err(_) => Err(io::Errno::INVAL),' path/arg.rs
  grep -Fxq '        f(&CString::new(bytes).map_err(|_cstr_err| io::Errno::INVAL)?)' path/arg.rs
  # Unix Arg supplies a C string preserving the admitted NUL-free bytes.
  sed -n '47p' fs/abs.rs | sed 's/path.into_with_c_str(|path| backend::fs::syscalls::open(path, flags, mode))/linux_open(abi, path, flags, mode)/' > "$out/rustix-open.rs"
  {
    echo '{'
    sed -n '57p' backend/linux_raw/fs/syscalls.rs | sed 's/OFlags::LARGEFILE/large/'
    echo 'if matches!(abi, Abi::Arm) {'
    sed -n '61p' backend/linux_raw/fs/syscalls.rs | sed 's/openat(CWD, path, flags, mode)/at_open(path, flags, mode)/'
    echo '} else {'
    sed -n '65p' backend/linux_raw/fs/syscalls.rs | sed 's/ret_owned_fd(syscall_readonly!(__NR_open, path, flags, mode))/OpenRequest { opcode: x86::__NR_OPEN, start: None, path, flags, mode }/'
    echo '} }'
  } > "$out/linux-open.rs"
  block '77,79p' backend/linux_raw/fs/syscalls.rs | sed \
    -e 's/OFlags::LARGEFILE/large/' \
    -e 's/unsafe { ret_owned_fd(syscall_readonly!(__NR_openat, dirfd, path, flags, mode)) }/OpenRequest { opcode: arm::__NR_OPENAT, start: Some(arm::AT_FDCWD), path, flags, mode }/' > "$out/linux-openat.rs"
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

  # Both LP64 stat buffers carry the same field widths and ordering as the
  # matching kernel layout. x86-64 Rustix reads the timestamp words as signed.
  # The signed and unsigned eight-byte words have identical layout.
  layout() {
    sed -E 's/^[[:space:]]*pub(\(crate\))? //; s/(ffi::|crate::ctypes::)//g; s/__kernel_(u?long)_t/c_\1/g; s/Padding<([^>]+)>/\1/; s/usize\]/]/; s/(st_[acm]time:) c_u?long/\1 i64bits/'
  }
  for pair in 'aarch64 669,688' 'x86_64 644,661'; do
    read -r arch lines <<< "$pair"
    block_fields=$(sed -n "$lines"p backend/linux_raw/fs/types.rs | layout)
    kernel_fields=$(sed -n '/^pub struct stat {$/,/^}$/p' "${vendor}/linux-raw-sys-0.12.1/src/$arch/general.rs" | sed '1d;$d' | layout)
    test "$block_fields" = "$kernel_fields"
  done

  stat_buffer() {
    sed -e 's/MaybeUninit::<Stat>::uninit()/None/' \
      -e 's/ret(syscall!(__NR_newfstatat, dirfd, path, \&mut result, flags))/rustix_unit(io.newfstatat(opcode, dir, path, \&mut result, flags))/' \
      -e 's/ret(syscall!(__NR_fstat, fd, \&mut result))/rustix_unit(io.fstat(opcode, fd, \&mut result))/' \
      -e 's/result.assume_init()/result.unwrap()/'
  }
  block '662,664p' backend/linux_raw/fs/syscalls.rs | stat_buffer > "$out/linux-statat.rs"
  { echo '{'; sed -n '537,538p;543p' backend/linux_raw/fs/syscalls.rs; echo '}'; } | stat_buffer > "$out/linux-fstat.rs"
  sed -n '361s/path.into_with_c_str(|path| backend::fs::syscalls::statat(dirfd.as_fd(), path, flags))/linux_statat(io, abi, dir, path, flags)/p' fs/at.rs > "$out/rustix-statat.rs"
  sed -n '157s/backend::fs::syscalls::fstat(fd.as_fd())/linux_fstat(io, abi, file.descriptor)/p' fs/fd.rs > "$out/rustix-fstat.rs"
  sed -n '255s/path.into_with_c_str(|path| backend::fs::syscalls::unlinkat(dirfd.as_fd(), path, flags))/linux_unlinkat(io, abi, dir, path, flags)/p' fs/at.rs > "$out/rustix-unlink.rs"
  sed -n '1220s/unsafe { ret(syscall_readonly!(__NR_unlinkat, dirfd, path, flags)) }/rustix_unit(io.unlinkat(opcode, dir, path, flags))/p' backend/linux_raw/fs/syscalls.rs > "$out/linux-unlink.rs"
  {
    echo '{'
    sed -n '363s/linux_raw_sys::general::S_IFMT/kind/p' backend/linux_raw/fs/types.rs
    sed -n '364s/linux_raw_sys::general::S_IFREG => Self::RegularFile/regular => true/p' backend/linux_raw/fs/types.rs |
      sed 's/^ *regular =>/            n if n == regular =>/'
    echo '_ => false, } }'
  } > "$out/regular-mode.rs"

  identity=${src}/src/file_identity.rs
  {
    echo '{'
    awk '/^    fn from_stat[(]/,/^    }/' "$identity" | sed '1d;$d' | sed \
      -e '/use rustix::fs::FileType;/d;s/Self {/Entry {/' \
      -e 's/info.st_dev/info.dev/;s/info.st_ino/info.ino/;s/info.st_size/info.size/;s/info.st_nlink/info.links/' \
      -e 's/info.st_mtime as i64/info.modified.0/;s/info.st_mtime_nsec as i64/#[verifier::truncate] (info.modified.1 as i64)/' \
      -e 's/info.st_ctime as i64/info.changed.0/;s/info.st_ctime_nsec as i64/#[verifier::truncate] (info.changed.1 as i64)/' \
      -e 's/FileType::from_raw_mode(info.st_mode) == FileType::RegularFile/regular_mode(info.mode)/'
    echo '}'
  } > "$out/entry-fields.rs"
  awk '/^    pub[(]crate[)] fn at[(]/,/^    }/' "$identity" | sed -n 's/statat(CWD, path, AtFlags::SYMLINK_NOFOLLOW)/entry_result(statat(io, abi, cwd, path, nofollow))/p' > "$out/entry-at.rs"
  # Both Rustix byte-slice paths give the callback the unchanged bytes
  # with one final NUL, or reject an embedded NUL before the callback.
  sed -n '/^impl Arg for &PathBuf {/,/^}/p' path/arg.rs | grep -Fxq '        self.as_os_str().into_with_c_str(f)'
  sed -n '/^impl Arg for &OsStr {/,/^}/p' path/arg.rs | grep -Fxq '        return self.as_bytes().into_with_c_str(f);'
  sed -n '/^impl Arg for &\[u8\] {/,/^}/p' path/arg.rs | grep -Fxq '        with_c_str(self, f)'
  grep -Fxq '        ptr::copy_nonoverlapping(bytes.as_ptr(), buf_ptr, bytes.len());' path/arg.rs
  grep -Fxq '    match CStr::from_bytes_with_nul(unsafe { slice::from_raw_parts(buf_ptr, bytes.len() + 1) }) {' path/arg.rs
  grep -Fxq '        f(&CString::new(bytes).map_err(|_cstr_err| io::Errno::INVAL)?)' path/arg.rs
  grep -Fq "buf_ptr.add(bytes.len()).write(b'" path/arg.rs
  grep -Fxq '        Err(_) => Err(io::Errno::INVAL),' path/arg.rs
  awk '/^    pub[(]crate[)] fn follow[(]/,/^    }/' "$identity" | sed '1d;$d' | sed \
    -e '/use rustix::fs::{AtFlags, CWD, statat};/d' \
    -e 's/statat(CWD, path, AtFlags::empty())/entry_result(statat_bytes(io, abi, cwd, path, 0))/' \
    -e 's/statat(CWD, path, AtFlags::SYMLINK_NOFOLLOW)/entry_result(statat_bytes(io, abi, cwd, path, 256))/' \
    -e '/^[[:space:]]*\.map(Self::from_stat)$/d; /^[[:space:]]*\.map_err(Into::into)$/d' \
    > "$out/entry-follow.rs"
  awk '/^    pub[(]crate[)] fn from_file[(]/,/^    }/' "$identity" | sed -n 's/rustix::fs::fstat(file)/entry_result(fstat(io, abi, file))/p' > "$out/entry-file.rs"
  grep -Fxq '            .map(Self::from_stat)' "$identity"
  grep -Fxq '            .map_err(Into::into)' "$identity"

  files=${src}/src/files.rs
  fragment() {
    awk -v start="$1" '$0 ~ start,$0 ~ (start ~ /^\^    / ? "^    }" : "^}")' "$2" | sed '1d;$d'
  }
  {
    echo '{'
    fragment '^fn output_metadata[(]' "$files" | sed \
      -e 's/Entry::at(path)/entry_at(io, abi, path)/' \
      -e 's/error.kind() == io::ErrorKind::NotFound/not_found(error)/'
    echo '}'
  } > "$out/output-metadata.rs"
  awk '/^impl<C:.* direct::Output<PathBuf/,/^}/' "$files" > "$TMPDIR/direct-output"
  fragment '^    fn lookup[(]' "$TMPDIR/direct-output" | sed 's/output_metadata(path)/output_metadata(io, abi, path)/' > "$out/direct-lookup.rs"
  {
    echo '{'
    fragment '^    fn open[(]' "$TMPDIR/direct-output" | sed \
      -e 's/open_nonblocking(path, /open_nonblocking(io, abi, path, /;s/OFlags::RDWR/rdwr/;s/OFlags::NOFOLLOW/nofollow/;s/OFlags::NOCTTY/noctty/' \
      -e 's/let file = \(.*\))?;/let file = match \1) { Ok(file) => file, Err(error) => return Err(error) }; proof_decl! { let ghost acquired = *io; }/' \
      -e 's/let entry = Entry::from_file(\&file)?;/let entry = match entry_from_file(io, abi, \&file) { Ok(entry) => entry, Err(error) => { proof_decl! { let ghost inspected = *io; } let fd = file.descriptor; retire_file(io, target, file); proof! { rejected_open(abi, path@, \&baseline, \&acquired, \&inspected, io, fd, error); } return Err(error); } };/' \
      -e 's/^        Ok((file, entry))/        proof! { retain(\&baseline,\&acquired,io); assert(io.history().drop_last() =~= acquired.history()); assert(current_slots(io) == current_slots(\&acquired)); } Ok((file, entry))/'
    echo '}'
  } > "$out/direct-open.rs"
  {
    echo '{'
    fragment '^    fn close[(]' "$TMPDIR/direct-output" | sed \
      -e 's/if unsafe { libc::close(file.into_raw_fd()) } < 0 {/let (_,value,errno) = close_raw(io,target,file.descriptor); if value < 0 {/' \
      -e 's/let error = io::Error::last_os_error();/let error = errno;/' \
      -e 's/error.kind() == io::ErrorKind::Interrupted/interrupted(error)/' \
      -e 's/direct::Close::Failed(error)/direct::Close::Failed(Error::Os(error))/'
    echo '}'
  } > "$out/direct-close.rs"
  fragment '^    fn unlink[(]' "$TMPDIR/direct-output" | sed \
    -e 's/rustix::fs::unlinkat(rustix::fs::CWD, path, rustix::fs::AtFlags::empty())/unlinkat(io, abi, cwd, path, 0)/' \
    -e '/\.map_err(Into::into)/d' > "$out/direct-unlink.rs"

  output=${src}/src/output.rs
  {
    echo '{'
    fragment '^fn lookup<T>[(]' "$output" | sed 's/e.kind() == io::ErrorKind::NotFound/not_found(e)/'
    echo '}'
  } > "$out/publication-lookup-value.rs"
  {
    echo '{'
    fragment '^fn regular_at[(]' "$output" | sed \
      -e 's/statat(parent, path, /statat(io, abi, parent, path, /;s/AtFlags::SYMLINK_NOFOLLOW/nofollow/;s/AtFlags::empty()/0/' \
      -e 's/let stat = \(.*\))?;/let stat = match \1) { Ok(stat) => stat, Err(error) => return Err(error) };/' \
      -e 's/FileType::from_raw_mode(stat.st_mode) == FileType::RegularFile/regular_mode(stat.mode)/'
    echo '}'
  } > "$out/publication-regular-at.rs"
  fragment '^    fn destination[(]' "$output" | sed \
    -e 's/regular_at(parent, Path::new(OsStr::from_bytes(name)))/regular_at(io, abi, parent.descriptor, name)/' \
    -e 's/regular_at(CWD, Path::new(OsStr::from_bytes(name)))/regular_at(io, abi, -100, name)/' > "$out/publication-destination.rs"
  fragment '^    fn lookup[(].*Lookup<bool,' "$output" | sed \
    's/regular_at(CWD, path)/regular_at(io, abi, cwd, path)/' > "$out/publication-initial.rs"
  fragment '^    fn lookup[(].*Lookup<Entry,' "$output" | sed \
    's/Entry::at(path)/entry_at(io, abi, path)/' > "$out/publication-staged-entry.rs"
  fragment '^    fn open[(].*File>' "$output" | sed \
    -e 's/open_nonblocking(path, /open_nonblocking(io, abi, path, /' \
    -e 's/OFlags::RDWR/rdwr/;s/OFlags::NOFOLLOW/nofollow/;s/OFlags::NOCTTY/noctty/' > "$out/publication-staged-open.rs"
  fragment '^    fn edit[(].*Editor' "$output" | sed \
    's/Artifact::edit_checked(file, size, edit)/checked_edit(io, abi, file, size, edit, \&mut called)/' > "$out/publication-edit.rs"
  artifact="$(dirname "$output")/artifact.rs"
  {
    echo '{'
    fragment '^    fn metadata[(]' "$artifact" | sed \
      -e 's/fstat(file)?/stat?/' \
      -e 's/matches!(/regular_mode(/; /FileType::RegularFile/d; s/FileType::from_raw_mode(metadata.st_mode),/metadata.mode/;s/metadata.st_size as u64/metadata.size/'
    echo '}'
  } > "$out/publication-artifact-metadata.rs"
  {
    echo '{'
    fragment '^fn appends[(]' "$artifact" | sed \
      -e 's/fcntl_getfl(file)/status_flags(io, abi, file)/;s/flags.contains(OFlags::APPEND)/flags \& APPEND != 0/;s/Err(error.into())/Err(error)/'
    echo '}'
  } > "$out/publication-artifact-appends.rs"
  admission="$(dirname "$artifact")/artifact/admission.rs"
  {
    echo '{'
    awk '/^pub\(super\) fn edit_checked</,/^}/' "$admission" |
      sed '1,/^) -> Result<R, Rejection<E>> {/d;$d' |
      sed -e '/^    proof_decl!/d; /^    proof! {/,/^    }/d' \
        -e 's/admit(io, file, Some(expected))/admit_native(io, abi, file, expected).map_err(admission_error)/' \
        -e '/^    let reply =/i\proof_decl! { let ghost prepared = io.kernel; } proof! { *called = Ghost(Some(io.kernel.history().len() as int)); }' \
        -e 's/io.invoke(file, size, editor)/editor.invoke(\&mut io.kernel, file, size)/' \
        -e '/^    let reply =/a\proof! { retained_after_preparation(\&baseline,\&prepared,\&io.kernel,file.descriptor); }'
    echo '}'
  } > "$out/publication-checked-edit.rs"
  fragment '^    fn stat[(]' "$output" | sed \
    's/Entry::from_file(file)/entry_from_file(io, abi, file)/' > "$out/publication-staged-stat.rs"
  awk '/^    fn parent\(&mut self, directory:/,/^    }/' "$output" | sed '1d;$d' | sed \
    -e 's/open_nonblocking(/open_nonblocking(io, abi,/' \
    -e 's/OsStr::from_bytes(directory)/directory_path/;s/OFlags::RDONLY/rdonly/;s/OFlags::DIRECTORY/directory/' > "$out/parent.rs"
  awk '/^    fn sync\(&mut self, file:/,/^    }/' "$output" | sed '1d;$d;s/file.sync_all()/sync_all(io, target, file)/' > "$out/adapter-sync.rs"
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
