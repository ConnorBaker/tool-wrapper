{
  runCommand,
  gnuSrc,
  muslSrc,
  rustPlatform,
  staticRustLibSrc,
  stdenv,
  vendor,
  xz,
}:
runCommand "rust-linux-scratch-lease" { } ''
  mkdir -p "$out"
  local_source=${../src/scratch.rs}
  body() {
    awk -v start="$1" -v end="$2" '$0 ~ start { active=1; next } active && $0 ~ end { exit } active { print }' "$local_source"
  }
  cat > expected <<'HASHES'
  60535718ad740747074fb60a9c508156508d3e8129355ac21e8eadf6731e24bf  os/linux/fs.rs
  2dab92cdbec51b006307496b24cc757d7b2bc4056eff156d0fff445f66c1d2f5  ../../core/src/option.rs
  038fb0ad99eb2d21744410aa3fc9a6b99a4251fe0b978433f05dc0cd7cdde055  os/unix/fs.rs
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
      -e 's/let result = cvt(unsafe { libc::flock(self.as_raw_fd(), \(.*\)) })/let result = acquisition::libc_flock(io,target,file.raw_slot() as i32,\1)/' -e 's/libc:://g' \
      -e 's/err.kind() == io::ErrorKind::WouldBlock/err == EWOULDBLOCK/'
    echo '}'
  } > "$out/flock.rs"
  sed -n '220s/let _ = libc::close(self.fd.as_inner());/{ let _ = io.close(slot); }/p' os/fd/owned.rs > "$out/close.rs"

  abi=${vendor}/linux-raw-sys-0.12.1/src/${stdenv.hostPlatform.parsed.cpu.name}
  for flag in O_RDONLY O_DIRECTORY O_NOFOLLOW O_CLOEXEC O_LARGEFILE LOCK_EX LOCK_NB; do
    sed -n "s/^pub const $flag: u32 = \([0-9]*\);$/\1/p" "$abi/general.rs" > "$out/$flag.rs"
    test -s "$out/$flag.rs"
  done
  for error in EINTR EAGAIN EWOULDBLOCK EEXIST ENOENT; do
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
  sed -n '69,72p' src/io/errno.rs | sed -e 's/f()/io.openat(path,flags | OFlags::LARGEFILE,mode)/' \
    -e 's/Errno::INTR/EINTR/' > "$out/retry.rs"

  {
    echo '{'
    body '^fn open_directory[(]' '^}$' | sed \
      's/Ok(retry_on_intr(|| openat(\&at, path, flags, Mode::empty()))?.into())/retry_open(io, path, flags, 0)/'
    echo '}'
  } > "$out/open.rs"
  {
    echo '{'
    sed -n '77,79p' src/backend/linux_raw/fs/syscalls.rs | sed \
      -e 's/OFlags::LARGEFILE/large/' \
      -e 's/unsafe { ret_owned_fd(syscall_readonly!(__NR_openat, dirfd, path, flags, mode)) }/native_commit::owned_fd(io.reopen_at(target,OpenRequest{opcode,start:Some(dirfd),path,flags,mode},owner))/'
    echo '}'
  } > "$out/release_openat.rs"
  sed -n '69,72p' src/io/errno.rs | sed -e 's/match f()/match next/' -e 's/Errno::INTR/EINTR/' > "$out/release_retry.rs"
  {
    echo '{'
    body '^fn open_directory[(]' '^}$' | sed \
      -e 's/OFlags::RDONLY/rdonly/g;s/OFlags::DIRECTORY/directory/g;s/OFlags::NOFOLLOW/nofollow/g;s/OFlags::CLOEXEC/cloexec/g' \
      -e 's/Ok(retry_on_intr(|| openat(\&at, path, flags, Mode::empty()))?.into())/reopen_retry(io,target,owner,path,flags,0)/'
    echo '}'
  } > "$out/release_open.rs"
  {
    echo '{'
    body '^    fn independent[(]' '^    }$' | sed -e 's/open_directory(lease, /reopen_directory(\&mut self.kernel, self.target, lease, /' \
      -e 's/Path::new("\([^"]*\)")/b"\1"/' -e 's/self\.0/self.path/'
    echo '}'
  } > "$out/independent.rs"
  {
    echo '{'
    body '^    fn relinquish[(]' '^    }$' | sed 's/drop(lease)/close_owned(\&mut self.kernel, self.target, lease)/'
    echo '}'
  } > "$out/relinquish.rs"
  {
    echo '{'
    body '^    fn try_lock[(]' '^    }$' | sed 's/file.try_lock()/std_try_lock(\&mut self.kernel,self.target,file)/;s/fs::TryLockError/TryLockError/g'
    echo '}'
  } > "$out/probe.rs"
  cd ${staticRustLibSrc}/std/src
  for field in dev ino uid mode nlink; do
    grep -Fqx "        self.st_$field()" os/unix/fs.rs
    grep -Fq "self.as_inner().as_inner().st_$field as " os/linux/fs.rs
  done
  test "$(sed -n '1134p' fs.rs)" = '        self.inner.file_attr().map(Metadata)'
  test "$(sed -n '519p' sys/fs/unix.rs)" = '        self.stat.st_size as u64'
  test "$(sed -n '2117p' fs.rs)" = '        self.0.size()'
  test "$(sed -n '150p' sys/io/error/unix.rs)" = '        libc::EEXIST => AlreadyExists,'
  test "$(sed -n '157p' sys/io/error/unix.rs)" = '        libc::ENOENT => NotFound,'
  test "$(sed -n '752p' sys/fs/unix.rs)" = '        self.is(libc::S_IFDIR)'
  test "$(sed -n '755p' sys/fs/unix.rs)" = '        self.is(libc::S_IFREG)'
  test "$(sed -n '766p' sys/fs/unix.rs)" = '        self.mode & libc::S_IFMT'
  # Acquisition preserves mkdir/open ordering and the two independent status
  # samples around flock. Bind public Rust paths and metadata to Linux replies.
  {
    echo '{'
    body '^    fn open[(]' '^    }$' | sed \
      -e 's/DirBuilder::new().mode(\([^)]*\)).create(\&self.0)/mkdir(maker,target,\&self.0,\1)/' \
      -e 's/open_directory(CWD, \&self.0)/open_directory(\&mut self.1, \&self.0)/' \
      -e 's/e.kind() == io::ErrorKind::AlreadyExists/matches!(e,Error::Os(EEXIST))/;s/e.kind() == io::ErrorKind::NotFound/e == ENOENT/;s/Err(e) => Err(e),/Err(e) => Err(Error::Os(e)),/'
    echo '}'
  } > "$out/acquire_open.rs"
  body '^    fn discard[(]' '^    }$' | sed 's/drop(dir);/close_candidate(\&mut self.1, dir)/' > "$out/discard.rs"
  {
    echo '{'
    body '^    fn metadata[(]' '^    }$' | sed 's/dir.metadata()/io.fstat(dir)/;s/info.uid()/info.uid/;s/info.mode()/info.mode/'
    echo '}'
  } > "$out/metadata.rs"
  awk '/^pub[(]crate[)] fn file_identity[(]/{getline;print;exit}' ${../src/files.rs} | sed 's/info.dev()/info.dev/;s/info.ino()/info.ino/' > "$out/identity.rs"
  {
    echo '{'
    body '^fn path_identity[(]' '^}$' | sed 's/fs::symlink_metadata(path)/io.lstat(path)/;s/e.kind() == io::ErrorKind::NotFound/e == ENOENT/'
    echo '}'
  } > "$out/binding.rs"
  body '^    fn lock[(]' '^    }$' | sed 's/dir.lock()/blocking(dir)/' > "$out/acquire_lock.rs"
  {
    echo '{'
    sed -n '1336,1337p' ${staticRustLibSrc}/std/src/sys/fs/unix.rs | sed \
      's/cvt(unsafe { libc::flock(self.as_raw_fd(), libc::\([^)]*\)) })/let raw = file.flock(\1); let kernel = \&*file; include!(concat!(env!("RUST_UNIX_FILE_EXT"),"\/cvt.rs"))/'
    echo '}'
  } > "$out/blocking.rs"
  {
    echo '{'
    sed -n '1336,1337p' sys/fs/unix.rs | sed \
      's/cvt(unsafe { libc::flock(self.as_raw_fd(), libc::\([^)]*\)) })/libc_flock(kernel,target,dir.raw(),\1)/'
    echo '}'
  } > "$out/blocking_slot.rs"
  sed -n '240s/if t.is_minus_one() { Err(io::Error::last_os_error()) } else { Ok(t) }/if word == -1 { Err(errno.unwrap()) } else { Ok(word) }/p' \
    sys/pal/unix/mod.rs > "$out/flock_cvt.rs"
  test -s "$out/flock_cvt.rs"
  gnu_libc="$TMPDIR/gnu-libc"
  mkdir "$gnu_libc"
  (
    cd "$gnu_libc"
    tar --use-compress-program=${xz.bin}/bin/xz -xf ${gnuSrc} --strip-components=1 --wildcards \
      '*/sysdeps/unix/sysv/linux/syscalls.list' '*/sysdeps/unix/sysv/linux/x86_64/syscalls.list'
    printf '%s  %s\n' '03f686b820b2bff6b4e19ca0463267148ab2e49386ea58abca6dc7fcd0725660' sysdeps/unix/sysv/linux/syscalls.list | sha256sum --check
    test "$(awk '$1=="flock" {print $3,$4,$5,$6}' sysdeps/unix/sysv/linux/syscalls.list)" = 'flock i:ii __flock flock'
    test -z "$(awk '$1=="flock" {print}' sysdeps/unix/sysv/linux/x86_64/syscalls.list)"
  )
  printf '%s  %s\n' '1b7f62ab3aaaa2e48063cc2cc7c295dac1fbb3054f4343b1e805b87ac0794a74' ${muslSrc}/src/linux/flock.c | sha256sum --check
  grep -Eq '^[[:blank:]]+return syscall[(]SYS_flock, fd, op[)];$' ${muslSrc}/src/linux/flock.c
  # The same pinned libc assemblies use different open requests for the
  # descriptor-relative directory cursor.
  (
    cd "$gnu_libc"
    tar --use-compress-program=${xz.bin}/bin/xz -xf ${gnuSrc} --strip-components=1 --wildcards \
      '*/sysdeps/unix/sysv/linux/opendir.c' '*/sysdeps/unix/sysv/linux/open64_nocancel.c' \
      '*/sysdeps/unix/sysv/linux/close_nocancel_nostatus.c' \
      '*/sysdeps/unix/sysv/linux/aarch64/bits/fcntl.h' '*/sysdeps/unix/sysv/linux/x86/bits/fcntl.h'
    (cd sysdeps/unix/sysv/linux && sha256sum --check) <<'HASHES'
  0177f7f7c7f9bf084f3047fd100d3e396417994a08b16adf3c0b0dd7fb89f4b8  opendir.c
  daa78aaa81d7368b823821587ee0f0c04a120dd01f8732a44d0fbde88fc82978  open64_nocancel.c
  6ad05f2b3eae2446cf669cdbe7f555339081f3acaaebd13309026dbfce3af3b0  close_nocancel_nostatus.c
  HASHES
    gnu_open=sysdeps/unix/sysv/linux/opendir.c
    grep -Fq 'return opendir_tail (__open_nocancel (name, opendir_oflags));' "$gnu_open"
    grep -Fq 'if (__glibc_unlikely (__fstat64_time64 (fd, &statbuf) < 0))' "$gnu_open"
    grep -Fq 'if (__glibc_unlikely (! S_ISDIR (statbuf.st_mode)))' "$gnu_open"
    grep -Fq 'return __alloc_dir (fd, true, 0, &statbuf);' "$gnu_open"
    test "$(sed -n '59s/.*__close_nocancel_nostatus (fd);/yes/p;131s/.*__close_nocancel_nostatus (fd);/yes/p' "$gnu_open" | wc -l)" -eq 2
    sed -n '26s/.*INTERNAL_SYSCALL_CALL (close, fd);/io.rollback(opcode,fd)/p' sysdeps/unix/sysv/linux/close_nocancel_nostatus.c > "$out/opendir-gnu-rollback.rs"
    grep -Fq 'opendir_oflags = O_RDONLY|O_NDELAY|O_DIRECTORY|O_LARGEFILE|O_CLOEXEC' sysdeps/unix/sysv/linux/opendir.c
    grep -Fq 'return INLINE_SYSCALL_CALL (openat, AT_FDCWD, file, oflag | O_LARGEFILE,' sysdeps/unix/sysv/linux/open64_nocancel.c
    grep -Fxq '  int mode = 0;' sysdeps/unix/sysv/linux/open64_nocancel.c
    for arch in aarch64 x86; do
      test "$(awk '$0 ~ /^#[[:blank:]]*define[[:blank:]]+__O_LARGEFILE[[:blank:]]+0$/ {print $NF}' "sysdeps/unix/sysv/linux/$arch/bits/fcntl.h")" = 0
    done
  )
  (cd ${muslSrc}/src && sha256sum --check) <<'HASHES'
  da4ad78781da4d61461adf6b8915188842b234c7af586418cb460a1da8918a81  dirent/opendir.c
  ada3215946a79da13834950cdacab667c0bffdbb6bd7fbbb348bd0bf82fe2c88  fcntl/open.c
  4f9158fa2a76d09d5e51c432c47f3ea67eb5ded62b3964cb277791a4997b79c8  internal/syscall.h
  HASHES
  grep -Fq 'open(name, O_RDONLY|O_DIRECTORY|O_CLOEXEC)' ${muslSrc}/src/dirent/opendir.c
  sed -n '16s/.*__syscall(SYS_close, fd);/io.rollback(opcode,fd)/p' ${muslSrc}/src/dirent/opendir.c > "$out/opendir-musl-rollback.rs"
  test -s "$out/opendir-gnu-rollback.rs"
  test -s "$out/opendir-musl-rollback.rs"
  grep -Fq '__syscall(SYS_fcntl, fd, F_SETFD, FD_CLOEXEC);' ${muslSrc}/src/fcntl/open.c
  for arch in aarch64 x86_64; do
    abi_file="${vendor}/linux-raw-sys-0.12.1/src/$arch/general.rs"
    field() {
      sed -n "s/^pub const $1: $2 = \(-\{0,1\}[0-9]*\);$/\1/p" "$abi_file"
    }
    openat_num=$(field __NR_openat u32)
    cwd=$(field AT_FDCWD i32)
    features=$(( $(field O_RDONLY u32) | $(field O_DIRECTORY u32) | $(field O_CLOEXEC u32) ))
    printf 'DirectoryOpen { number:%s, base:Some(%s), flags:%s, mode:0 }\n' \
      "$openat_num" "$cwd" "$(( features | $(field O_NONBLOCK u32) ))" > "$out/opendir-gnu-$arch.rs"
    musl_flags=$(( features | $(field O_LARGEFILE u32) ))
    if [ "$arch" = aarch64 ]; then
      printf 'DirectoryOpen { number:%s, base:Some(%s), flags:%s, mode:0 }\n' \
        "$openat_num" "$cwd" "$musl_flags" > "$out/opendir-musl-$arch.rs"
    else
      printf 'DirectoryOpen { number:%s, base:None, flags:%s, mode:0 }\n' \
        "$(field __NR_open u32)" "$musl_flags" > "$out/opendir-musl-$arch.rs"
    fi
  done
  for arch in aarch64 x86_64; do
    sed -n 's/^pub const __NR_flock: u32 = \([0-9]*\);$/\1/p'       "${vendor}/linux-raw-sys-0.12.1/src/$arch/general.rs" > "$out/flock-$arch.rs"
    test -s "$out/flock-$arch.rs"
  done
  {
    echo '{'
    body '^fn marker_file[(]' '^}$' | sed 's/info.is_file()/info.mode \& 0o170000 == 0o100000/g; s/info.uid()/info.uid/g; s/info.nlink()/info.links/g; s/info.len()/info.size/g'
    echo '}'
  } > "$out/marker_file.rs"
  {
    echo '{'
    body '^    fn inspect[(]' '^    }$' | sed \
      -e ':a;N;$!ba;s/self\n *\.directory\n *\.join(OsStr::from_bytes(marker))\n *\.symlink_metadata()/marker_status(io,target,root,name,verus_exec_expr!(Ghost(world)),verus_exec_expr!(Ghost(key)))/' \
      -e 's/info.is_file()/info.mode \& 0o170000 == 0o100000/g; s/info.uid()/info.uid/g; s/info.nlink()/info.links/g; s/info.len()/info.size/g' \
      -e 's/e.kind() == io::ErrorKind::NotFound/e == ENOENT/g'
    echo '}'
  } > "$out/inspect.rs"
  {
    echo '{'
    body '^    fn entries[(]' '^    }$' | sed \
      's/PathBuf::from(descriptor_path(dir))/descriptor_path::<K>(dir.raw())/;s/fs::read_dir(\&directory)/read_dir(io,target,\&directory,scope)/;s/Ok(DirectoryEntries {/Ok((/;s/^            entries: /            /;s/^        })$/        ))/'
    echo '}'
  } > "$out/entries.rs"
  grep -Fxq '    fs_imp::read_dir(path.as_ref()).map(ReadDir)' fs.rs
  grep -Fxq '    imp::readdir(path)' sys/fs/mod.rs
  test "$(sed -n '1846p' sys/fs/unix.rs)" = 'pub fn readdir(path: &Path) -> io::Result<ReadDir> {'
  {
    echo '{'
    sed -n '1847,1850p;1853,1854p' sys/fs/unix.rs | sed \
      -e 's/run_path_with_cstr(path, \&|p| unsafe { Ok(libc::opendir(p.as_ptr())) })?/libc_opendir(io,target,path,scope)/' \
      -e 's/if ptr.is_null()/if let Err(error)=ptr/' \
      -e 's/Err(Error::last_os_error())/Err(error)/' \
      -e 's/Ok(ReadDir::new(inner))/Ok(ptr.unwrap())/'
    echo '}'
  } > "$out/std_read_dir.rs"
  body '^    fn finish_entries[(]' '^    }$' | sed 's/drop(list);/self.listing=Some(finish_entries(list))/' > "$out/finish_entries.rs"
  cd ${staticRustLibSrc}/std/src
  sed -n '1010s/self.dir.root.join(self.file_name_os_str())/crate::native_reservation::join(\&entry.root,\&entry.name)/p' sys/fs/unix.rs > "$out/entry_path.rs"
  test -s "$out/entry_path.rs"
  test "$(sed -n '1014p' sys/fs/unix.rs)" = '        self.file_name_os_str().to_os_string()'
  test "$(sed -n '1060p' sys/fs/unix.rs)" = '        run_path_with_cstr(&self.path(), &lstat)'
  test "$(sed -n '1044p' sys/fs/unix.rs)" = '        cvt(unsafe { fstatat64(fd, name, &mut stat, libc::AT_SYMLINK_NOFOLLOW) })?;'
  sed -n '2235,2239p' ../../core/src/option.rs | sed 's/match self/match sample/' > "$out/transpose.rs"
  body '^    fn next[(]' '^    }$' > "$TMPDIR/next_body"
  {
    echo '{'
    sed -n '2,3p' "$TMPDIR/next_body" | sed 's/entry.file_name().into_vec()/entry.bytes()/'
    echo '}'
  } > "$out/name_pair.rs"
  sed -n '1s/self.entries.next().transpose()?.map(|entry| {/transpose(stream_next(self.actor.as_ref().unwrap(),\&mut self.entries,\&mut self.ended))?.map(name_pair))/p' "$TMPDIR/next_body" > "$out/next.rs"
  test "$(sed -n '4p' "$TMPDIR/next_body")" = '        }))'
  {
    echo '{'
    sed -n '867,868p' sys/fs/unix.rs | sed \
      -e 's/set_errno(0)/io.set_errno(0)/' \
      -e 's/let entry_ptr: \*const dirent64 = readdir64(self.inner.dirp.0);/let row = native_readdir::read(io); actor.publish(io,row)/'
    echo '}'
  } > "$out/std_readdir.rs"
  {
    echo '{'
    sed -n '802,804p' sys/fs/unix.rs | sed 's/self.end_of_stream/*ended/'
    echo '}'
  } > "$out/std_readdir_ended.rs"
  {
    echo '{'
    sed -n '872p;876,879p' sys/fs/unix.rs | sed \
      -e 's/self.end_of_stream/*ended/' -e 's/return match errno()/match io.errno()/' \
      -e 's/Err(Error::from_raw_os_error(e))/Err(e)/' -e 's/};$/}/'
    echo '}'
  } > "$out/std_readdir_null.rs"
  sed 's/match io.errno()/match errno/' "$out/std_readdir_null.rs" > "$out/remove_read_end.rs"
  {
    echo '{'
    sed -n '905,907p' sys/fs/unix.rs | sed 's/name_bytes == b"\." || name_bytes == b"\.\."/dot_name(\&key.name)/'
    echo '}'
  } > "$out/std_readdir_dot.rs"
  {
    sed -n '1090,1099p' sys/fs/unix.rs | sed -e 's/self.entry.d_type/entry.dtype/' \
      -e 's/Ok(FileType { mode: libc::S_IF\([A-Z]*\) })/Ok(S_IF\1)/' -e 's/libc::DT_/DT_/g' \
      -e 's/self.metadata().map(|m| m.file_type())/entry_status(io,stream,target,entry).map(stat_mode)/'
  } > "$out/file_type.rs"
  for kind in FIFO CHR DIR BLK REG LNK SOCK; do
    sed -n "s/^pub const DT_$kind: u32 = \([0-9]*\);$/\1/p" "$abi/general.rs" > "$out/DT_$kind.rs"
    test -s "$out/DT_$kind.rs"
    mode_flag=S_IF$kind
    if [ "$kind" = FIFO ]; then mode_flag=S_IFIFO; fi
    sed -n "s/^pub const $mode_flag: u32 = \([0-9]*\);$/\1/p" "$abi/general.rs" > "$out/$mode_flag.rs"
    test -s "$out/$mode_flag.rs"
  done
  body '^    fn is_directory[(]' '^    }$' | sed 's/entry.file_type()?.is_dir()/file_type(io,stream,target,entry)? \& 0o170000 == S_IFDIR/' > "$out/is_directory.rs"
  {
    echo '{'
    body '^    fn remove[(]' '^    }$' | sed 's/fs::remove_dir_all(entry.path())/remove_at(io,target,\&entry_path(\&entry),true,world,verus_exec_expr!(Ghost(entry.name@)),listing)/;s/fs::remove_file(entry.path())/remove_at(io,target,\&entry_path(\&entry),false,world,verus_exec_expr!(Ghost(entry.name@)),listing)/'
    echo '}'
  } > "$out/remove.rs"
  {
    echo '{'
    body '^    fn create[(]' '^    }$' | sed -e ':a;N;$!ba;s/OpenOptions::new()\n *\.write(\([^)]*\))\n *\.mode(\([^)]*\))\n *\.create_new(\([^)]*\))\n *\.open(self.directory.join(OsStr::from_bytes(marker)))/io.create(root,marker,\1,\2,\3)/;s/file.metadata()/io.fstat_marker(\&file)/;s/drop(file)/io.close_marker(file)/'
    echo '}'
  } > "$out/create.rs"
  # Linux remove_dir_all. Keep the child try block local to its action;
  # a failed readdir is returned by the immediately preceding question mark.
  cd ${staticRustLibSrc}/std/src
  sed -n 's/^pub const AT_FDCWD: i32 = \(-[0-9]*\);$/\1/p' "$abi/general.rs" > "$out/AT_FDCWD.rs"
  for flag in AT_REMOVEDIR DT_UNKNOWN; do
    sed -n "s/^pub const $flag: u32 = \([0-9]*\);$/\1/p" "$abi/general.rs" > "$out/$flag.rs"
  done
  test "$(sed -n '3308p' fs.rs)" = '    fs_imp::remove_dir_all(path.as_ref())'
  test "$(sed -n '2493p' sys/fs/unix.rs)" = '        run_path_with_cstr(p, &remove_dir_all_modern)'
  test "$(sed -n '2446p' sys/fs/unix.rs)" = '        for child in dir {'
  test "$(sed -n '2447p' sys/fs/unix.rs)" = '            let child = child?;'
  test "$(sed -n '2451p' sys/fs/unix.rs)" = '            let result: io::Result<()> = try {'
  test "$(sed -n '2471p' sys/fs/unix.rs)" = '        }'
  sed -n '2399,2403p' sys/fs/unix.rs | sed 's/ent.entry.d_type/ent.dtype/;s/libc:://g' > "$out/remove_kind.rs"
  sed -n '2407,2413p' sys/fs/unix.rs | sed 's/if let Err(err) = result/if matches!(result, Err(err) /;s/ *\&\& matches!(err.raw_os_error(), Some(libc::ENOENT))/if *err == ENOENT)/' > "$out/remove_enoent.rs"
  sed -n '34,38p' sys/helpers/mod.rs | sed 's/err.kind() == crate::io::ErrorKind::NotFound/err == ENOENT/' > "$out/ignore_notfound.rs"
  sed -n '2452,2466p' sys/fs/unix.rs | sed -e '/^ *\/\//d' \
    -e 's/remove_dir_all_recursive(Some(fd), \&child.name)?;/io.recurse(fd,\&child.name,depth)/' \
    -e 's/cvt(unsafe { unlinkat(fd, child.name.as_ptr(), \([0-9]*\)) })?;/io.unlinkat(fd,\&child.name,\1)/' > "$out/remove_dispatch.rs"
  sed -n '2468,2470p' sys/fs/unix.rs | sed \
    '/return result;/i\                let prior=verus_exec_expr!(Ghost(*io));\n                let _=retire(dir,io,live,root,false);\n                proof! {retain_prefix(old(io),\&prior@,io);}' > "$out/remove_stop.rs"
  {
    echo '{'
    sed -n '2474,2477p' sys/fs/unix.rs | sed 's/ignore_notfound(cvt(unsafe {/ignore_notfound(/;s/unlinkat(/io.unlinkat(/;s/libc:://g;s/path.as_ptr()/path/;s/}))?/)?/'
    echo '}'
  } > "$out/remove_final.rs"
  for error in ELOOP ENOTDIR; do
    sed -n "s/^pub const $error: u32 = \([0-9]*\);$/\1/p" "$abi/errno.rs" > "$out/$error.rs"
  done
  test "$(sed -n '758p' sys/fs/unix.rs)" = '        self.is(libc::S_IFLNK)'
  sed -n '2484,2489p' sys/fs/unix.rs | sed '1i{' | sed '$a}' | sed \
    's/lstat(p)/observed/;s/attr.file_type().is_symlink()/attr.mode \& 0o170000 == S_IFLNK/;s/super::unlink(p)/io.unlink(p)/;s/remove_dir_all_recursive(None, \&p)/walk(dir,io,None,p,depth)/' > "$out/remove_root.rs"
  # Run the initial status on the native actor before admitting a named scope.
  {
    echo '{'
    sed -n '2484,2489s/^ *let attr = lstat(p)?;$/    let attr = status::lstat(io,target,p)?;\n    Ok(attr)/p' sys/fs/unix.rs
    echo '}'
  } > "$out/remove_root_probe.rs"
  test "$(wc -l < "$out/remove_root_probe.rs")" = 4
  sed -n '2356,2360p' sys/fs/unix.rs | sed 's/openat(/kernel.openat_retry(native,/;s/libc::AT_/AT_/;s/p.as_ptr()/p/;s/libc::O_/OFlags::/g' > "$out/remove_open.rs"
  # The owned descriptor's raw number is borrowed by fdopendir. Only a
  # successful adoption transfers ownership and exposes that same child base.
  test "$(sed -n '2366p' sys/fs/unix.rs)" = '        let ptr = unsafe { fdopendir(dir_fd.as_raw_fd()) };'
  test "$(sed -n '2367p' sys/fs/unix.rs)" = '        if ptr.is_null() {'
  test "$(sed -n '2368p' sys/fs/unix.rs)" = '            return Err(io::Error::last_os_error());'
  test "$(sed -n '2372p' sys/fs/unix.rs)" = '        let new_parent_fd = dir_fd.into_raw_fd();'
  test "$(sed -n '2375p' sys/fs/unix.rs)" = '        let dummy_root = PathBuf::new();'
  test "$(sed -n '2376p' sys/fs/unix.rs)" = '        let inner = InnerReadDir { dirp, root: dummy_root };'
  test "$(sed -n '2377p' sys/fs/unix.rs)" = '        Ok((ReadDir::new(inner), new_parent_fd))'
  test "$(sed -n '2435p' sys/fs/unix.rs)" = '        let (dir, fd) = fdreaddir(fd)?;'
  {
    echo '{'
    echo 'let start=verus_exec_expr!(Ghost(*io));'
    echo 'let root=verus_exec_expr!(Ghost(tree::root(&io.kernel)));'
    echo 'proof! {io.binding_view();io.returning();if parent_fd is None {io.permitted_root(path@);}}'
    sed -n '2418,2432p' sys/fs/unix.rs | sed -e '/^ *\/\//d' \
      -e 's/openat_nofollow_dironly(parent_fd, \&path)/{ let reply=probe(dir,\&mut io.kernel,io.target,parent_fd,path); proof! {Recursive::same_storage(\&start@,io);io.binding_view(); if reply is Err {Recursive::permit_retained(\&start@,io,parent_fd,path@);} } reply }/' \
      -e 's/matches!(err.raw_os_error(), Some(libc::ENOTDIR | libc::ELOOP))/matches!(err, ENOTDIR | ELOOP)/' \
      -e 's/cvt(unsafe { unlinkat(parent_fd, path.as_ptr(), 0) }).map(drop)/{ let before=verus_exec_expr!(Ghost(*io)); let reply=io.unlinkat(parent_fd,path,0); proof! {retain_prefix(\&start@,\&before@,io);before@.storage_view();io.storage_view();} reply }/'
    cat <<'BODY'
        let opened=verus_exec_expr!(Ghost(*io));
        proof! {
            io.returning();
            assert(!start@.kernel.slots().contains_key(fd as u32));
            assert(opened@.kernel.slots().remove(fd as u32) =~= start@.kernel.slots());
        }
        let admission=adopt(dir,&mut io.kernel,io.target,fd);
        proof! {Recursive::same_storage(&opened@,io);retain_prefix(&start@,&opened@,io);io.binding_view();}
        let (bound,table)=LiveDirectory::admit(parent_fd,verus_exec_expr!(Ghost(path@)),root,
            verus_exec_expr!(Ghost(start@.kernel.frame().entries)),verus_exec_expr!(Ghost(start@.bindings())),
            verus_exec_expr!(Ghost(opened@.bindings())),Ok(fd),admission);
        proof! {
            native_directory::project_close(opened@.kernel.slots(),fd);
            if admission is Ok {
                assert(table@ == opened@.bindings());
            } else {
                assert(!start@.bindings().contains_key(fd));
                assert(opened@.bindings().remove(fd) =~= start@.bindings());
            }
            assert(io.bindings()==table@);
        }
        let live=bound?;
        proof! {
            assert(native_dirstream::addressed(start@.bindings(),parent_fd,path@,root@)==Some(live.entry@));
            assert(native_dirstream::addressed(io.bindings(),parent_fd,path@,root@)==Some(live.entry@));
            assert(tree::storage_frame(&start@.kernel,&io.kernel));
            io.opened_in_scope(&start@,live);
            Recursive::permit_retained(&start@,io,parent_fd,path@);
            Recursive::keep_level(&start@,io,parent_fd,path@,depth@);
        }
        let before=verus_exec_expr!(Ghost(*io));
        let key=verus_exec_expr!(Ghost(dir.cursor.unwrap().handle()));
        let r=directory(dir,io,live,parent_fd,path,depth,root);
        proof! {
            retain_prefix(&start@,&before@,io);
            assert(before@.kernel.allocations().remove(key@) =~= start@.kernel.allocations());
        }
        r
  BODY
    echo '}'
  } > "$out/remove_walk.rs"
  test "$(sed -n '904p' sys/fs/unix.rs)" = '                let name_bytes = name.to_bytes();'
  test "$(sed -n '905p' sys/fs/unix.rs)" = '                if name_bytes == b"." || name_bytes == b".." {'
  test "$(sed -n '906p' sys/fs/unix.rs)" = '                    continue;'
  body '^    fn opened_identity[(]' '^    }$' | sed \
    's/file.metadata()/descriptor_status(kernel,target,file)/' > "$out/release_fstat.rs"
  {
    echo '{'
    body '^fn path_identity[(]' '^}$' | sed 's/fs::symlink_metadata(path)/info/;s/e.kind() == io::ErrorKind::NotFound/e == ENOENT/'
    echo '}'
  } > "$out/release_binding_projection.rs"
  body '^    fn path_identity[(]&mut self, _: &File[)]' '^    }$' | sed \
    's/path_identity(self.0)/release_binding(\&mut self.kernel,self.target,self.path,\&mut witness)/' > "$out/release_binding.rs"
  grep -Fx '        path_identity(&self.0)' "$local_source" | sed 's/path_identity(\&self.0)/binding(\&mut self.status,\&self.path.0)/' > "$out/acquire_binding.rs"
  body '^    fn remove[(]self, _: &File[)]' '^    }$' > "$TMPDIR/release-remove"
  test "$(tail -1 "$TMPDIR/release-remove")" = '        (self, reply)'
  sed -n 's/let reply = fs::remove_dir_all(self.0);/run_named(kernel,target,path,observed)/p' "$TMPDIR/release-remove" > "$out/release_remove.rs"
  body '^    fn retire[(]' '^    }$' | sed 's/drop(file);/close_owned(\&mut self.kernel,self.target,file)/' > "$out/retire.rs"
  body '^    fn anchor[(]' '^    }$' > "$TMPDIR/anchor"
  sed -n '1,2p' "$TMPDIR/anchor" | sed 's/let entry = //;s/self.0.as_os_str().as_bytes()/self.0.as_slice()/;s/?;$//' > "$out/public_entry.rs"
  sed -n '3,4p' "$TMPDIR/anchor" | sed '1i{' | sed '$a}' | sed 's/absolute(OsStr::from_bytes(entry))/coordinates::absolute_entry(io,entry,coordinate)/' > "$out/public_anchor.rs"
  # Public constructors and ownership entry points use the same checked drivers.
  # Only standard-library representation changes and ghost receipts are projected.
  body '^    pub fn acquire_with_marker[(]' '^    }$' > "$TMPDIR/public"
  test "$(head -1 "$TMPDIR/public")" = '        let mut location = ScratchPath(path);'
  sed -n '/let result = /,/^        );/p' "$TMPDIR/public" | sed -e 's/let result = //' \
    -e 's/\&mut location/location/;s/rustix::process::geteuid().as_raw()/effective_uid(uid)/;s/marker.as_bytes()/marker/' \
    -e '/#\[cfg(verus_keep_ghost)\]/d' -e 's/\&mut vstd::prelude::verus_exec_expr!(vstd::prelude::Ghost(None))/receipt/' -e 's/);$/)/' > "$out/public_request.rs"
  sed -n '/match result/,$p' "$TMPDIR/public" | sed 's/location\.0/location.export()/g' > "$out/public_pack.rs"
  body '^    pub fn acquire[(]' '^    }$' | sed 's/Self::acquire_with_marker(path, "/Self::acquire_with_marker(location,uid,receipt,observed,b"/' > "$out/public_default.rs"
  body '^    pub fn path[(]' '^    }$' > "$out/public_path.rs"
  body '^    pub const fn lease[(]' '^    }$' > "$out/public_lease.rs"
  {
    echo '{'
    body '^    pub fn release[(]mut self[)]' '^    }$' | sed \
      -e 's/(_, report) = cleanup::release_owned(ScratchLease(\&self.path), \&mut self.lease)/(next, report) = cleanup::release_owned(io, \&mut self.lease)/' \
      -e 's/report.unwrap_or_else/(next, report.unwrap_or_else/;s/io::Error::other("missing scratch lease")/missing()/;s/^        })$/        }))/'
    echo '}'
  } > "$out/public_release.rs"
  {
    echo '{'
    body '^    fn drop[(]' '^    }$' | sed \
      -e 's/(_, report) = cleanup::release_owned(ScratchLease(\&self.path), \&mut self.lease)/(next, report) = cleanup::release_owned(io, lease)/' \
      -e 's/let _ = writeln!(/let _ = sink.line(/;s/io::stderr().lock(),//;s/quoted_path(\&self.path)/path,error/'
    echo '(next, report)'
    echo '}'
  } > "$out/public_drop.rs"
  body '^    fn source[(]' '^    }$' > "$out/public_source.rs"
  {
    echo '{'
    body '^    fn fmt[(]' '^    }$' | sed -e 's/write!(f, /f.prefix(/;s/quoted_path(\&self.path)/\&self.path/;s/std::fmt::Display::fmt(error, f)/f.os(error)/'
    echo '}'
  } > "$out/public_fmt.rs"
  test "$(sed -n '516p' ${staticRustLibSrc}/core/src/str/mod.rs)" = '        unsafe { mem::transmute(self) }'
  cd ${vendor}/rustix-1.1.6
  grep -Fqx '    backend::ugid::syscalls::geteuid()' src/process/id.rs
  grep -Fqx '        let uid = ret_usize_infallible(syscall_readonly!(__NR_geteuid)) as c::uid_t;' src/backend/linux_raw/ugid/syscalls.rs
  test "$(sed -n '35p' src/backend/linux_raw/ugid/syscalls.rs)" = '    #[cfg(not(any(target_arch = "arm", target_arch = "sparc", target_arch = "x86")))]'
  test "$(sed -n '38p' src/backend/linux_raw/ugid/syscalls.rs)" = '        Uid::from_raw(uid)'
  test "$(sed -n '33p' src/ugid.rs)" = '        Self(raw)'
  test "$(sed -n '47p' src/ugid.rs)" = '        self.0'
  test "$(sed -n '962p' src/backend/linux_raw/conv.rs)" = '        decode_usize_infallible(raw)'
  test "$(sed -n '257p' src/backend/linux_raw/io/errno.rs)" = '    raw.decode_usize()'
  test "$(sed -n '117p' src/backend/linux_raw/reg.rs)" = '        self.raw as usize'
  for item in 'aarch64 175' 'x86_64 107'; do
    read -r arch code <<< "$item"
    grep -Fxq "pub const __NR_geteuid: u32 = $code;" "${vendor}/linux-raw-sys-0.12.1/src/$arch/general.rs"
  done
  sed -n 's/^pub const __NR_geteuid: u32 = \([0-9]*\);$/\1u32/p' "$abi/general.rs" > "$out/geteuid_opcode.rs"
  {
    echo '{'
    sed -n '37p' src/backend/linux_raw/ugid/syscalls.rs | sed \
      's/ret_usize_infallible(syscall_readonly!(__NR_geteuid)) as c::uid_t/uid.raw_geteuid(include!(concat!(env!("RUST_SCRATCH"), "\/geteuid_opcode.rs"))) as u32/'
    echo 'uid'
    echo '}'
  } > "$out/geteuid.rs"
''
