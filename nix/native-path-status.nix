{
  runCommand,
  rustPlatform,
  staticRustLibSrc,
  muslSrc,
  gnuSrc,
  gnuConfigureFlags,
  xz,
}:
assert builtins.elem "--enable-kernel=3.10.0" gnuConfigureFlags;
runCommand "native-path-status" { } ''
  mkdir -p "$out" gnu
  tar --use-compress-program=${xz.bin}/bin/xz -xf ${gnuSrc} -C gnu --strip-components=1 --wildcards     '*/sysdeps/unix/sysv/linux/lstat64.c' '*/sysdeps/unix/sysv/linux/fstatat64.c'     '*/sysdeps/unix/sysv/linux/dirfd.c' '*/sysdeps/unix/sysv/linux/internal-stat.h' \
    '*/sysdeps/unix/sysv/linux/statx.c' '*/io/statx_generic.c'
  (
    cd gnu
    sha256sum --check <<'HASHES'
  007ed16c712fa218039d0eb5ac20c0987dde80512192140b19468cfa3cdf602f  sysdeps/unix/sysv/linux/lstat64.c
  69fbd971e9d8bf29bf5282997169d86d87794115679d35cb184b2dee18b85e8f  sysdeps/unix/sysv/linux/fstatat64.c
  2ce50bfa83d9a14bea643bbdd268794c547523bba0126ad76d0a65affe85583d  sysdeps/unix/sysv/linux/dirfd.c
  446a578cbe18f89e3ea15e316dfd3ed567270bb568b22717fed1db8b0538707b  sysdeps/unix/sysv/linux/internal-stat.h
  0afda6dd218f2660768ce1f5c3f384b64c47949a62b4f241ec5956022906c38f  sysdeps/unix/sysv/linux/statx.c
  26dc8764fe83bb43d33cbb7f9b1f82d826d1c2762c241722919ba79b63ef368b  io/statx_generic.c
  HASHES
  )
  (
    cd ${muslSrc}
    sha256sum --check <<'HASHES'
  908d60b942a0c17593702b71909e892c196f673a32d0d927cc0b965d2c073089  src/stat/lstat.c
  735486ee5c43ee405bc1d0b713d676ac66ef681572e2d93440c8125534df8fc3  src/stat/fstatat.c
  HASHES
  )
  for source in ${rustPlatform.rustLibSrc} ${staticRustLibSrc}; do
    (
      cd "$source"
      sha256sum --check <<'HASHES'
  61f4ef3a4b679a38182e76634f96e551ef0b21b06c5695f36187f557d1efc232  std/src/sys/fs/unix.rs
  beea876a1583b502268458d5ed9f967d6380f38845c4b316f38cbd07c53bfe0d  std/src/sys/fs/mod.rs
  6f8b59e7841fcd20e24809e2f182b7120e4c2edff2917877e6de2a5cf5436a73  std/src/sys/helpers/small_c_string.rs
  0f9c4e63d9f15b2486e8c0a9af89c4c2ad88fcad7c1a5127a95d8031e13ec2d3  std/src/sys/pal/unix/weak/syscall.rs
  ee47eb40a299f4897e0cc1f8d5a6d554e4fb6302f11b752d921cfcfb09c0afab  vendor/libc-0.2.189/src/unix/linux_like/linux_l4re_shared.rs
  HASHES
    )
  done

  # These LP64 builds use the normal newfstatat layout in the GNU fallback.
  grep -Fq '# define FSTATAT_USE_STATX 0' gnu/sysdeps/unix/sysv/linux/internal-stat.h
  grep -Fq 'r = INTERNAL_SYSCALL_CALL (newfstatat, fd, file, buf, flag);' gnu/sysdeps/unix/sysv/linux/fstatat64.c
  grep -Fq 'return dirp->fd;' gnu/sysdeps/unix/sysv/linux/dirfd.c
  sed -En 's/.*return __fstatat64_time64 \(([^,]+), file, buf, AT_SYMLINK_NOFOLLOW\);/legacy_at(io,target,\1,Some(path),NO_FOLLOW)/p'     gnu/sysdeps/unix/sysv/linux/lstat64.c > "$out/gnu-legacy.rs"
  sed -En 's/.*return fstatat\(([^,]+), path, buf, AT_SYMLINK_NOFOLLOW\);/legacy_at(io,target,\1,Some(path),NO_FOLLOW)/p'     ${muslSrc}/src/stat/lstat.c > "$out/musl-legacy-arm.rs"
  grep -Fq 'else if ((fd == AT_FDCWD || *path=='"'"'/'"'"') && flag==AT_SYMLINK_NOFOLLOW)' ${muslSrc}/src/stat/fstatat.c
  sed -En 's/.*ret = __syscall\(SYS_lstat, path, &kst\);/{ let raw=io.lstat_word(pinned!("x86_64-lstat"),path); decode(target,raw) }/p'     ${muslSrc}/src/stat/fstatat.c > "$out/musl-legacy-x86.rs"
  for arch in aarch64 x86_64; do
    numbers=${muslSrc}/arch/$arch/bits/syscall.h.in
    sed -En 's/^#define __NR_newfstatat[[:space:]]+([0-9]+)$/\1/p' "$numbers" > "$out/$arch-fstatat.rs"
    sed -En 's/^#define __NR_statx[[:space:]]+([0-9]+)$/\1/p' "$numbers" > "$out/$arch-statx.rs"
    test -s "$out/$arch-fstatat.rs"
    test -s "$out/$arch-statx.rs"
  done
  sed -En 's/^#define __NR_lstat[[:space:]]+([0-9]+)$/\1/p'     ${muslSrc}/arch/x86_64/bits/syscall.h.in > "$out/x86_64-lstat.rs"
  rust=${staticRustLibSrc}/std/src/sys/fs/unix.rs
  weak=${staticRustLibSrc}/std/src/sys/pal/unix/weak/syscall.rs
  grep -Fq 'if let Some(fun) = $name.get() {' "$weak"
  grep -Fq 'unsafe { libc::syscall(libc::' "$weak"
  grep -Fq 'int ret = INLINE_SYSCALL_CALL (statx, fd, path, flags, mask, buf);' gnu/sysdeps/unix/sysv/linux/statx.c
  grep -Fq 'int ret = __fstatat64 (fd, path, &st, flags & ~clear_flags);' gnu/io/statx_generic.c

  # Preserve both Rust weak-symbol cases. The GNU build used here retains
  # glibc's old-kernel fallback, which is reached only after ENOSYS.
  {
    echo '{'
    sed -n 's/^  if (ret == 0 || errno != ENOSYS)$/if !linked || word == 0 || word != -(ENOSYS as i64) {/p;
      s/^    return ret;$/match decode(target,raw) { Ok(value)=>Ok(to_status(value)), Err(e)=>Err(e) }/p;
      s/^  else$/} else {/p;
      s/^    return statx_generic (fd, path, flags, mask, buf);$/match legacy_at(io,target,base,path,flags) { Ok(value)=>Ok(emulate(value)), Err(e)=>Err(e) } }/p' \
      gnu/sysdeps/unix/sysv/linux/statx.c
    echo '}'
  } > "$out/gnu-statx-result.rs"
  {
    echo '{'
    sed -n '/pub const safe fn makedev(major:/,/^    }/p' ${staticRustLibSrc}/vendor/libc-0.2.189/src/unix/linux_like/linux_l4re_shared.rs |
      sed -e '1d;$d' -e 's/crate::dev_t/u64/g'
    echo '}'
  } > "$out/makedev.rs"
  grep -Fq 'stat.st_dev = libc::makedev(buf.stx_dev_major, buf.stx_dev_minor) as _;' "$rust"
  grep -Fq 'stat.st_nlink = buf.stx_nlink as libc::nlink_t;' "$rust"
  grep -Fq 'stat.st_mode = buf.stx_mode as libc::mode_t;' "$rust"
  grep -Fq 'stat.st_size = buf.stx_size as off64_t;' "$rust"
  grep -Fq 'stat.st_ctime_nsec = buf.stx_ctime.tv_nsec as _;' "$rust"
  grep -Fq 'stat.st_mtime_nsec = buf.stx_mtime.tv_nsec as _;' "$rust"
  cat > "$out/statx-fields.rs" <<'RUST'
  Stat{dev,ino:raw.ino,uid:raw.uid,links:raw.links as u64,mode:raw.mode as u32,size:raw.size,
      modified:(raw.modified.0,raw.modified.1 as u64),changed:(raw.changed.0,raw.changed.1 as u64)}
  RUST
  grep -Fq '.stx_nlink = st.st_nlink,' gnu/io/statx_generic.c
  grep -Fq '.stx_mode = st.st_mode,' gnu/io/statx_generic.c
  grep -Fq '.stx_dev_major = major (st.st_dev),' gnu/io/statx_generic.c
  grep -Fq '.stx_dev_minor = minor (st.st_dev),' gnu/io/statx_generic.c
  cat > "$out/emulated-fields.rs" <<'RUST'
  Stat{links:(raw.links as u32) as u64,mode:(raw.mode as u16) as u32,
      modified:(raw.modified.0,(raw.modified.1 as u32) as u64),
      changed:(raw.changed.0,(raw.changed.1 as u32) as u64),..raw}
  RUST

  # Translate only the atomic and raw-pointer operations. The surrounding
  # availability decisions and both errno branches come from std's body.
  {
    echo '{'
    awk '
      NR < 167 || NR > 202 {next}
      NR == 169 {
        print "proof! { assert(io.status_history().skip(initial.len() as int) =~= seq![Observation::CacheLoad(statx_availability)]); }"
      }
      NR == 175 {
        print "proof! { let tail=seq![Observation::CacheLoad(second)]; assert(io.status_history() =~= initial+seq![Observation::CacheLoad(statx_availability)]+query@+tail); conclude(initial,io.status_history(),target.abi(),linkage,base,path@,statx_availability,query@,tail,answer,Some(answer)); }"
      }
      NR == 194 || NR == 197 {
        stored=(NR == 194 ? "Cache::Present" : "Cache::Unavailable");
        selected=(NR == 194 ? "Some(answer)" : "None");
        print "proof! { let tail=seq![Observation::CacheLoad(second)]+receipt@+seq![Observation::CacheStore(" stored ")]; assert(io.status_history() =~= initial+seq![Observation::CacheLoad(statx_availability)]+query@+tail); assert(decision(tail,target.abi(),linkage,statx_availability,answer," selected ")); conclude(initial,io.status_history(),target.abi(),linkage,base,path@,statx_availability,query@,tail,answer," selected "); }"
      }
      {print}
    ' "$rust" | sed -e '/^[[:space:]]*\/\//d' -e '/let mut buf:/d' \
        -e 's/STATX_STATE::/Cache::/g;s/ as u8//g' \
        -e 's/STATX_SAVED_STATE.load(Ordering::Relaxed)/io.cache_load()/g' \
        -e 's/STATX_SAVED_STATE.store(\([^,]*\), Ordering::Relaxed)/io.cache_store(\1)/g' \
        -e 's/statx_availability == Cache::Unavailable/matches!(statx_availability,Cache::Unavailable)/' \
        -e 's/if let Err(err) = cvt(statx(fd, path, flags, mask, \&mut buf)) {/let (answer,query) = native_statx(io,target,base,Some(path),NO_FOLLOW); if let Err(err)=answer {/' \
        -e 's/if io.cache_load() == Cache::Present {/let second=io.cache_load(); if matches!(second,Cache::Present) {/' \
        -e 's/let err2 = cvt(statx(0, ptr::null(), 0, libc::STATX_BASIC_STATS | libc::STATX_BTIME, ptr::null_mut()))/let (probe,receipt) = native_statx(io,target,0,None,0); let err2 = probe/' \
        -e 's/.and_then(|e| e.raw_os_error());/;/' \
        -e 's/if err2 == Some(libc::EFAULT)/if matches!(err2,Some(EFAULT))/' \
        -e 's/statx_availability == Cache::Unknown/matches!(statx_availability,Cache::Unknown)/'
    cat <<'RUST'
      proof! {
          let tail=if statx_availability is Unknown {seq![Observation::CacheStore(Cache::Present)]} else {Seq::empty()};
          assert(io.status_history() =~= initial+seq![Observation::CacheLoad(statx_availability)]+query@+tail);
          conclude(initial,io.status_history(),target.abi(),linkage,base,path@,statx_availability,query@,tail,answer,Some(answer));
      }
  RUST
    echo 'Some(answer)'
    echo '}'
  } > "$out/rust-try-statx.rs"
  test "$(sed -n '1010p' "$rust")" = '        self.dir.root.join(self.file_name_os_str())'
  echo 'crate::native_reservation::join(root,name)' > "$out/joined-entry-path.rs"
  test "$(sed -n '1029p' "$rust")" = '        let fd = cvt(unsafe { dirfd(self.dir.dirp.0) })?;'
  test "$(sed -n '1044p' "$rust")" = '        cvt(unsafe { fstatat64(fd, name, &mut stat, libc::AT_SYMLINK_NOFOLLOW) })?;'
  cat > "$out/gnu-entry.rs" <<'RUST'
  { let fd=io.dirfd_field(handle); status(io,target,Some(fd),name) }
  RUST
  test "$(sed -n '1060p' "$rust")" = '        run_path_with_cstr(&self.path(), &lstat)'
  cat > "$out/musl-entry.rs" <<'RUST'
  { let path=joined(root,name); lstat(io,target,path.as_slice()) }
  RUST
  for file in "$out/"*.rs; do test -s "$file"; done
''
