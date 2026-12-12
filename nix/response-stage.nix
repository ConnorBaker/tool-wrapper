{
  runCommand,
  rustPlatform,
  staticRustLibSrc,
  stdenv,
  vendor,
}:
runCommand "native-response-stage-branches" { } ''
  local=${../src/files.rs}
  awk '/^impl staged::Duplicate for LinuxDescriptors \{/,/^}/' "$local" > dup
  awk '/^impl staged::Storage<&CStr> for LinuxDescriptors \{/,/^}/' "$local" > storage
  awk '/^    pub\(crate\) fn stage_encoded\(/,/^    }/' "$local" > entry
  awk '/^pub\(super\) fn accepted_image\(/,/^}/' ${../src/files/staged.rs} > acceptance
  awk '/^pub fn anonymous_file\(/,/^}/' "$local" > anonymous_file
  awk '/^    pub fn reserve\(/,/^    }/' "$local" > reserve
  awk '/^    pub fn stage_rewrite\(/,/^    }/' "$local" > stage_rewrite
  awk '/^    pub fn stage\(/,/^    }/' "$local" > stage
  awk '/^pub fn descriptor_path\(/,/^}/' "$local" > descriptor_path
  awk '/^impl.*ReadError/,/^}/' ${../src/files/read_error.rs} > read_error
  awk '/^impl.*RewriteError/,/^}/' ${../src/files/inputs.rs} > rewrite_error
  awk '/^impl.*StoreError/,/^}/' ${../src/files/staged.rs} > store_error
  sha256sum --check --strict <<'HASHES'
  6fa0fa9a2cf3ee23205d576079094aea9466d27aaeac66d77d3f121e42d77f4c  dup
  423c0d14cc2b9d140618ab5ed4d24e7db9683be6442ca52821c35abe7ae4d9a6  storage
  465f5097d601742e0c89b8035e885c4ceff8eec775b4b29fab2c8f04dc2e06c2  entry
  c01440ad7bab4b57c3d0ae35c0a0eb1e027693ed737b17dbd5aba57b220fa89b  acceptance
  36247be208eccfaa0b34b5983aa1026d5c8f467a845004acc5a841dd0f678d63  anonymous_file
  39f5682619ab8ea0f97ae0c45e4b9a001d931bacef605e2db7d3c57a031ce283  reserve
  c5274979667b674f836a051b7deeef6611bde377824a3e8b3891ab7f76843521  stage_rewrite
  57f2bce615f1ff3c660f20a9dc75766918262afe0eebaa61518e72ede7c28ba2  stage
  3b25af303656f09b6dcc4cacde1e2aa5f01fb83fc5e58ba3d9ad73df3023efb7  descriptor_path
  68e426558007aff11d3cbfd180d0a2ce3c9e0756978e2c98465ccc577f5634ab  rewrite_error
  9285323afda0b0fd87b5771e8550c4110dfd079b52830d2fa7e65a97e279558d  store_error
  7d625680f3bd77a17f35af14d067b919297ac46066c3e4d4c15f2f43512c4a97  read_error
  HASHES
  mkdir -p "$out"
  # Project the native error boundaries, preserving each kind, message and cause.
  for pair in read-kind store-{source,fmt} {read,rewrite}-{source,fmt,into_io_error}; do
    sed -nE "/^    (pub )?fn ''${pair#*-}[(]/,/^    }$/p" "''${pair%-*}_error" |
      sed -e '1c\{' -e 's/|e| e as _/borrowed/' -e 's/read\.fmt(f)/read.fmt::<U,W>(f,call)/' \
        -e 's/std::io::ErrorKind::/Category::/g' -e 's/std::io::Error::new/E::new_read/' \
        -e 's/f.write_str("/f.bytes(b"/' -e 's/self\.source\.fmt(f)/f.error(\&self.source, call)/' \
        -e 's/e\.fmt(f)/f.error(e, call)/' > "$out/$pair.rs"
    test -s "$out/$pair.rs"
  done
  {
    echo '{'
    sed -n '3,6p' storage | sed \
      -e 's/Ok(File::from(rustix::fs::memfd_create(/Ok(self.make(/' \
      -e 's/MemfdFlags::CLOEXEC/MFD_CLOEXEC/' -e 's/)?))/)?)/'
    echo '}'
  } > "$out/create.rs"
  sed -n '6p' dup | sed -e 's/fcntl_dupfd_cloexec(/duplicate(io, /' -e 's/libc::STDERR_FILENO/STDERR_FILENO/' \
    -e 's/?.into()/ ?/' > "$out/dup.rs"
  sed -n '10p' storage | sed 's/file.write_all_at(/fill_file(file, /' > "$out/write.rs"
  sed -n '14p' storage | sed 's/drop(file);/self.close_owned(file)/' > "$out/release.rs"
  # Retain the actual boundary between the last grammar call and the
  # public stage operation, even on refusal.
  {
    echo 'verus_exec_expr!({'
    echo 'let mut calls = Ghost(Seq::empty());'
    sed -n '8s/words, accepts, encode)/words, accepts, encode, \&mut calls)/p' entry
    echo 'inputs.after_image(storage,syntax,files,prior,Ghost(calls@.len()),&image);'
    echo '*ready = Ghost(storage.0);'
    sed -n '9,12p' entry | sed -e 's/self.stage(/stage(files,storage,/' \
      -e 's/map_err(staged::StageError::Store)/map_err(|e: staged::StoreError<Os<K>>| -> (r: StageError<Os<K>>) ensures r == StageError::Store(e), { staged::StageError::Store(e) })/'
    echo '})'
  } > "$out/entry.rs"

  # Bind the public methods to the same descriptor and ownership protocols.
  # CStr and Unix paths are interpreted by their byte views.
  sed -n '2s/\&mut LinuxDescriptors/storage/p' anonymous_file > "$out/public_anonymous.rs"
  sed -n 's/\&mut LinuxDescriptors, \&mut self.0/storage, \&mut files.0/p' reserve > "$out/public_reserve.rs"
  # Use the same public read and store projections as direct callers. The
  # returned state of the reader owns the descriptor history at callback entry.
  {
    echo 'verus_exec_expr!({'
    sed -n '/^        let mut remaining =/,$p' stage_rewrite | sed \
      -e '$d' -e 's/read_regular(path/read_regular(reader, path/' \
      -e '/let input = read_regular/a\        seen = Ghost(*reader); reader.swap_actor(\&mut storage.0);' \
      -e 's/drop(rewrite);/storage.0.discard(files, rewrite);/' \
      -e 's/rewrite(\&bytes)/invoke(storage, files, rewrite, \&bytes, \&mut ready)/' \
      -e 's/self.stage(name/stage(files, storage, name/'
    echo '})'
  } > "$out/public_rewrite.rs"
  sed -n 's/\&mut LinuxDescriptors, \&mut self.0/storage, \&mut files.0/p' stage > "$out/public_stage.rs"
  sed -n '2p' descriptor_path |
    sed -e 's/String::from_utf8(/ascii_string::<U>(/' -e 's/staged::slot_path(/ascii_slot_path(/' \
      -e 's/file.as_raw_fd().unsigned_abs()/unsigned_abs(raw)/' > "$out/public_descriptor.rs"
  grep -Fxq '        .unwrap_or_else(|_| unreachable!("the procfs prefix and decimal digits are ASCII"))' descriptor_path
  grep -Fxq 'pub type InputFiles = staged::Owners<Arc<File>>;' "$local"
  for part in anonymous reserve rewrite descriptor stage; do
    test -s "$out/public_$part.rs"
  done

  # Preserve the production descriptor flag selection. The lower branch
  # fixes the Rustix request registers and uses the shared void decoder.
  {
    echo '{'
    sed -n '/^impl inheritance::DescriptorFlags for LinuxDescriptors/,/^}/p' "$local" |
      sed -n '/^    fn set(/,/^    }/p' | sed '1d;$d;s/fcntl_setfd(file, flags)/self.set_fd(file, flags)/'
    echo '}'
  } > "$out/set-fd.rs"

  cd ${vendor}/rustix-1.1.6/src
  sha256sum --check --strict <<'HASHES'
  b83a5ce6476a226c2098774020481d0dc0ec5c52be09d9a58a877437592e8928  fs/memfd_create.rs
  99fa698c6a6c68ecece7e7d14e0a65e1b6e17d360f028e14f8800d42a355b22c  io/fcntl.rs
  0fc8f16a123444562f93659c30a61196483e2808f88efae86c90e7a7c8a27c93  backend/linux_raw/fs/syscalls.rs
  872548d81710cd5d27e4ddeaad91bca73b473bdead95738641388946db689693  backend/linux_raw/io/syscalls.rs
  1bd94a915370530ef5883c16b984680c7dacb0100a660408716f4b86d0f5ea79  backend/linux_raw/conv.rs
  556a8b7df8c1de133871b61afa8db60298ab9b0164c4efebac1cc9f4834f21d9  backend/linux_raw/io/errno.rs
  3e321750d91d77c835abd09b06b5851ebf3134d3affb3cce306e38329871bec4  backend/linux_raw/reg.rs
  550d4fbe0038b4a5deeaf11d36fe65f3a6529ff0b7f458166bc00d5344b92298  backend/linux_raw/fs/types.rs
  f08b224f483815ecd843d9aec9b0b4d5682409adee2c8e728ebbb874b71204a2  backend/linux_raw/io/types.rs
  bafbc54acc499e0d0602eb4c15bc4f781f402443742f4346355c8a160df6fc2d  path/arg.rs
  d014b6a4a4d92cda1e75873a074226101b58bccb4b787985ab00517a3dd9b926  io/errno.rs
  HASHES
  test "$(sed -n '21p' fs/memfd_create.rs)" = '    name.into_with_c_str(|name| backend::fs::syscalls::memfd_create(name, flags))'
  test "$(sed -n '487p' path/arg.rs)" = '        f(self)'
  test "$(sed -n '106p' io/fcntl.rs)" = '    backend::io::syscalls::fcntl_dupfd_cloexec(fd.as_fd(), min)'
  test "$(sed -n '440p' backend/linux_raw/fs/types.rs)" = '        const CLOEXEC = linux_raw_sys::general::MFD_CLOEXEC;'
  test "$(sed -n '61p' io/errno.rs)" = '        Self::from_raw_os_error(err.raw_os_error() as _)'
  test "$(sed -n '123p' backend/linux_raw/reg.rs)" = '        let raw_fd = bits as RawFd;'
  test "$(sed -n '188p' backend/linux_raw/reg.rs)" = '        (self.raw as isize) < 0'
  {
    echo '{'
    sed -n '185p;195,198p' backend/linux_raw/io/errno.rs | sed \
      -e 's/raw.is_negative()/raw < 0/' -e 's/Errno(raw.decode_error_code())/Error::Os(errno(error_bits(raw)))/' \
      -e 's/raw.decode_raw_fd()/raw as i32/'
    echo '}'
  } > "$out/decode_fd.rs"
  {
    echo '{'
    sed -n '1013,1014p' backend/linux_raw/conv.rs | sed \
      -e 's/try_decode_raw_fd(raw)/decode(raw.number)/' \
      -e 's/crate::backend::fd::OwnedFd::from_raw_fd(raw_fd)/adopt(raw,raw_fd)/'
    echo '}'
  } > "$out/owned.rs"
  sed -n '1505s/unsafe { ret_owned_fd(syscall_readonly!(\(.*\))) }/owned(self.0.memfd(\1))/p' backend/linux_raw/fs/syscalls.rs \
    | sed 's/__NR_memfd_create/MEMFD/' > "$out/memfd.rs"
  {
    echo 'owned(fcntl(io,'
    sed -n '370,373p' backend/linux_raw/io/syscalls.rs | sed \
      -e 's/__NR_fcntl/FCNTL/' -e 's/c_uint(F_DUPFD_CLOEXEC)/F_DUPFD_CLOEXEC/' -e 's/raw_fd(min)/min/'
    echo '))'
  } > "$out/fcntl.rs"
  test "$(sed -n '69p' io/fcntl.rs)" = '    backend::io::syscalls::fcntl_setfd(fd.as_fd(), flags)'
  test "$(sed -n '13p' backend/linux_raw/io/types.rs | xargs)" = 'const CLOEXEC = linux_raw_sys::general::FD_CLOEXEC;'
  sed -n '352s/ret(syscall_readonly!(__NR_fcntl, fd, c_uint(F_SETFD), flags))/native_forward::decode(self.0.setfd(FCNTL, fd, F_SETFD, flags))/p' \
    backend/linux_raw/io/syscalls.rs > "$out/set-fd-call.rs"
  test -s "$out/set-fd-call.rs"
  abi=${vendor}/linux-raw-sys-0.12.1/src/${stdenv.hostPlatform.parsed.cpu.name}/general.rs
  for flag in MFD_CLOEXEC F_DUPFD_CLOEXEC F_SETFD FD_CLOEXEC __NR_memfd_create __NR_fcntl; do
    sed -n "s/^pub const $flag: u32 = \([0-9]*\);$/\1/p" "$abi" > "$out/$flag.rs"
    test -s "$out/$flag.rs"
  done

  cat > "$TMPDIR/descriptor_std" <<'HASHES'
  3e9e19850a540af6378741210bdf62ef06946b1d0ba6ab34b1bb68330505bb72  alloc/src/string.rs
  f61c893fce373f4234a7a304ec1314984857189040431ff9a415b6a55b9fe8dc  core/src/io/error.rs
  8f169b9da7f4226497e894409a0535a907a0f0f9660c916fb6b7732cd450345f  core/src/slice/iter.rs
  8db181ab6087b436dcc4c350efc7283ecc4912e34ca20d8bf7460fca5084c26c  core/src/slice/iter/macros.rs
  9897722bd21cac0492f63968a0cd7e453403f7e625e668149b88a6abcc135062  core/src/num/int_macros.rs
  9e9ec27df0d0a27257d09c7590a523a87c013d735708b81914fc5ca026064baf  std/src/os/fd/raw.rs
  7ae90a0b33ebe207a7025ea0637ea4b9be1ac15631079bb2ef1079a9c3d0142d  std/src/sys/fd/unix.rs
  5db4bdbca5facd9f5df12a17709ca0e7df82acd462bf6e117106752f559f84b3  std/src/os/unix/ffi/os_str.rs
  61f4ef3a4b679a38182e76634f96e551ef0b21b06c5695f36187f557d1efc232  std/src/sys/fs/unix.rs
  HASHES
  for source in ${rustPlatform.rustLibSrc} ${staticRustLibSrc}; do
    (cd "$source" && sha256sum --check --strict) < "$TMPDIR/descriptor_std"
  done
  cd ${rustPlatform.rustLibSrc}
  # FileExt::write_all_at returns this standard constant on a zero write.
  sed -n '126s/.*const_error!(ErrorKind::\(.*\), "\(.*\)");/(Category::\1,b"\2".view())/p' \
    core/src/io/error.rs > "$out/write-zero.rs"
  # Slice position on a fresh Iter (iter.rs:140). Its len() uses len!(self)
  # (macros.rs:142). Log each predicate call by the consumed prefix and
  # discharge core's unsafe optimizer hint as a proof obligation.
  {
    echo 'verus_exec_expr!({'
    sed -n '376,387p' core/src/slice/iter/macros.rs | sed \
      -e 's/len!(self)/iter.len()/' -e 's/self.next()/iter.next()/' \
      -e '/while let Some(x)/s/ {$/ invariant scanning(words,predicate,i as int,iter.remaining(),calls@), decreases iter.remaining().len(), {/' \
      -e 's/predicate(x)/{ let hit = &; proof { *calls = Ghost(calls@.push((n - iter.remaining().len() - 1,hit))); } hit }/g' \
      -e 's/unsafe { assert_unchecked(i < n) };/assert(i < n);/'
    echo '})'
  } > "$out/position.rs"
  grep -Fxq '        self.as_inner().as_raw_fd()' std/src/os/fd/raw.rs
  grep -Fxq '        self.0.as_raw_fd()' std/src/sys/fs/unix.rs
  # Within the ASCII restriction UTF-8 validation succeeds and String retains its bytes.
  sed -n '570,573p' alloc/src/string.rs | sed \
    -e 's/str::from_utf8(\&vec)/U::validate(\&vec)/' \
    -e 's/Ok(..) => Ok(String { vec })/Ok(()) => Ok(vec)/' \
    -e 's/Err(e) => Err(FromUtf8Error { bytes: vec, error: e })/Err(e) => Err(e)/' > "$out/ascii_string.rs"
  sed -n '2486,2490p' core/src/num/int_macros.rs | sed -e 's/self.is_negative()/raw < 0/' -e 's/self.wrapping_neg()/unreachable!()/' -e 's/self/raw/g' > "$out/wrapping_abs.rs"
  sed -n '2510s/self.wrapping_abs() as \$UnsignedT/wrapping_abs(raw) as u32/p' core/src/num/int_macros.rs > "$out/unsigned_abs.rs"
  cd std/src
  sha256sum --check --strict <<'HASHES'
  baea17171eb861778e6b00c6998a16682449c9122f403401a39e1a6d1f6cfedc  os/fd/owned.rs
  038fb0ad99eb2d21744410aa3fc9a6b99a4251fe0b978433f05dc0cd7cdde055  os/unix/fs.rs
  61f4ef3a4b679a38182e76634f96e551ef0b21b06c5695f36187f557d1efc232  sys/fs/unix.rs
  HASHES
  test "$(sed -n '372p' os/unix/fs.rs)" = '        self.as_inner().write_at(buf, offset)'
  test "$(sed -n '1512p' sys/fs/unix.rs)" = '        self.0.write_at(buf, offset)'
  sed -n '220s/let _ = libc::close(self.fd.as_inner());/{ self.0.close(file); }/p' os/fd/owned.rs > "$out/close.rs"
''
