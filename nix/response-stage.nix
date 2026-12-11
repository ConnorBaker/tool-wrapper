{
  runCommand,
  rustPlatform,
  stdenv,
  vendor,
}:
runCommand "native-response-stage-branches" { } ''
  local=${../src/files.rs}
  awk '/^impl staged::Duplicate for LinuxDescriptors \{/,/^}/' "$local" > dup
  awk '/^impl staged::Storage<&CStr> for LinuxDescriptors \{/,/^}/' "$local" > storage
  awk '/^    pub\(crate\) fn stage_encoded\(/,/^    }/' "$local" > entry
  sha256sum --check <<'HASHES'
  155a11f926e248e4978ad27ddb0709cbade6bd27153895754288c98c0201a02c  dup
  6b8ad3ec95e0ddf9622d62907036d43cc41da809a2da16dc570df927b30b3053  storage
  c56a29d855b150a2b4d1fa4a75f41db690767ead009e290c2dcde74fee37350b  entry
  HASHES
  mkdir -p "$out"
  {
    echo '{'
    sed -n '3,6p' storage | sed \
      -e 's/Ok(File::from(rustix::fs::memfd_create(/Ok(self.make(/' \
      -e 's/MemfdFlags::CLOEXEC/MFD_CLOEXEC/' -e 's/)?))/)?)/'
    echo '}'
  } > "$out/create.rs"
  sed -n '6p' dup | sed -e 's/fcntl_dupfd_cloexec(/self.duplicate(/' -e 's/libc::STDERR_FILENO/STDERR_FILENO/' \
    -e 's/?.into()/ ?/' > "$out/dup.rs"
  sed -n '10p' storage | sed 's/file.write_all_at(/fill_file(file, /' > "$out/write.rs"
  sed -n '14p' storage | sed 's/drop(file);/self.close_owned(file)/' > "$out/release.rs"
  sed -n '8p' entry | sed 's/\&mut LinuxDescriptors, self/io, files/' > "$out/entry.rs"

  cd ${vendor}/rustix-1.1.6/src
  sha256sum --check <<'HASHES'
  b83a5ce6476a226c2098774020481d0dc0ec5c52be09d9a58a877437592e8928  fs/memfd_create.rs
  99fa698c6a6c68ecece7e7d14e0a65e1b6e17d360f028e14f8800d42a355b22c  io/fcntl.rs
  0fc8f16a123444562f93659c30a61196483e2808f88efae86c90e7a7c8a27c93  backend/linux_raw/fs/syscalls.rs
  872548d81710cd5d27e4ddeaad91bca73b473bdead95738641388946db689693  backend/linux_raw/io/syscalls.rs
  1bd94a915370530ef5883c16b984680c7dacb0100a660408716f4b86d0f5ea79  backend/linux_raw/conv.rs
  556a8b7df8c1de133871b61afa8db60298ab9b0164c4efebac1cc9f4834f21d9  backend/linux_raw/io/errno.rs
  3e321750d91d77c835abd09b06b5851ebf3134d3affb3cce306e38329871bec4  backend/linux_raw/reg.rs
  550d4fbe0038b4a5deeaf11d36fe65f3a6529ff0b7f458166bc00d5344b92298  backend/linux_raw/fs/types.rs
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
    echo 'owned(self.0.fcntl('
    sed -n '370,373p' backend/linux_raw/io/syscalls.rs | sed \
      -e 's/__NR_fcntl/FCNTL/' -e 's/c_uint(F_DUPFD_CLOEXEC)/F_DUPFD_CLOEXEC/' -e 's/raw_fd(min)/min/'
    echo '))'
  } > "$out/fcntl.rs"
  abi=${vendor}/linux-raw-sys-0.12.1/src/${stdenv.hostPlatform.parsed.cpu.name}/general.rs
  for flag in MFD_CLOEXEC F_DUPFD_CLOEXEC __NR_memfd_create __NR_fcntl; do
    sed -n "s/^pub const $flag: u32 = \([0-9]*\);$/\1/p" "$abi" > "$out/$flag.rs"
    test -s "$out/$flag.rs"
  done

  cd ${rustPlatform.rustLibSrc}/std/src
  sha256sum --check <<'HASHES'
  baea17171eb861778e6b00c6998a16682449c9122f403401a39e1a6d1f6cfedc  os/fd/owned.rs
  038fb0ad99eb2d21744410aa3fc9a6b99a4251fe0b978433f05dc0cd7cdde055  os/unix/fs.rs
  61f4ef3a4b679a38182e76634f96e551ef0b21b06c5695f36187f557d1efc232  sys/fs/unix.rs
  HASHES
  test "$(sed -n '372p' os/unix/fs.rs)" = '        self.as_inner().write_at(buf, offset)'
  test "$(sed -n '1512p' sys/fs/unix.rs)" = '        self.0.write_at(buf, offset)'
  sed -n '220s/let _ = libc::close(self.fd.as_inner());/{ self.0.close(file); }/p' os/fd/owned.rs > "$out/close.rs"
''
