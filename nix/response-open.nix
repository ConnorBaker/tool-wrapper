{
  runCommand,
  rustPlatform,
  vendor,
}:
runCommand "native-regular-input-branches" { } ''
  unix=${rustPlatform.rustLibSrc}/std/src/sys/fs/unix.rs
  retry=${vendor}/rustix-1.1.6/src/io/errno.rs
  awk '/^impl read_budget::RegularFiles for RegularInput \{/,/^}/' ${../src/files.rs} > regular
  awk '/^pub\(crate\) fn open_nonblocking\(/,/^}/' ${../src/files.rs} > nonblocking
  awk '/^pub fn read_regular\(/,/^}/' ${../src/files.rs} > entry
  awk '/^pub fn open_regular\(/,/^}/' ${../src/files.rs} > public_open
  sha256sum --check <<EOF_SUMS
  dfa156d89130753af610054cafdc95d3a42d9111cab7fa8021684b11a8a3b199  public_open
  80433cca4032a8c3f4919627be87e47134e001bccd78b2e2a5c560ca56922dfb  nonblocking
  daeaddafbb04ac5b9d43956e93df624a59d5891e64ff90bee41c4019991ba01a  entry
  61f4ef3a4b679a38182e76634f96e551ef0b21b06c5695f36187f557d1efc232  $unix
  d014b6a4a4d92cda1e75873a074226101b58bccb4b787985ab00517a3dd9b926  $retry
  EOF_SUMS
  mkdir -p "$out"

  # The independent public special-file helper uses std's mode predicate.
  sed -n '755p' "$unix" | grep -Fq 'self.is(libc::S_IFREG)'
  sed -n '762p' "$unix" | grep -Fq 'self.masked() == mode'
  {
    echo '{'
    sed -n '766p' "$unix" | sed 's/self.mode/mode/;s/libc::S_IFMT/0xf000/'
    echo ' == 0x8000'
    echo '}'
  } > "$out/is_file.rs"
  fragment() { awk -v start="$1" '$0 ~ start,/^    }/' regular | sed '1d;$d'; }
  {
    echo 'verus_exec_expr!({'
    fragment '^    fn path_regular[(]' | sed \
      -e 's/let metadata = statat(.*)?;/let r = self.0.path_stat(path); proof! { recorded::<N>(before,Native::PathStat(path@,r)); } let metadata = r?;/' \
      -e 's/FileType::from_raw_mode(metadata.st_mode) == FileType::RegularFile/regular_mode(metadata.mode)/'
    echo '})'
  } > "$out/path_regular.rs"
  fragment '^    fn path_regular[(]' | sed -n \
    -e 's/.*statat(CWD, OsStr::from_bytes(path), AtFlags::empty())?;/statat(io, abi, cwd, path, 0)/p' \
    -e 's/.*statat(CWD, OsStr::from_bytes(path), AtFlags::SYMLINK_NOFOLLOW)?;/statat(io, abi, cwd, path, 256)/p' \
    > "$out/response-path-stat.rs"
  {
    echo 'verus_exec_expr!({'
    fragment '^    fn stat[(]' | sed \
      's/let entry = Entry::from_file(file)?;/let r = self.0.fd_stat(fd); proof! { recorded::<N>(before,Native::FdStat(fd,r)); } let entry = r?;/'
    echo '})'
  } > "$out/regular_stat.rs"
  fragment '^    fn stat[(]' | sed -n \
    's/.*Entry::from_file(file)?;/entry_from_file(io, abi, file)/p' > "$out/response-fd-stat.rs"
  fragment '^    fn close[(]' | sed 's/drop(file);/verus_exec_expr!(self.0.close_fd(file.inner, Ghost(file.observation@)))/' \
    > "$out/regular_close.rs"

  {
    echo 'verus_exec_expr!({'
    fragment '^    fn open[(]' | sed -n 's/.*open_nonblocking(OsStr::from_bytes(path), \(.*\))/let flags = \1;/p' | sed 's/OFlags::/flags::/g'
    echo 'assert((0u32 | 0o400u32) == 0o400u32) by (bit_vector);'
    echo 'self.open_nonblocking(path, flags)'
    echo '})'
  } > "$out/open_regular.rs"
  {
    echo 'verus_exec_expr!({'
    sed -n '2p' nonblocking | sed 's/OFlags::/flags::/g'
    echo 'assert((0o400u32 | 0o4000u32 | 0o2000000u32) == 0o2004400u32) by (bit_vector);'
    sed -n '3,4p' nonblocking | sed \
      -e 's/retry_on_intr(|| rustix::fs::open(path.as_ref(), flags, Mode::empty()))/self.open_retried(path, flags, 0)/' \
      -e 's/File::from(fd)/File { inner: fd, observation: Ghost(ReadState::Open) }/'
    echo '})'
  } > "$out/open_nonblocking.rs"
  {
    echo 'verus_exec_expr!({'
    sed -n '68p' "$retry" | sed 's/loop {/loop/'
    cat <<'EOF_INVARIANT'
    invariant events::<N>(self.0.log()) == before,
      attempts::<N>(initial,self.0.log(),path@,flags,mode),
    {
      let ghost history = self.0.log();
      let result = self.0.open_path(path, flags, mode);
      proof {
        let reply = match result {
          Ok(ref file) => Ok(file.scope().fd), Err(ref error) => Err(*error),
        };
        recorded::<N>(history,Native::Open(path@,flags,mode,reply));
        appended_attempt::<N>(initial,history,path@,flags,mode,reply);
      }
  EOF_INVARIANT
    sed -n '69,73p' "$retry" | sed \
      -e 's/match f()/match result/' \
      -e 's/Err(Errno::INTR)/Err(ref error) if N::Handle::error_code(error) == Some(EINTR)/'
    echo '})'
  } > "$out/open_retry.rs"
  sed -n '2s/\&mut RegularInput, path.as_ref().as_os_str().as_bytes()/io, path/p' public_open > "$out/public_open.rs"
  for file in "$out"/*.rs; do test -s "$file"; done
  sed -n '2p' entry | sed 's/\&mut RegularInput, path.as_bytes()/io, path/' > "$out/regular_entry.rs"
''
