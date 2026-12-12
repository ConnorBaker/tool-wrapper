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
  sha256sum --check --strict <<EOF_SUMS
  dfa156d89130753af610054cafdc95d3a42d9111cab7fa8021684b11a8a3b199  public_open
  80433cca4032a8c3f4919627be87e47134e001bccd78b2e2a5c560ca56922dfb  nonblocking
  daeaddafbb04ac5b9d43956e93df624a59d5891e64ff90bee41c4019991ba01a  entry
  61f4ef3a4b679a38182e76634f96e551ef0b21b06c5695f36187f557d1efc232  $unix
  d014b6a4a4d92cda1e75873a074226101b58bccb4b787985ab00517a3dd9b926  $retry
  EOF_SUMS
  mkdir -p "$out"
  sed -n '61s/.*Self::from_raw_os_error(err.raw_os_error() as _)/N::from_raw_os_error(errno)/p' "$retry" > "$out/io_error.rs"

  fragment() { awk -v start="$1" '$0 ~ start,/^    }/' regular | sed '1d;$d'; }
  {
    echo 'verus_exec_expr!({'
    fragment '^    fn path_regular[(]' | sed \
      -e 's/Ok(Entry::follow(path)?.regular)/let r = path_stat(\&mut self.native,self.abi,path); self.log = Ghost(before.push(Native::PathStat(path@,r))); proof! { recorded::<N>(before,Native::PathStat(path@,r)); } Ok(io_result::<N,_>(r)?.regular)/'
    echo '})'
  } > "$out/path_regular.rs"
  fragment '^    fn path_regular[(]' | sed -n \
    's/Ok(Entry::follow(path)?.regular)/entry_follow(io, abi, path)/p' > "$out/response-path-stat.rs"
  {
    echo 'verus_exec_expr!({'
    fragment '^    fn stat[(]' | sed \
      's/let entry = Entry::from_file(file)?;/let r = fd_stat(\&mut self.native,self.abi,\&NativeFile { descriptor: fd }); self.log = Ghost(before.push(Native::FdStat(fd,r))); proof! { recorded::<N>(before,Native::FdStat(fd,r)); } let entry = io_result::<N,_>(r)?;/'
    echo '})'
  } > "$out/regular_stat.rs"
  fragment '^    fn stat[(]' | sed -n \
    's/.*Entry::from_file(file)?;/entry_from_file(io, abi, file)/p' > "$out/response-fd-stat.rs"
  fragment '^    fn close[(]' | sed 's/drop(file);/verus_exec_expr!(drop_file(\&mut self.native,self.abi,N::owner(file.inner)))/' \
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
      -e 's/retry_on_intr(|| rustix::fs::open(path.as_ref(), flags, Mode::empty()))/io_result::<N,_>(self.open_retried(path, flags, 0))/' \
      -e 's/File::from(fd)/File { inner: N::input(from_owned_fd(fd)), observation: Ghost(ReadState::Open) }/'
    echo '})'
  } > "$out/open_nonblocking.rs"
  {
    echo 'verus_exec_expr!({'
    sed -n '68p' "$retry" | sed 's/loop {/loop/'
    cat <<'EOF_INVARIANT'
    invariant self.abi == old(self).abi,
      events::<N>(self.log@) == before,
      attempts::<N>(initial,self.log@,path@,flags,mode),
      if path@.contains(0) { self.native.history() == raw_start }
      else { interrupted(call,raw_start,self.native.history()) },
    decreases self.native.interruptions_left(call),
    {
      let ghost history = self.log@;
      let ghost raw_before = self.native.history();
      let result = self.open_attempt(path, flags, mode);
      proof {
        if !path@.contains(0) { extend(call,raw_start,raw_before,fd_reply(result)); }
        recorded::<N>(history,Native::Open(path@,flags,mode,result));
        appended_attempt::<N>(initial,history,path@,flags,mode,result);
      }
  EOF_INVARIANT
    sed -n '69,73p' "$retry" | sed \
      -e 's/match f()/match result/' \
      -e 's/Err(Errno::INTR)/Err(error) if error == EINTR/'
    echo '})'
  } > "$out/open_retry.rs"
  sed -n '2s/\&mut RegularInput, path.as_ref().as_os_str().as_bytes()/io, path/p' public_open > "$out/public_open.rs"
  for file in "$out"/*.rs; do test -s "$file"; done
  sed -n '2p' entry | sed 's/\&mut RegularInput, path.as_bytes()/io, path/' > "$out/regular_entry.rs"
''
