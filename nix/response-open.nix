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
  fbdaa1903324696b0b8b760b7a486f35f78dd666425b5e56a9429b3c8db34084  regular
  dfa156d89130753af610054cafdc95d3a42d9111cab7fa8021684b11a8a3b199  public_open
  80433cca4032a8c3f4919627be87e47134e001bccd78b2e2a5c560ca56922dfb  nonblocking
  daeaddafbb04ac5b9d43956e93df624a59d5891e64ff90bee41c4019991ba01a  entry
  61f4ef3a4b679a38182e76634f96e551ef0b21b06c5695f36187f557d1efc232  $unix
  d014b6a4a4d92cda1e75873a074226101b58bccb4b787985ab00517a3dd9b926  $retry
  EOF_SUMS
  mkdir -p "$out"
  sed -n '61s/.*Self::from_raw_os_error(err.raw_os_error() as _)/N::from_raw_os_error(errno)/p' "$retry" > "$out/io_error.rs"

  fragment() { awk -v start="$1" '$0 ~ start,/^    }/' regular | sed '1d;$d'; }
  # One projection of open_nonblocking and its EINTR loop is shared with
  # direct output and publication through native-commit.nix.
  fragment '^    fn open[(]' | sed \
    -e 's/open_nonblocking(OsStr::from_bytes(path), /open_nonblocking(\&mut self.native,self.abi,path, /' \
    -e 's/OFlags::/flags::/g' > "$out/open_regular.rs"
  fragment '^    fn path_regular[(]' | sed \
    's/Entry::follow(path)/io_result::<N,_>(raw)/' > "$out/path_regular.rs"
  {
    echo 'verus_exec_expr!({'
    fragment '^    fn stat[(]' | sed 's/Entry::from_file(file)/io_result::<N,_>(raw)/'
    echo '})'
  } > "$out/regular_stat.rs"
  fragment '^    fn close[(]' | sed 's/drop(file);/verus_exec_expr!(drop_file(\&mut self.native,self.abi,N::owner(file.inner)))/' \
    > "$out/regular_close.rs"
  sed -n '2s/\&mut RegularInput, path.as_ref().as_os_str().as_bytes()/io, path/p' public_open > "$out/public_open.rs"
  sed -n '2p' entry | sed 's/\&mut RegularInput, path.as_bytes()/io, path/' > "$out/regular_entry.rs"
  for file in "$out"/*.rs; do test -s "$file"; done
''
