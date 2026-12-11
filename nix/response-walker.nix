{ runCommand, rustPlatform }:
runCommand "native-response-walker-branches" { } ''
  local=${../src/response.rs}
  awk '/^    fn load\(/,/^    }/' "$local" > load
  awk '/^    fn stage\(/,/^    }/' "$local" > stage
  awk '/^impl From<FileError> for io::Error \{/,/^}/' "$local" > load_error
  awk '/^fn file_error\(/,/^}/' "$local" > context
  awk '/^fn walk<S: Syntax>/,/^}/' "$local" > walk
  awk '/^pub fn visit_until<S: Syntax>/,/^}/' "$local" > visit
  awk '/^pub fn rewrite_until<S: Syntax>/,/^}/' "$local" > rewrite
  awk '/^    pub const fn new\(args: Arguments, inputs: InputFiles\)/,/^    }/' ${../src/process.rs} > prepared
  awk '/^    fn decode\(/,/^    }/' ${../src/response/gnu.rs} > decode_gnu
  awk '/^fn invalid_input\(/,/^}/' ${../src/response/gnu.rs} > invalid_gnu
  awk '/^    const FILE_RELATIVE:/' ${../src/response.rs} > gnu_relative
  awk '/^    fn prepare_file\(/,/^    }/' ${../src/response.rs} > prepare_default
  awk '/^    fn decode\(\&mut self/,/^    }/' ${../src/response.rs} > decode_dispatch
  awk '/^    fn prepare\(\&mut self/,/^    }/' ${../src/response.rs} > prepare_dispatch
  awk '/^    fn absolute\(\&mut self/,/^    }/' ${../src/response.rs} > absolute_dispatch
  awk '/^    fn encode\(/,/^    }/' ${../src/response/gnu.rs} > encode_gnu
  awk '/^    const STAGED_NAME:/' ${../src/response/gnu.rs} > name_gnu
  awk '/^    fn can_encode\(/,/^    }/' "$local" > accepts_default
  sha256sum --check <<'HASHES'
  fc77d5b30a14022f0869fa82751a7d88fcd57af46a3fa77cfc6d1e95baf887a6  load
  0a744c288ad8d8d8be5c906565417a1f899eeb60b3fb3eadac335a7ec3a9c2f3  stage
  2f56fc6931124dc8ff79237588e8991f53f5abc61e9436ed9532bce9e1302474  load_error
  1c95c900f1e013b2f77cf10d9647d42742dccb7f493dc230abda44adcd4d4b1d  context
  5fb1fc12643a4fc3af7fa04cda2d5621b6548db853d5ee966b84d10bfcf21005  walk
  59628c38df793bda3e7ecf5af13cbfc69c22592170de7e58009971de7157e41d  visit
  6dbf0613f35379614c29360afa735d9e005e5a3e31e45f375af6f862450e494e  rewrite
  013df4b2deb1ce5ebeb6ab9e09fdb535ab06b001232db45e1e75032b78a93c66  prepared
  7b8f4db9c6d8fed56ed38c10c06c539f5b1e8db7fcc4965de1c215015e2d754a  decode_gnu
  bba0efe1d099e57e75620bd5cd2e19a80e4c2ef6efe4aa31d0a57c5e7d3a8d13  invalid_gnu
  1928f0233c9a20906bd229957b603e7f56661581c0238f51069a01da291c0dfd  gnu_relative
  25f5aaff01db2dad3808c6d5dc6a4797a48469d17f454f5f994537ade3c7c115  prepare_default
  ed347da6e26974e811369a2558bbab72eafbbd18627429a00105a5542ddc6c7e  decode_dispatch
  fdc9487b569138d85b1945e1d80d84717e65b580ec01bdc0c41b5cdc4b49f509  prepare_dispatch
  37fc64f4be52d9667ecd30c269c25ee3bf57bdf440474af397f5497898e440b1  absolute_dispatch
  c40ddf18be42f7b7ef6ecebbf23d7bf8419b4665195a8a2337c359f3399af594  encode_gnu
  4fe72cbb3ca0b0b918447249bd9d1380ee7721b5e789eb6d203aeee8c5c6d3c0  name_gnu
  5c576d7a2c7e7cf62993b114633cbafa46b45c0268ac062446dd113883f86a65  accepts_default
  HASHES
  mkdir -p "$out"
  sed -n '2p' decode_gnu > "$out/decode_gnu.rs"
  sed -n '2p' prepare_default > "$out/prepare_gnu.rs"
  sed -n 's/^    const FILE_RELATIVE: bool = \(.*\);$/\1/p' gnu_relative > "$out/relative_gnu.rs"
  # Gnu inherits these defaults. Changing impl members requires revisiting that dispatch.
  test -z "$(grep -E '^    (const FILE_RELATIVE|fn prepare_file|fn can_encode)' ${../src/response/gnu.rs} || true)"
  sed -n '2p' encode_gnu > "$out/encode_gnu.rs"
  sed -n '2p' accepts_default | sed 's/bounds::nul_free(value)/bounds::nul_free(word.as_slice())/' > "$out/accepts_gnu.rs"
  sed -n 's/^    const STAGED_NAME: .* = c"\(.*\)";$/b"\1"/p' name_gnu > "$out/name_gnu.rs"
  std=${rustPlatform.rustLibSrc}/std/src
  # These conversions place the same owned byte vector inside OsString and PathBuf.
  test "$(sed -n '29p' "$std/os/unix/ffi/os_str.rs")" = '        FromInner::from_inner(Buf { inner: vec })'
  test "$(sed -n '2000p' "$std/path.rs")" = '        PathBuf { inner: s }'
  test "$(sed -n '17p' load)" = '            args: Cow::Owned(words),'
  test "$(sed -n '18p' load)" = '            source: Some(OsString::from_vec(path).into()),'
  test "$(sed -n '3p' load_error)" = '        Self::new(error.source.kind(), error)'
  test "$(sed -n '2p' prepared)" = '        Self { args, inputs }'
  {
    echo '{'
    sed -n '20,21p' walk | sed 's/output.map_continue(|change| change.map(|(args, files)| PreparedArgs::new(args, files)))/output/'
    echo '}'
  } > "$out/walk.rs"
  sed -n '7s/walk(args, syntax, limits, \(false\), .*/walk(args, walker, frame, depth, bytes, \1)) /p' visit > "$out/visit.rs"
  sed -n '7p' rewrite | sed 's/walk(args, syntax, limits, \(true\), edit)/walk(args, walker, frame, depth, bytes, \1)/' > "$out/rewrite.rs"

  {
    echo '{'
    sed -n '8,15p' load | sed \
      -e 's/\&mut RegularInput/files/' -e 's/\&mut LoadGrammar(\&self.syntax)/grammar/' \
      -e 's/S::FILE_RELATIVE/relative/' -e 's/\&mut self.limits.bytes/remaining/' \
      -e 's/\.map_err(io::Error::from)//'
    echo 'Ok((path, words))'
    echo '}'
  } > "$out/load.rs"
  {
    echo 'verus_exec_expr!({'
    sed -n '2,9p' stage | sed \
      -e 's/self.files//' -e 's/\.stage_encoded(/stage_encoded(storage, files,/' \
      -e 's/S::STAGED_NAME/name/' -e 's/\&frame.args/words/' \
      -e 's/|word| self.syntax.can_encode(word)/accepts/' -e 's/|words| self.syntax.encode(words)/encode/' \
      -e 's/|e| frame.context(e)/|e: WriteError| -> (r: FileError<Option<WriteError>>) ensures r.path@ == path@, r.source == Some(e), { context(path,Some(e)) }/'
    sed -n '10p;17p' stage | sed \
      -e 's/|| {/|| -> (r: FileError<Option<WriteError>>) ensures r.path@ == path@, r.source is None, {/' \
      -e '1a\        context(path,None)'
    echo '})'
  } > "$out/stage.rs"

  {
    echo '{'
    sed -n '2,5p' context | sed 's/path.as_os_str().as_bytes().to_vec()/copy(path)/'
    echo '}'
  } > "$out/context.rs"
''
