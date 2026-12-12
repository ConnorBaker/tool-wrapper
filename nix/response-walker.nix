{ runCommand, rustPlatform }:
runCommand "native-response-walker-branches" { } ''
  local=${../src/response.rs}
  # With files moved out, syntax is destroyed before edit.
  awk '/^struct Walker</,/^}/' "$local" > walker
  awk '/^    fn load\(/,/^    }/' "$local" > load
  awk '/^    fn stage\(/,/^    }/' "$local" > stage
  awk '/^impl From<FileError> for io::Error \{/,/^}/' "$local" > load_error
  awk '/^impl std::error::Error for FileError \{/,/^}/' "$local" > file_cause
  awk '/^fn missing\(/,/^}/' ${../src/response/option.rs} > missing
  awk '/^fn file_error\(/,/^}/' "$local" > context
  awk '/^fn walk<S: Syntax>/,/^}/' "$local" > walk
  awk '/^pub fn visit_until<S: Syntax>/,/^}/' "$local" > visit
  awk '/^pub fn rewrite_until<S: Syntax>/,/^}/' "$local" > rewrite
  awk '/^pub fn visit<S: Syntax>/,/^}/' "$local" > visit_all
  awk '/^pub fn rewrite<S: Syntax>/,/^}/' "$local" > rewrite_all
  sed -n '/^impl Default for Limits {$/,/^}$/p' "$local" > limits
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
  awk '/^    fn group<.w>\(/,/^    }/' "$local" > group
  awk '/^    fn validate\(&mut self/,/^    }/' "$local" > validate
  awk '/^    fn context\(&self/,/^    }/' "$local" > frame_error
  awk '/^    fn apply\(/,/^    }/' "$local" > apply
  sed -n '/^impl.*replay::Traversal/,$p' "$local" | awk '/^    fn next_file\(/,/^    }/' > next_file
  sed -n '/^impl.*replay::Traversal/,$p' "$local" | awk '/^    fn encode_file\(/,/^    }/' > encode_file
  awk '/^    fn reject\(/,/^    }/' "$local" > reject
  awk '/^    fn base<.w>\(/,/^    }/' "$local" > base
  awk '/^    fn replaying\(/,/^    }/' "$local" > replaying
  awk '/^    fn replace\(/,/^    }/' "$local" > replace
  awk '/^    fn into_argv\(/,/^    }/' "$local" > into_argv
  awk '/^    fn into_files\(/,/^    }/' "$local" > into_files
  awk '/^    fn len\(/,/^    }/' "$local" > len
  awk '/^    fn next<.a>\(/,/^    }/' ${../src/response/gnu.rs} > classify_gnu
  awk '/^    fn next_in<.a>\(/,/^    }/' "$local" > next_in_default
  sed -n '1,/^impl.*replay::Traversal/p' "$local" | awk '/^    fn next_file\(/,/^    }/' > field_default
  awk '/^    fn validate_replacement\(/,/^    }/' ${../src/response/gnu.rs} > validate_gnu
  awk '/^    fn encode_file\(&self/,/^    }/' "$local" > encode_field_default
  sha256sum --check --strict <<'HASHES'
  dd9d488b0ce05a8033af1877b292b162005849f56a5bb1e2937d2bb5a5e1519a  rewrite_all
  2be841649a5a9ec041983955b2ec8f3dc0a60f0e249d7435650911417c8f1b03  visit_all
  3f3cac682765b43ba9ef32db4f196fb495e9fb2afce12abbe358103b2113487b  walker
  fc77d5b30a14022f0869fa82751a7d88fcd57af46a3fa77cfc6d1e95baf887a6  load
  0a744c288ad8d8d8be5c906565417a1f899eeb60b3fb3eadac335a7ec3a9c2f3  stage
  2f56fc6931124dc8ff79237588e8991f53f5abc61e9436ed9532bce9e1302474  load_error
  5e4640c9ad024ff720728aff0253248105625374eb537266845c8b205d7b371f  missing
  1c95c900f1e013b2f77cf10d9647d42742dccb7f493dc230abda44adcd4d4b1d  context
  5fb1fc12643a4fc3af7fa04cda2d5621b6548db853d5ee966b84d10bfcf21005  walk
  4e764d85761495916424c7a5b89a9d6b14a4d2ed7b1361475d2cc9e72172cb6b  visit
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
  49c1b4043bc5ffe8cc9540abce2be453c4c643f8abf05847b5155204a35d7ff4  group
  87fe9374d548fa4ccf5cd9d9c058f16a6e075024b4e66f806604db9745151cbb  validate
  af14897d3c98ac3078c885ca6be27379cfdc79d4335374ac41b668140d01b90a  frame_error
  110a2dd1d34cff28074e78f3d36f627280b8a9202f3387d33f8134c56f2fc521  apply
  365569f35c13f964e64b1d8e16db1ff553026e542f749d4e8b9c16f429ff79c3  next_file
  b6cdf59ec79fccb778ba11466e3339258946e10543c7248fa690103209df2392  encode_file
  34ccbbee389a47701293556c3b26ca497d4ae313ead81f0ad5730fb0ff85a27b  reject
  ebbfa375c19a9bd60b50a675c31ba1f141a9662cc94d2e196fa12ef8e8d2767c  base
  cfe17e17ecad58fbab6280de145d15a71c6378dd1c1db2c64d6762f402f5ace3  replaying
  8db1d6a5853b8c43757624d0be8391bcabca83bc0d51e660cfe1917792a6fce6  replace
  b171fc5b9ba3fcae5f42e30ff06ee34b4fd7a5037335c5f62a729a35e93bb8ec  into_argv
  93d6d55537e7f38ff3b064c0ca84ba1299b7bf24227efa58ebd18f149f8d1e92  into_files
  0d6e4560f82e8e3c80e0db20a4120283ff2ea068be5991a0910f04eda6f8ef32  len
  f535a7c8069a2089c9928693598fed20ea3751d78d19af86aa22f918c3a91df7  classify_gnu
  ed5ee19f2cd162d56b3f91459b961d695b0da0b36f93a1346aa819d3dc866682  next_in_default
  b6dd66aee06a19201f8eb2152e1f23608880fae9f52796d5d079e4c9c3ef9422  field_default
  b2489c597f76f05e34063571047c3638fb622ffe0bb89ab2d0b132905422701e  validate_gnu
  a2ca7e28f89e3b7cd74f0e48cfc04939aa1293b0db2471278db9365a2be0accf  encode_field_default
  HASHES
  mkdir -p "$out"
  {
    echo '{'
    sed -n '6,11p' group | sed \
      -e ':join;N;$!b join' \
      -e 's/self\n            .syntax\n            .next_in/scanner.next/' \
      -e 's/\&frame.args\[index\.\.\]/tail/g' -e 's/frame.args.len()/words.len()/g' \
      -e 's/frame.source.as_deref()/source/' \
      -e 's/|e| frame.context(e)/with_context/' \
      -e 's/|| io::Error::other("invalid response-file argument group").into()/invalid_group/'
    echo '}'
  } > "$out/group.rs"
  {
    echo '{'
    sed -n '2p' validate
    echo '        return Err(contextual(source,GrammarError::Nul));'
    sed -n '9,12p' validate | sed -e '/self.syntax/d' \
      -e 's/\.validate_replacement(word)/validator.check(word)/' -e 's/|e| frame.context(e).into()/with_context/'
    echo '}'
  } > "$out/validate.rs"
  {
    echo '{'
    sed -n '2,5p' frame_error | sed \
      -e 's/match \&self.source/match source/' \
      -e 's/file_error(path, error)/(Some(copy(path)),error)/' \
      -e 's/None => error/None => (None,error)/'
    echo '}'
  } > "$out/frame_error.rs"
  # Each word calls exactly this editor on a fresh scope. The native
  # adapter observes its return before projecting drop(staged).
  test "$(sed -n '/^impl.*replay::\(Traversal\|Session\)/,/^}/p' "$local" | grep -w edit)" = "$(sed -n '8p' apply)"
  test "$(sed -n '10,11p' apply)" = '        drop(staged);
          result'
  test "$(sed -n '17p' ${../src/files/staged.rs})" = '        Self(Vec::new())'
  {
    echo '{'
    sed -n '7,9p' apply | sed -e 's/InputFiles::default()/Owners(Vec::new())/' \
      -e 's/crate::invoke::two(\&mut self.edit, /calls.edit.invoke(/' -e 's/\&mut self.files/files/'
    echo '        (result,staged)'
    echo '}'
  } > "$out/apply.rs"
  {
    echo '{'
    sed -n '9,11p' next_file | sed -e '/self.syntax/d' \
      -e 's/\.next_file(input, separator, cursor)/scanner.next(input, separator, cursor)/' \
      -e 's/|e| frame.context(e).into()/with_context/'
    echo '}'
  } > "$out/next_file.rs"
  sed -n '9p' encode_file | sed 's/self.syntax.encode_file/encoder.encode/' > "$out/encode_file.rs"
  {
    echo '{'
    sed -n '2,7p' base | sed -e 's/S::FILE_RELATIVE/relative/' \
      -e 's/frame.source.as_deref().and_then(Path::parent)/source.and_then(parent)/' \
      -e 's/base.map(|dir| dir.as_os_str().as_bytes())/base/'
    echo '}'
  } > "$out/base.rs"
  {
    echo '{'
    sed -n '2p;7,8p;12,13p' reject | sed \
      -e 's/=> unrepresentable_include()/=> contextual(None,GrammarError::InvalidPath)/' \
      -e 's/=> frame.context(io::Error::new(/=> contextual(*frame,GrammarError::InvalidSpan),/' \
      -e 's/=> frame.context(unrepresentable_include())/=> contextual(*frame,GrammarError::InvalidPath)/' \
      -e '/match reason {/a\        replay::Rejection::Depth(path) => contextual(Some(path),GrammarError::Depth),'
    echo '}'
  } > "$out/reject.rs"
  test "$(sed -n '2p' len)" = '        frame.args.len()'
  test "$(sed -n '2p' replaying)" = '        self.replay'
  test "$(sed -n '2p' replace)" = '        replay::replace_word(frame.args.to_mut(), index, word);'
  test "$(sed -n '2p' into_argv)" = '        frame.args.into_owned()'
  test "$(awk '/^    fn discard\(/,/^    }/' "$local")" = '    fn discard(self) {
          drop(self.into_files());
      }'
  test "$(sed -n '2p' into_files)" = '        self.files'
  # The GNU implementation uses Syntax's next_in and next_file defaults.
  test -z "$(grep -E '^    fn (next_in|next_file)' ${../src/response/gnu.rs} || true)"
  grep -Fxq "    type Word<'a> = &'a [u8];" ${../src/response/gnu.rs}
  grep -Fxq '        self.next(words)' next_in_default
  sed -n '2p' classify_gnu | sed 's/gnu_group/bounds::gnu_group/' > "$out/classify_gnu.rs"
  sed -n '7p' field_default > "$out/field_gnu.rs"
  test -z "$(grep -E '^    fn encode_file' ${../src/response/gnu.rs} || true)"
  sed -n '2p' encode_field_default > "$out/encode_field_gnu.rs"
  {
    echo '{'
    sed -n '2p;7,8p' validate_gnu | sed 's/gnu_include/bounds::gnu_include/;2i\            return Err(());'
    echo '}'
  } > "$out/validate_gnu.rs"
  sed -n '2p' decode_gnu > "$out/decode_gnu.rs"
  sed -n '2p' prepare_default > "$out/prepare_gnu.rs"
  sed -n 's/^    const FILE_RELATIVE: bool = \(.*\);$/\1/p' gnu_relative > "$out/relative_gnu.rs"
  # Gnu inherits these defaults. Changing impl members requires revisiting that dispatch.
  test -z "$(grep -E '^    (const FILE_RELATIVE|fn prepare_file|fn can_encode)' ${../src/response/gnu.rs} || true)"
  sed -n '2p' encode_gnu > "$out/encode_gnu.rs"
  sed -n '2p' accepts_default | sed 's/bounds::nul_free(value)/bounds::nul_free(word.as_slice())/' > "$out/accepts_gnu.rs"
  sed -n 's/^    const STAGED_NAME: .* = c"\(.*\)";$/b"\1"/p' name_gnu > "$out/name_gnu.rs"
  # The checked argv projection follows the borrowed and owned Cow branches.
  # A returning slice clone initializes one slot per source element before
  # publishing the length. Cloning each Vec<u8> copies its byte slice.
  alloc=${rustPlatform.rustLibSrc}/alloc/src
  sed -n '/^    pub fn to_mut(/,/^    }/p' "$alloc/borrow.rs" > cow_mut
  sed -n '/^    pub fn into_owned(/,/^    }/p' "$alloc/borrow.rs" > cow_into
  sed -n '/^    fn deref(/,/^    }/p' "$alloc/borrow.rs" > cow_borrow
  sed -n '/^    pub fn to_vec(/,/^    }/p' "$alloc/slice.rs" > slice_copy
  sed -n '/^    pub fn to_vec_in</,/^    }/p' "$alloc/slice.rs" > slice_clone
  sed -n '/^    fn clone(&self) -> Self {$/,/^    }/p' "$alloc/vec/mod.rs" > vec_clone
  sed -n '/^    fn borrow(&self) -> &\[T\] {$/,/^    }/p' "$alloc/slice.rs" > vec_borrow
  grep -Fq '    fn to_owned(&self) -> Vec<T> {' "$alloc/slice.rs"
  sed -n '/^    fn to_owned(&self) -> Vec<T> {$/,/^    }/p' "$alloc/slice.rs" > slice_owned
  grep -Fxq '        self.to_vec()' slice_owned
  sha256sum --check --strict <<'COW_HASHES'
  d7a21b2a1e641b3abf0f37d24eb4e1eb88f2dc293fc586dbd7c901963044d989  cow_mut
  8f7ebca449fd5348f9d83877290ee584062d6b9c3747e0f22ae8845f70adec5c  cow_into
  40c093bc6d8a834dc3bd6dd32bb50972b7db52a320ffdc88d734192f4abc5e00  cow_borrow
  e1c324fd456c8d49b63dfe6029b8ea439b9f90d9a42a0783694fe615baf08b0e  slice_copy
  5817077bbe39fd07171261098d19eed29573157d424a7dc04d8f0f965b41e62e  slice_clone
  ec59f85ada8a4749f0f017cc8e2fc23804025e3573e56b656db76ef20ebd690e  vec_clone
  4b9b0f65a594a8f6a844ae80a77800e62a2c747709c97efb5e44ac9168620b8f  vec_borrow
  COW_HASHES
  test "$(sed -n '12p' walk)" = '        files: InputFiles::default(),'
  test "$(sed -n '17p' walk)" = '        args: Cow::Borrowed(args),'
  test "$(sed -n '18p' walk)" = '        source: None,'
  std=${rustPlatform.rustLibSrc}/std/src
  # These conversions place the same owned byte vector inside OsString and PathBuf.
  test "$(sed -n '29p' "$std/os/unix/ffi/os_str.rs")" = '        FromInner::from_inner(Buf { inner: vec })'
  test "$(sed -n '2000p' "$std/path.rs")" = '        PathBuf { inner: s }'
  test "$(sed -n '17p' load)" = '            args: Cow::Owned(words),'
  test "$(sed -n '18p' load)" = '            source: Some(OsString::from_vec(path).into()),'
  test "$(sed -n '3p' load_error)" = '        Self::new(error.source.kind(), error)'
  # Project the entire source body before coercing the concrete cause to dyn Error.
  test "$(sed -n '2p' file_cause)" = "    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {"
  sed '1d;$d;2c\{' file_cause > "$out/file_cause.rs"
  test "$(sed -n '2p' prepared)" = '        Self { args, inputs }'
  {
    echo '{'
    sed -n '20,21p' walk | sed 's/session(walker, frame, depth)/session(walker, frame, depth, actual)/;s/output.map_continue(|change| change.map(|(args, files)| PreparedArgs::new(args, files)))/output/'
    echo '}'
  } > "$out/walk.rs"
  sed -n '7s/walk(args, syntax, limits, \(false\), .*/walk(args, walker, frame, depth, bytes, \1, actual)) /p' visit > "$out/visit.rs"
  sed -n '7p' rewrite | sed 's/walk(args, syntax, limits, \(true\), edit)/walk(args, walker, frame, depth, bytes, \1, actual)/' > "$out/rewrite.rs"

  # The visitor contributes neither a replacement nor a new owner.
  # Project the exact core combinator used by the closure in visit_until.
  control=${rustPlatform.rustLibSrc}/core/src/ops/control_flow.rs
  test "$(sed -n '392p' "$control")" = '    pub const fn map_continue<T, F>(self, f: F) -> ControlFlow<B, T>'
  sed -n '395,400p' "$control" | sed 's/match self/match flow/' > "$out/map_continue.rs"
  test "$(sed -n '8p' visit)" = '        Ok(crate::invoke::one(&mut visit, word).map_continue(|()| None))'
  sed -n '8s/^ *Ok(crate::invoke::one(&mut visit, word).map_continue(|()| \(.*\)))$/\1/p' visit > "$out/no_edit.rs"
  sed -n '8s/^ *Ok(\(.*\)\.map_continue.*$/\1/p' visit | sed 's/\&mut visit/\&mut self.0/' > "$out/visit_call.rs"
  # The generic walker executes the lifted callback through the same
  # FnMut contract as the early-stop API. Check each adapter body and
  # retain the outer argument/effect projection from the live methods.
  sed -n '7,10p' visit_all | sed '1s/^.*|word| {/ {/;s/\&mut visit/\&mut self.0/;$s/^    }).*/}/' > "$out/continue_visit.rs"
  sed -n '8s/^ *\(.*\)\.map(\(ControlFlow::[A-Za-z]*\))$/\1/p' rewrite_all | sed 's/\&mut edit/\&mut self.0/' > "$out/rewrite_decision.rs"
  sed -n '8s/^ *\(.*\)\.map(\(ControlFlow::[A-Za-z]*\))$/verus_exec_expr! { decision.map(|word: Option<Vec<u8>>| -> (r: ControlFlow<(),Option<Vec<u8>>>) ensures r == \2(word), { \2(word) }) }/p' rewrite_all > "$out/rewrite_lift.rs"
  sed -n '7,11p' visit_all | sed '/^        /d; s/^    visit_until(args, syntax, limits, move |word| {/visit_until(args, walker, frame, depth, bytes, actual)/; /^    })$/d' > "$out/visit_all.rs"
  sed -n '7s/rewrite_until(args, syntax, limits, move |word, files| {/rewrite_until(args, walker, frame, depth, bytes, actual)/p' rewrite_all > "$out/rewrite_all.rs"
  sed -n '2,7p' limits | sed -e '1c\{' -e 's/Self {/Limits {/' > "$out/limits.rs"

  # OsStr and OsString preserve Unix bytes. Keep the checked absolute call
  # and its error, with the shared cwd and terminal-coordinate proof.
  sed -n '2s/Ok(absolute(OsStr::from_bytes(spelling))?/absolute(io,spelling,at_arg)/p' absolute_dispatch > "$out/absolute_dispatch.rs"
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
      -e 's/self.files//' -e 's/\.stage_encoded(/stage_encoded(storage, files, inputs, syntax, prior, ready,/' \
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
