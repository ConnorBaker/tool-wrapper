{
  runCommand,
  gnuSrc,
  muslSrc,
  rustPlatform,
  staticRustLibSrc,
  xz,
  vendor,
  src,
}:
runCommand "native-publication-reservation" { } ''
  mkdir -p "$out"
  cd ${vendor}/tempfile-3.27.0
  sha256sum --check --strict <<'HASHES'
  d182721b62c126916b73bb4865ced5d3637bd1a4a77d27ea9e9708973e5f9493  src/lib.rs
  f70d9ecc5a778a01c783dd84baaa6ab81ab48a6faac0693cfec124ee42db421b  src/util.rs
  cc7d8eace0fff11cb342158d2885d5637bfb14b24ef30755e808554772039c5f  src/error.rs
  d144325a6528a9a6e7c78a42e0eec42ee401c3b834ef5851376323725756f219  src/dir/mod.rs
  fd1f2162b5fd741f6395c8ef0b34c2430fe9ffb1414bc381c17d5193828e3806  src/dir/imp/unix.rs
  HASHES
  take() {
    printf '{\n'
    sed -n "$1" "$2"
    printf '}\n'
  }

  # Lower Unix path and permission views to borrowed bytes and mode bits.
  {
    echo 'verus_exec_expr!({'
    awk '/^pub[(]super[)] fn reserve<R: Reservation>/,/^}/' "${src}/src/output/reservation.rs" \
      | sed -e '1,4d; $d' \
      -e 's/fs.resolve(input)/resolve(cwd,input)/' \
      -e 's/destination.split()/split_output(destination.as_slice(),Ghost(input@))/' \
      -e 's/fs.lookup(\&destination)/inspect(stat,abi,destination.as_slice())/' \
      -e 's/fs.create(/create(mkdir, /' \
      -e 's/R::directory_path(\&directory)/directory_path(\&directory)/' \
      -e '/fixed_dots(stem@,child);/a\        different(directory.path@,destination@,parent@,basename@);' \
      -e 's/R::owned(directory)/directory.path@/g;s/R::from_bytes(staged)/staged/'
    echo '})'
  } > "$out/reserve-native-body.rs"
  output=${src}/src/output.rs
  awk '/^    fn create\(&mut self, parent: &\[u8\], stem: &\[u8\], mode: u32\)/,/^    }/' "$output" |
    sed '1d;$d' | sed -e 's/OsStr::from_bytes(stem)/stem/;s/Permissions::from_mode(\([^)]*\))/\1/;s/OsStr::from_bytes(parent)/io, parent/' > "$out/adapter.rs"
  awk '/^    fn directory_path\(directory: &TempDir\)/,/^    }/' "$output" |
    sed '1d;$d;s/\.as_os_str()\.as_bytes()//' > "$out/directory-path.rs"
  take '380p' src/dir/mod.rs | sed 's/self.path.as_ref()/self.path.as_slice()/' > "$out/owner-path.rs"
  take '500,502p' src/dir/mod.rs | sed 's/remove_dir_all(self.path())/io.remove_dir_all(self.path())/' > "$out/owner-drop.rs"
  {
    echo '{'
    sed '1d;$d;s/let _ = io.remove_dir_all(self.path());/let (io,_,report) = remove_staged(io,target,self.path()); return (io,verus_exec_expr!(Ghost(Some(report@))));/' "$out/owner-drop.rs"
    echo '    (io,verus_exec_expr!(Ghost(None)))'
    echo '}'
  } > "$out/owner-drop-native.rs"
  # A normal close invokes the same walk once, then disarms destruction. In
  # the projection preserve the error's kind source and its retained path.
  grep -Fxq '        self.path = PathBuf::new().into_boxed_path();' src/dir/mod.rs
  grep -Fxq '        mem::forget(self);' src/dir/mod.rs
  grep -Fxq '                e.kind(),' src/error.rs
  grep -Fxq '                    path: path().into(),' src/error.rs
  grep -Fxq '                    err: e,' src/error.rs
  take '471p;480p' src/dir/mod.rs | sed \
    -e 's/let result = remove_dir_all(self.path()).with_err_path(|| self.path());/let (io,raw,receipt) = remove_staged(io,target,self.path());/' \
    -e 's/^        result$/        let result = match raw { Ok(()) => Ok(()), Err(errno) => Err(Error::StagingPath { source:native_mkdir::Error::Os(errno), path:verus_exec_expr!(Ghost(self.path@)) }) };\n        (io,result,receipt)/' \
    > "$out/owner-close.rs"
  grep -Fq '(io,result,receipt)' "$out/owner-close.rs"

  # Keep the builder's fields and assignments. The shipping call uses an empty
  # suffix, the default random length and automatic cleanup.
  sed -n '194,195p' src/lib.rs > "$out/constants.rs"
  take '229,236p' src/lib.rs | sed 's/crate:://;s/OsStr::new("\.tmp")/b".tmp"/;s/OsStr::new("")/b""/' > "$out/builder.rs"
  take '327,328p' src/lib.rs | sed 's/prefix.as_ref()/prefix/' > "$out/prefix.rs"
  take '461,462p' src/lib.rs > "$out/permissions.rs"
  take '622,628p' src/lib.rs | sed -e 's/util::create_helper(/create_helper(io,/' -e 's/dir.as_ref()/dir/' \
    -e 's/|path| dir::create(path, self.permissions.as_ref(), self.disable_cleanup)/self.permissions, self.disable_cleanup/' > "$out/tempdir.rs"

  # An ASCII character's encoding is one byte. The random generator and
  # filesystem replies supply those bytes and observations.
  {
    echo '{'
    sed -n '12,13p' src/util.rs | sed 's/OsString::with_capacity(capacity)/Vec::new()/;s/buf.push(prefix)/buf.extend_from_slice(prefix)/'
    echo 'buf }'
  } > "$out/name-initial.rs"
  sed -n '18p' src/util.rs | sed 's/buf.push(suffix);/buf.extend_from_slice(suffix)/' > "$out/name-end.rs"
  grep -Fxq '    for c in repeat_with(|| rng.alphanumeric()).take(rand_len) {' src/util.rs
  grep -Fxq '    for i in 0..num_retries {' src/util.rs
  sed -n 's/^    let mut rng = fastrand::Rng::new();$/io.initial_seed()/p' src/util.rs > "$out/rng-init.rs"
  sed -n '16p' src/util.rs | sed 's/c.encode_utf8(\&mut char_buf)/c/;s/;$/ /' > "$out/name-push.rs"
  sed -n '39,43p' src/util.rs | sed 's/crate:://;s/let num_retries = //;s/^    };/    }/' > "$out/retries.rs"
  sed -n '67p' src/util.rs | sed 's/let path = base.join(tmpname(\&mut rng, prefix, suffix, random_len));/join(base, \&name)/' > "$out/candidate.rs"
  take '68,74p' src/util.rs | sed -e 's/f(path)/reply/' \
    -e 's/e.kind() == io::ErrorKind::AlreadyExists/collision(e)/' \
    -e 's/e.kind() == io::ErrorKind::AddrInUse/in_use(e)/' > "$out/reply.rs"
  grep -Fq 'if !base.is_absolute() {' src/util.rs
  grep -Fq 'too many temporary files exist' src/util.rs
  grep -Fq 'let mut dir_options = std::fs::DirBuilder::new();' src/dir/imp/unix.rs
  sed -n '16p' src/dir/imp/unix.rs | sed 's/dir_options.mode(p.mode());/mode = p/' > "$out/set-mode.rs"
  # Lower the two Result maps to their branches. On error the context owns
  # the original candidate and the original error. On success TempDir owns it.
  {
    echo '{'
    grep -Fxq '        .create(&path)' src/dir/imp/unix.rs
    echo 'match raw {'
    sed -n '22,25p' src/dir/imp/unix.rs | sed -e 's/\.map(|_| TempDir {/Ok(()) => Ok(TempDir {/' \
      -e 's/path.into_boxed_path()/path/' -e 's/})$/}),/'
    sed -n '21p' src/dir/imp/unix.rs | sed 's/\.with_err_path(|| \&path)/Err(source) => Err(Error::StagingPath { source, path:verus_exec_expr!(Ghost(path@)) }),/'
    echo '} }'
  } > "$out/mkdir.rs"
  grep -Fxq '            io::Error::new(' src/error.rs
  grep -Fxq '                e.kind(),' src/error.rs
  grep -Fxq '                    path: path().into(),' src/error.rs
  grep -Fxq '                    err: e,' src/error.rs
  grep -Fxq '        write!(f, "{} at path {:?}", self.err, self.path)' src/error.rs
  grep -Fxq '        self.err.source()' src/error.rs

  # The normal relative-component branch of the pinned Unix PathBuf push.
  cd ${rustPlatform.rustLibSrc}
  sha256sum --check --strict <<'HASHES'
  a41beffcf2ecd2b331c71cc7d6d2e7ca18f85e613106abee770821dd0e53be14  std/src/path.rs
  HASHES
  {
    echo '{'
    echo 'let mut path = copy_path(base);'
    sed -n '1344p' std/src/path.rs | sed 's/let mut need_sep = buf.last().map(|c| !is_sep_byte(\*c)).unwrap_or(false);/let need_sep = !base.is_empty() \&\& base.last() != Some(\&b\x27\/\x27);/'
    sed -n '1415,1419p' std/src/path.rs | sed -e 's/} else if/if/' \
      -e 's/self.inner.push(MAIN_SEPARATOR_STR);/path.push(b\x27\/\x27);/' \
      -e 's/self.inner.push(path);/path.extend_from_slice(name);/'
    echo 'path }'
  } > "$out/join.rs"
  grep -Fq 'self._join(path.as_ref())' std/src/path.rs
  grep -Fq 'let mut buf = self.to_path_buf();' std/src/path.rs
  # Make the production resolve call and pinned Unix component traversal
  # operate on the same borrowed byte spelling. Linux has no path prefixes.
  awk '/^    fn resolve\(&mut self, input: &\[u8\]/,/^    }/' "$output" |
    sed '1d;$d;s/absolute(OsStr::from_bytes(input))/absolute(io, input, at_arg)/' > "$out/resolve.rs"
  cmp std/src/path.rs ${staticRustLibSrc}/std/src/path.rs
  # Keep the fixed standard source of the EmptyPath arm.
  sed -n '4147s/.*const_error!(io::ErrorKind::\(.*\), "\(.*\)"))/(Category::\1,b"\2".view())/p' \
    std/src/path.rs > "$out/empty-path.rs"
  take '4146,4150p' std/src/path.rs | sed \
    -e 's/path.as_os_str().is_empty()/path.is_empty()/' \
    -e 's/io::const_error!(io::ErrorKind::InvalidInput, "cannot make an empty path absolute")/ResolveError::EmptyPath/' \
    -e 's/sys::path::absolute(path)/absolute_unix(io, path, at_arg)/' > "$out/absolute-wrapper.rs"
  sha256sum --check --strict <<'HASHES'
  c71b6a705164319a85b8dd572d899dfbaf7ee39059025ae7ca49116c3690072e  std/src/sys/path/unix.rs
  HASHES
  # Leading '.' and repeated slash components disappear in the byte fold.
  # Start with the root component that std either emits or preinstalls.
  {
    echo '{'
    sed -n '30p;36,45p;53,55p;57p' std/src/sys/path/unix.rs | sed \
      -e 's/let mut normalized = if path.is_absolute()/let normalized = if is_absolute(path)/' \
      -e 's/path_os.starts_with(b"\/\/") \&\& !path_os.starts_with(b"\/\/\/")/has_double_root(path)/' \
      -e '/components.next();/d' \
      -e 's/PathBuf::from("\/\/")/copy_path(\&DOUBLE_ROOT)/' \
      -e 's/PathBuf::new()/copy_path(\&ROOT)/' \
      -e 's/env::current_dir()?/match io.current_dir() { Ok(cwd) => cwd, Err(error) => return Err(ResolveError::CurrentDirectory(error)), }/' \
      -e 's/normalized.extend(components);/let mut normalized = extend(normalized, path, at_arg);/' \
      -e 's/path_os.ends_with(b"\/")/path.last() == Some(\&b\x27\/\x27)/' \
      -e 's/normalized.push("");/normalized = join(normalized.as_slice(), \&[]);/'
    echo '}'
  } > "$out/absolute-unix.rs"
  take '783,788p' std/src/path.rs | sed \
    -e 's/self.path.iter().position(|b| self.is_sep_byte(\*b))/slash/' \
    -e 's/self\.path/path/g' \
    -e '/comp.len() + extra/i\        proof! { assert(comp@ =~= path@.take(first(path@))); }' \
    -e 's/unsafe { self.parse_single_component(comp) }/if component_bytes(comp).is_some() { Some(comp) } else { None }/' > "$out/front-component.rs"
  take '768,776p' std/src/path.rs | sed \
    -e '/if HAS_PREFIXES/d; /\/\/ the beginning/d; /\/\/ separately/d; /match comp {/d; /^        }$/d' \
    -e 's/b"\." => \(None\),.*/if comp.len() == 1 \&\& comp[0] == b\x27.\x27 { \1 }/' \
    -e 's/b"\.\." => \(.*\),/else if comp.len() == 2 \&\& comp[0] == b\x27.\x27 \&\& comp[1] == b\x27.\x27 { \1 }/' \
    -e 's/b"" => \(.*\),/else if comp.is_empty() { \1 }/' \
    -e 's/_ => .*,$/else { Some(Component::Normal(comp)) }/' > "$out/component-bytes.rs"
  sed -n '929s/self.path = \&self.path\[size..\];/path = \&path[size..]/p' std/src/path.rs > "$out/front-consume.rs"

  # Unix starts at StartDir and has no platform prefix. A forward projection
  # retains only that initial marker and the unconsumed byte slice.
  grep -Fq '            front: const { if HAS_PREFIXES { State::Prefix } else { State::StartDir } },' std/src/path.rs
  grep -Fxq 'pub const HAS_PREFIXES: bool = false;' std/src/sys/path/unix.rs
  sed -n '3246,3247p' std/src/path.rs | sed -e 's/Components {/Self { leading: true,/;s/self.as_u8_slice(),/path }/' > "$out/components-forward.rs"
  grep -Fq "            [b'.'] => true," std/src/path.rs
  grep -Fq "            [b'.', b, ..] => self.is_sep_byte(*b)," std/src/path.rs
  printf '%s\n' "path.len() > 0 && path[0] == b'.' && (path.len() == 1 || path[1] == b'/')" > "$out/component-leading-dot.rs"
  grep -Fq '    !path.is_empty() && is_sep_byte(path[0])' std/src/path.rs
  grep -Fq '                    if self.has_physical_root {' std/src/path.rs
  grep -Fq '                    } else if self.include_cur_dir() {' std/src/path.rs
  test "$(grep -c -F '                        self.path = &self.path[1..];' std/src/path.rs)" = 2

  grep -Fxq '        self.inner.as_encoded_bytes()' std/src/path.rs
  grep -Fxq '        self.as_encoded_bytes().eq(other.as_encoded_bytes())' std/src/ffi/os_str.rs
  grep -Fxq '        &self.as_inner().inner' std/src/os/unix/ffi/os_str.rs
  # The reverse cursor consumes one ordinary final component, then trims
  # empty and '.' components from its parent slice.
  take '796,801p' std/src/path.rs | sed \
    -e 's/self.path\[start\.\.\].iter().rposition(|b| self.is_sep_byte(\*b))/slash/' \
    -e 's/self\.path/path/g' \
    -e '/comp.len() + extra/i\        proof! { assert(comp@ =~= path@.skip(at)); }' \
    -e 's/unsafe { self.parse_single_component(comp) }/component_bytes(comp)/' > "$out/back-component.rs"
  sed -n '981s/self.path = \&self.path\[\.\.self.path.len() - size\];/\&path[..path.len() - size]/p' std/src/path.rs > "$out/back-consume.rs"
  # Rooted Unix paths have a one-byte StartDir and no prefix. The back
  # cursor starts in Body, so as_path trims only the right end.
  test "$(sed -n '2637p' std/src/path.rs)" = '        let comp = comps.next_back();'
  test "$(sed -n '3253p' std/src/path.rs)" = '            back: State::Body,'
  test "$(sed -n '734p' std/src/path.rs)" = '            comps.trim_right();'
  test "$(sed -n '993p' std/src/path.rs)" = '                        return Some(Component::RootDir);'
  take '981,984p' std/src/path.rs | sed -e 's/self\.path/path/g' -e 's/return comp;/return (path,comp);/' > "$out/next-back.rs"
  take '820,824p' std/src/path.rs | sed -e 's/self\.path/path/g' -e 's/return;/return (path,comp);/' > "$out/trim-right.rs"
  take '2638,2643p' std/src/path.rs | sed \
    -e 's/comp.and_then(|p| match p {/match component {/' \
    -e 's/Component::Normal(_) | Component::CurDir | Component::ParentDir/Some(Component::Normal(_) | Component::ParentDir)/' \
    -e 's/Some(comps.as_path())/Some(trim_parent(rest))/;s/})$/}/' > "$out/path-parent.rs"
  take '2703,2706p' std/src/path.rs | sed \
    -e 's/self.components().next_back().and_then(|p| match p {/match component {/' \
    -e 's/Component::Normal(p)/Some(Component::Normal(p))/;s/})$/}/' > "$out/path-name.rs"
  awk '/^    fn split\(&self\)/,/^    }/' "$output" | sed '1d;$d' | sed \
    -e 's/self.parent()?.as_os_str().as_bytes()/parent?/' \
    -e 's/self.file_name()?.as_bytes()/name?/' > "$out/split.rs"
  # DirBuilder defaults to nonrecursive creation. The Unix mode projection
  # preserves the u32 mode on both Linux ABIs.
  for rust in ${rustPlatform.rustLibSrc} ${staticRustLibSrc}; do
    cd "$rust/std/src"
    sha256sum --check --strict <<'HASHES'
  9d6d8134748d4fa301339478ed6fdeb5fa6f555d4c39a83d66aefbdf744f4054  fs.rs
  038fb0ad99eb2d21744410aa3fc9a6b99a4251fe0b978433f05dc0cd7cdde055  os/unix/fs.rs
  61f4ef3a4b679a38182e76634f96e551ef0b21b06c5695f36187f557d1efc232  sys/fs/unix.rs
  6f8b59e7841fcd20e24809e2f182b7120e4c2edff2917877e6de2a5cf5436a73  sys/helpers/small_c_string.rs
  6c706c9a79d6a6ca3870a605800d7a74ba98cf41764c12cd4538a37812bba6aa  sys/pal/unix/mod.rs
  4ac04298541758028422e9460960618d460d7ea1b9d627a34d7e224809ed452d  sys/io/error/unix.rs
  f61c893fce373f4234a7a304ec1314984857189040431ff9a415b6a55b9fe8dc  ../../core/src/io/error.rs
  41822cb262712d9657e6d600b1eda8b6203fabf051e9a468440c34312a6f6ccc  ../../alloc/src/io/error.rs
  39968a5edee5ecbe8bf38d38a87b6794e351076087c95483e1da083c8da0a19c  ../../core/src/num/uint_macros.rs
  HASHES
    grep -Fxq '        DirBuilder { inner: fs_imp::DirBuilder::new(), recursive: false }' fs.rs
    grep -Fxq '        if self.recursive { self.create_dir_all(path) } else { self.inner.mkdir(path) }' fs.rs
    grep -Fxq '        self.as_inner_mut().set_mode(mode);' os/unix/fs.rs
    grep -Fxq '        self.mode = mode as mode_t;' sys/fs/unix.rs
    grep -Fxq '        run_path_with_cstr(p, &|p| cvt(unsafe { libc::mkdir(p.as_ptr(), self.mode) }).map(|_| ()))' sys/fs/unix.rs
    grep -Fxq '    io::const_error!(io::ErrorKind::InvalidInput, "file name contained an unexpected NUL byte");' sys/helpers/small_c_string.rs
    grep -Fxq '        libc::EADDRINUSE => AddrInUse,' sys/io/error/unix.rs
    grep -Fxq '        libc::EEXIST => AlreadyExists,' sys/io/error/unix.rs
    grep -Fxq '        let custom = custom_owner_from_box(kind, error.into());' ../../alloc/src/io/error.rs
    grep -Fxq '        Error { repr: Repr::new_custom(custom) }' ../../core/src/io/error.rs
    grep -Fxq '            ErrorData::Custom(c) => c.error_ref().source(),' ../../core/src/io/error.rs
    grep -Fxq '            ErrorData::Custom(..) => None,' ../../core/src/io/error.rs
    grep -Fxq '            (0 as $SelfT).wrapping_sub(self)' ../../core/src/num/uint_macros.rs
  done
  sed -n '240s/if t.is_minus_one() { Err(io::Error::last_os_error()) } else { Ok(t) }/if word == -1 { Err(Error::Os(errno.unwrap())) } else { Ok(()) }/p' sys/pal/unix/mod.rs     > "$out/mkdir-cvt.rs"

  # Each libc selects mkdir on x86-64 and mkdirat with AT_FDCWD on aarch64.
  abi=${vendor}/linux-raw-sys-0.12.1/src
  mkdir_at=$(sed -n 's/^pub const __NR_mkdirat: u32 = \([0-9]*\);$/\1/p' "$abi/aarch64/general.rs")
  mkdir=$(sed -n 's/^pub const __NR_mkdir: u32 = \([0-9]*\);$/\1/p' "$abi/x86_64/general.rs")
  cwd=$(sed -n 's/^pub const AT_FDCWD: i32 = \(-[0-9]*\);$/\1/p' "$abi/aarch64/general.rs")
  test -n "$mkdir_at" && test -n "$mkdir" && test -n "$cwd"
  ! grep -q '^pub const __NR_mkdir:' "$abi/aarch64/general.rs"
  for arch in aarch64 x86_64; do
    for errno in EEXIST EADDRINUSE; do
      value=$(sed -n "s/^pub const $errno: u32 = \([0-9]*\);$/\1/p" "$abi/$arch/errno.rs")
      name=$(printf '%s' "$errno" | tr A-Z a-z)
      if test -f "$out/mkdir-$name.rs"; then
        test "$value" = "$(cat "$out/mkdir-$name.rs")"
      else
        printf '%s\n' "$value" > "$out/mkdir-$name.rs"
      fi
    done
  done

  cd "$TMPDIR"
  tar --use-compress-program=${xz.bin}/bin/xz -xf ${gnuSrc} --strip-components=1 --wildcards     '*/sysdeps/unix/sysv/linux/mkdir.c'
  hash='20ae2018b03a7b33b5e9cd9653d3fb01bbd5e77f8fb35194a10cc738996455d1'
  printf '%s  %s\n' "$hash" sysdeps/unix/sysv/linux/mkdir.c | sha256sum --check --strict
  hash='aa13e56b7ae22dd7f7987091189dd144d2c5569cd324a356d9c488fc366a09c6'
  printf '%s  %s\n' "$hash" ${muslSrc}/src/stat/mkdir.c | sha256sum --check --strict
  sed -n "30s/return INLINE_SYSCALL_CALL (mkdirat, AT_FDCWD, path, mode);/Request { opcode:$mkdir_at, base:Some($cwd), mode }/p"     sysdeps/unix/sysv/linux/mkdir.c > "$out/mkdir-gnu-aarch64.rs"
  sed -n "28s/return INLINE_SYSCALL_CALL (mkdir,  path, mode);/Request { opcode:$mkdir, base:None, mode }/p"     sysdeps/unix/sysv/linux/mkdir.c > "$out/mkdir-gnu-x86_64.rs"
  sed -n "10s/return syscall(SYS_mkdirat, AT_FDCWD, path, mode);/Request { opcode:$mkdir_at, base:Some($cwd), mode }/p"     ${muslSrc}/src/stat/mkdir.c > "$out/mkdir-musl-aarch64.rs"
  sed -n "8s/return syscall(SYS_mkdir, path, mode);/Request { opcode:$mkdir, base:None, mode }/p"     ${muslSrc}/src/stat/mkdir.c > "$out/mkdir-musl-x86_64.rs"
  # Refine the fastrand sampler under an arbitrary initial seed.
  cd ${vendor}/fastrand-2.5.0
  sha256sum --check --strict <<'HASHES'
  858da6a3831589762ec2214df3f8e8b09a1262708fb08072f1cf13c1260d6ce1  src/lib.rs
  f14c504601f9273bf6fa49621cc9dad2329092fd87d35fe8963e55d99f597de2  src/global_rng.rs
  HASHES
  grep -Fxq '        try_with_rng(Rng::fork).unwrap_or_else(|_| Rng::with_seed(0x4d595df4d0f33173))' src/global_rng.rs
  grep -Fxq 'tempfile = { version = "3.27", default-features = false, optional = true }' ${../Cargo.toml}
  grep -Fxq 'tempfile = { version = "3.27", default-features = false }' ${../Cargo.toml}
  sed -n '152s/.*= \(.*\);/\1/p' src/lib.rs > "$out/rng-step.rs"
  sed -n '153s/.*= \(.*\);/\1/p' src/lib.rs > "$out/rng-mix.rs"
  sed -n '231p' src/lib.rs > "$out/rng-high.rs"
  {
    echo 'verus_exec_expr!({'
    sed -n '155,156p' src/lib.rs | sed 's/self\.0/(*state)/g;s/WY_CONST_0/STEP/'
    cat <<'PROOF'
    let other = s ^ MIX;
    proof {
        assert((s as int) * (other as int) <= (u64::MAX as int) * (u64::MAX as int)) by(nonlinear_arith)
            requires 0 <= s <= u64::MAX, 0 <= other <= u64::MAX;
    }
  PROOF
    sed -n '157,158p' src/lib.rs | sed 's/u128::from(s)/(s as u128)/;s/u128::from(s \^ WY_CONST_1)/(other as u128)/'
    echo '})'
  } > "$out/rng-gen.rs"
  {
    echo 'verus_exec_expr!({'
    sed -n '189,193p' src/lib.rs | sed 's/self.gen_u64()/gen_u64(state)/;s/n.wrapping_neg()/0u64.wrapping_sub(n)/'
    cat <<'PROOF'
            proof {
                assert(0u64.wrapping_sub(62) % 62 == 16) by(compute);
                assert(t == 16);
            }
            while lo < t
                invariant n == 62, t == 16, hi < n, lo == mixed(*state).wrapping_mul(n),
                decreases distance(*state),
            {
                let ghost before = *state;
                proof {
                    accept_one(before);
                    approaches_one(before);
                }
  PROOF
    sed -n '195,200p' src/lib.rs | sed 's/self.gen_u64()/gen_u64(state)/'
    echo '})'
  } > "$out/rng-mod.rs"
  grep -Fxq '                Bound::Included(&x) => x,' src/lib.rs
  grep -Fxq '                Bound::Excluded(&x) => x.checked_sub(1).unwrap_or_else(panic_empty_range),' src/lib.rs
  grep -Fxq '        gen_mod_u64,' src/lib.rs
  take '281,282p' src/lib.rs | sed 's/self\.\$mod(len as \$unsigned_t as _) as \$t/gen_mod_u64(state, len as u64) as usize/' > "$out/rng-range.rs"
  {
    echo '{'
    sed -n '565,571p' src/lib.rs | sed \
      -e 's/iter.len()/alphabet.len()/;s/self.usize(0..len)/usize_index(state, len)/;s/iter.nth(index)/Some(alphabet[index])/'
    echo '}'
  } > "$out/rng-choice.rs"
  bytes=$(sed -n '335s/.*b"\([^"]*\)";/\1/p' src/lib.rs | tr -d '\n' | od -An -v -tu1)
  set -- $bytes
  test "$#" = 62
  alphabet=$(printf '%s, ' "$@")
  printf '[%s]\n' "$alphabet" > "$out/rng-alphabet.rs"
  {
    printf 'verus_proof_expr!({ assert(ALPHABET@ == seq![%s]);\n' "$alphabet"
    printf '  assert(i == 0'
    for index in $(seq 1 61); do printf ' || i == %s' "$index"; done
    printf '); })\n'
  } > "$out/rng-alphabet-proof.rs"
  sed -n '336p' src/lib.rs | sed 's/\*self.choice(CHARS).unwrap() as char/choice(state, \&ALPHABET).unwrap()/' > "$out/rng-byte.rs"
  for file in "$out"/*.rs; do test -s "$file"; done
''
