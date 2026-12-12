{
  runCommand,
  rustPlatform,
  gnuSrc,
  muslSrc,
  vendor,
  xz,
  staticRustLibSrc,
}:
runCommand "public-file-helpers" { } ''
  mkdir -p "$out"
  files=${../src/files.rs}
  paths=${../src/path_prefix_map.rs}
  body() {
    awk -v start="$2" -v end="$3" '$0 ~ start {active=1; next} active && $0 ~ end {exit} active {print}' "$1"
  }
  emit() {
    { echo 'verus_exec_expr!({'; body "$1" "$2" "$3"; echo '})'; } > "$out/$4.rs"
  }
  emit "$files" '^pub fn mapped_working_directory[(]' '^}$' mapped
  emit "$files" '^pub fn same_file[(]' '^}$' same
  emit "$files" '^pub fn special_file[(]' '^}$' special
  emit "$paths" '^    fn identity[(]' '^    }$' identity
  emit "$paths" '^pub[(]crate[)] fn working_directory[(]' '^}$' directory

  sed -i 's/env::current_dir()/cwd_source.current_dir()/;
    s/crate::path_prefix_map::working_directory(paths, cwd.as_os_str().as_bytes())/working_directory(paths, \&cwd, status)/;
    s/\.map(|path| PathBuf::from(OsString::from_vec(path)))//' "$out/mapped.rs"
  sed -i 's/    remap::working_directory(\&paths.0, cwd, \&mut Directories)/    remap::working_directory(\&paths.0, cwd, status)/' "$out/directory.rs"
  sed -i 's/crate::file_identity::Entry::follow(path)/self.stat(path)/' "$out/identity.rs"
  sed -i 's/Entry::follow(path.as_os_str().as_bytes())/status.stat(path)/;
    s/|info| \(.*\)info.regular/|info: Entry| -> (r: bool) ensures r == !info.regular, { \1info.regular }/' "$out/special.rs"

  for source in ${rustPlatform.rustLibSrc} ${staticRustLibSrc}; do
    cd "$source/std/src"
    grep -Fxq '    paths_imp::getcwd()' env.rs
    printf '%s\n' 'dbdc98f62b05aa10fe4a4247f9488495368384ffabcc2ab815c1bd8641b4ea08  sys/paths/unix.rs' | sha256sum --check --strict
  done

  # Use the initialized C-string prefix as the returning libc observation.
  sed -n '/^#\[cfg(not(target_os = "espidf"))\]$/,+28p' sys/paths/unix.rs | \
    awk '/^pub fn getcwd\(/{active=1} active { print } active && /^}$/ { exit }' > "$TMPDIR/getcwd"
  sed -n 's/^    let mut buf = Vec::with_capacity(\(.*\));$/self.kernel.allocate(\1)/p' "$TMPDIR/getcwd" > "$out/cwd-initial.rs"
  sed -n 's/^                if error.raw_os_error() != Some(libc::\([A-Z_]*\)) {/error != \1/p' "$TMPDIR/getcwd" > "$out/cwd-terminal.rs"
  sed -n 's/^            buf.reserve(\(.*\));/self.kernel.grow(capacity, \1)/p' "$TMPDIR/getcwd" > "$out/cwd-grow.rs"
  grep -Fxq '            if !libc::getcwd(ptr, buf.capacity()).is_null() {' "$TMPDIR/getcwd"
  grep -Fxq '                let len = CStr::from_ptr(buf.as_ptr() as *const libc::c_char).to_bytes().len();' "$TMPDIR/getcwd"
  grep -Fxq '                buf.set_len(len);' "$TMPDIR/getcwd"
  grep -Fxq '                return Ok(PathBuf::from(OsString::from_vec(buf)));' "$TMPDIR/getcwd"
  grep -Fxq '                    return Err(error);' "$TMPDIR/getcwd"
  grep -Fxq '            let cap = buf.capacity();' "$TMPDIR/getcwd"
  grep -Fxq '            buf.set_len(cap);' "$TMPDIR/getcwd"
  bash ${./current-directory.sh} ${gnuSrc} ${muslSrc} ${vendor} ${xz.bin}/bin/xz "$out" ${./cwd-ancestors.sh}
  # CStr obtains the initialized length, then std retains only its byte prefix.
  grep -Fxq '        unsafe { slice::from_raw_parts(bytes.as_ptr(), bytes.len() - 1) }' ../../core/src/ffi/c_str.rs
  echo 'verus_exec_expr!({ bytes.pop(); bytes })' > "$out/cwd-strip-nul.rs"
  for fragment in "$out"/cwd-*.rs; do test -s "$fragment"; done
''
