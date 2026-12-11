{
  runCommand,
  rustPlatform,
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
  sed -i 's/std::fs::metadata(std::ffi::OsStr::from_bytes(path))/self.stat(path)/;
    s/crate::files::file_identity/file_identity/' "$out/identity.rs"
  sed -i 's/fs::metadata(path)/status.stat(path)/;
    s/|info| \(.*\)info.is_file()/|info: Stat| -> (r: bool) ensures r == !regular(\&info), { \1is_file(\&info) }/' "$out/special.rs"

  # The std functions pass through these requests on the pinned Unix source.
  for source in ${rustPlatform.rustLibSrc} ${staticRustLibSrc}; do
    cd "$source/std/src"
    grep -Fxq '    paths_imp::getcwd()' env.rs
    grep -Fxq '    fs_imp::metadata(path.as_ref()).map(Metadata)' fs.rs
    grep -Fxq '    with_native_path(path, &imp::stat)' sys/fs/mod.rs
    grep -Fxq '        self.file_type().is_file()' fs.rs
    grep -Fxq '        self.0.is_file()' fs.rs
    printf '%s\n' 'dbdc98f62b05aa10fe4a4247f9488495368384ffabcc2ab815c1bd8641b4ea08  sys/paths/unix.rs' | sha256sum --check
    body sys/fs/unix.rs '^pub fn stat[(]' '^}$' > "$TMPDIR/stat"
    grep -Fxq '            libc::AT_FDCWD,' "$TMPDIR/stat"
    grep -Fxq '            libc::AT_STATX_SYNC_AS_STAT,' "$TMPDIR/stat"
    grep -Fxq '    cvt(unsafe { stat64(p.as_ptr(), &mut stat) })?;' "$TMPDIR/stat"
    if grep -Fq SYMLINK_NOFOLLOW "$TMPDIR/stat"; then exit 1; fi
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
  for fragment in "$out"/cwd-*.rs; do test -s "$fragment"; done
''
