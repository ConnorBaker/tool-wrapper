{
  runCommand,
  rustPlatform,
  staticRustLibSrc,
  muslSrc,
}:
runCommand "rust-linux-exec-tail" { } ''
  cat > expected <<'HASHES'
  1c0f874f1835e5befa6e8bdd65450903f475248b525d3b7b5e1ce861311a21d0  sys/process/unix/unix.rs
  44b7650a8fba666cd49bcf6af7e34c28a53bb0a49c2c6730f9516989db703bbd  sys/process/unix/common.rs
  bdb7c2b35e531e63075cf71948872388a90589aa3b40fbe2788a13c0e5c8d9d1  os/unix/process.rs
  6c706c9a79d6a6ca3870a605800d7a74ba98cf41764c12cd4538a37812bba6aa  sys/pal/unix/mod.rs
  ff3d8dab421d35123cce1a8fc54e579ed9f5a13b55f34c39d92be9371394e426  rt.rs
  68a9ad768fb1e8a6c33db1581e84e5c89ba994077119ef6dbde04fbf130046d2  sys/args/unix.rs
  4707bb7cb940f1978e7dd535f6dc862baabade4e67dc4440435b8517c3ca91e3  env.rs
  HASHES
  for source in ${rustPlatform.rustLibSrc} ${staticRustLibSrc}; do
    (cd "$source/std/src" && sha256sum --check) < expected
  done
  cd ${staticRustLibSrc}/std/src
  mkdir -p "$out"
  reader=sys/process/unix/unix.rs
  # Linux, the default SIGPIPE policy, and the shim's inherited configuration
  # specialize do_exec. Model signal and errno together and index the hooks.
  sed -n '373s/let ret = sys::signal(libc::SIGPIPE, libc::SIG_DFL);/io.reset_pipe()/p' "$reader" > "$out/reset.rs"
  sed -n '389s/callback()?;/io.callback(index)/p' "$reader" > "$out/callback.rs"
  # Here Ok represents non-returning replacement, and Err the observed errno.
  sed -n '413s/libc::execvp(self.get_program_cstr().as_ptr(), self.get_argv().as_ptr());/musl_execvp(io, program, argv, environment)/p' "$reader" > "$out/exec.rs"

  # Replace the C-string pointer and Unix OsString by their byte views.
  reader=sys/args/unix.rs
  {
    echo '{'
    sed -n '30s/unsafe { argv.offset(i).read() }/\&argv[i]/p' "$reader"
    sed -n '42,53p' "$reader" | sed -e 's/ptr.is_null()/ptr.is_none()/' -e 's/break;/return vec;/'
    sed -n '57,58p' "$reader" | sed \
      -e 's/unsafe { CStr::from_ptr(ptr) }/ptr.as_ref().unwrap()/' \
      -e 's/OsStringExt::from_vec(cstr.to_bytes().to_vec())/copy_word(cstr)/'
    echo '}'
  } > "$out/args.rs"

  # The installed pass-through supplies an absolute, NUL-free path. Preserve
  # the slash test and the execve operands in musl's direct-path branch.
  cd "$TMPDIR"
  reader=${muslSrc}/src/process/execvp.c
  echo "7598e894f65360b1a01e00c12d630e2b6c85147f923027fc032ab55cb9c34d78  $reader" | sha256sum --check
  awk '/if \(strchr\(file,/{print;getline;print}' "$reader" > direct-path
  cmp direct-path <(printf "\tif (strchr(file, '\\057'))\n\t\treturn execve(file, argv, envp);\n")
  grep -Fx '	return __execvpe(file, argv, __environ);' "$reader" >/dev/null
  {
    echo '{'
    sed -e '1s/if (strchr(file, .*))$/if program.contains(\&b\x27\/\x27) {/' \
      -e '2s/return execve(file, argv, envp);/return io.execve(program, argv, environment);/' direct-path
    echo '}'
    echo 'unreachable!()'
    echo '}'
  } > "$out/musl.rs"
  for fragment in reset callback exec musl args; do
    test -s "$out/$fragment.rs"
  done
''
