{
  runCommand,
  rustPlatform,
  staticRustLibSrc,
  muslSrc,
  src,
}:
runCommand "rust-linux-exec-tail" { } ''
  cat > expected <<'HASHES'
  1c0f874f1835e5befa6e8bdd65450903f475248b525d3b7b5e1ce861311a21d0  sys/process/unix/unix.rs
  44b7650a8fba666cd49bcf6af7e34c28a53bb0a49c2c6730f9516989db703bbd  sys/process/unix/common.rs
  da58be83d8e01123bcac5016a9764db12f578d02ce6c49879cc148ab1216ef7a  sys/process/unix/common/cstring_array.rs
  60b9f8098002b5388531f67e305637ce22b05b8b7e9388c2a93ddca542645f3b  process.rs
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

  # Interpret a C-string pointer as its owned string, and a null pointer as
  # None. Keep the updates to both occupied slots and the null terminator.
  block() { echo '{'; sed -n "$1" "$reader"; echo '}'; }
  reader=sys/process/unix/common/cstring_array.rs
  block '18,20p' | sed 's/ptr::null()/None/' > "$out/array_new.rs"
  block '25,27p' | sed 's/let ptr = \&mut self.ptrs\[\.\.argc\]\[index\];/if index >= argc { unreachable!() }/; s/let old = mem::replace(ptr, item.into_raw());/self.ptrs.set(index, Some(item));/' > "$out/array_write.rs"
  block '37,43p' | sed 's/ptr::null()/None/; s/self.ptrs\[argc\] = item.into_raw();/self.ptrs.set(argc, Some(item));/' > "$out/array_push.rs"

  reader=sys/process/unix/common.rs
  block '165,189p' | sed \
    -e '/let program_kind =/d; /program_kind,/d' \
    -e 's/args.push(program.clone());/args.push(copy_word(\&program));/' \
    -e 's/env: Default::default(),/env_unchanged: true,/' \
    -e '/cfg(target_os = "linux")/d; /create_pidfd: false/d' > "$out/command_new.rs"
  block '193,195p' > "$out/command_arg0.rs"
  block '199,200p' > "$out/command_arg.rs"
  block '323p' > "$out/register.rs"
  # These public method calls select the extracted native implementation.
  grep -Fxq '        Command { inner: imp::Command::new(program.as_ref()) }' process.rs
  grep -Fxq '        self.inner.arg(arg.as_ref());' process.rs
  grep -Fxq '        self.as_inner_mut().set_arg_0(arg.as_ref());' os/unix/process.rs
  grep -Fxq '        self.as_inner_mut().exec(sys::process::Stdio::Inherit)' os/unix/process.rs
  grep -Fxq '        self.as_inner_mut().pre_exec(Box::new(f));' os/unix/process.rs

  # The same command builder runs for the binary and the library. Interpret
  # the observed Restore setting as the native captured caller hook and the
  # inherited owners as the empty set for this specific executable.
  reader=${src}/src/process/command_words.rs
  {
    echo '{'
    awk '/^    let mut command = C::create\(vendor\);$/{left=4} left{print;left--}' "$reader" | sed \
      -e 's/C::create(vendor)/Command::new(program)/' \
      -e 's/command.arg0(argv0)/command.set_arg_0(first)/' \
      -e 's/command.inherit(inputs)/command.inherit_empty()/'
    echo 'command'
    echo '}'
  } > "$out/build_command.rs"
  sed -n '/^    for word in words {$/,+1p' "$reader" | sed -n '2s/command.argument(word)/command.arg(\&tail[index])/; 2s/;$//p' > "$out/append_word.rs"
  grep -Fxq '        Command::new(OsStr::from_bytes(program))' ${src}/src/process.rs
  grep -Fxq '        CommandExt::arg0(self, OsStr::from_bytes(word));' ${src}/src/process.rs
  grep -Fxq '        state.restore(self);' ${src}/src/process.rs
  grep -Fxq '        inputs.attach(self);' ${src}/src/process.rs
  grep -Fxq '        self.arg(OsStr::from_bytes(word));' ${src}/src/process.rs
  grep -Fxq '        InputFiles::default()' ${src}/src/process/invocation.rs
  grep -Fxq '        caller::needs_restore(self).then_some(move || caller::restore(&mut Restore, self))' ${src}/src/process/invocation.rs
  grep -Fxq '    if !files.is_empty() {' ${src}/src/files/inheritance.rs
  reader=${src}/src/process/invocation.rs
  {
    echo '{'
    sed -n '/pub fn restore(self, command: &mut Command) {$/,/^    }$/p' "$reader" | sed '1d; $d' | sed \
      -e 's/self.restore_hook()/restore_hook(state)/' \
      -e 's/unsafe { command.pre_exec(hook) }/self.register(hook)/'
    echo '}'
  } > "$out/caller_hook.rs"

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
  for fragment in reset callback exec musl args array_new array_write array_push command_new command_arg0 command_arg register build_command append_word caller_hook; do
    test -s "$out/$fragment.rs"
  done
''
