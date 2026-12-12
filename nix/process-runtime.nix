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
  7f3844cdb47f284e399161b65d05ae314a6764a566e9ef46733762704418ae69  sys/process/env.rs
  60b9f8098002b5388531f67e305637ce22b05b8b7e9388c2a93ddca542645f3b  process.rs
  9d6d8134748d4fa301339478ed6fdeb5fa6f555d4c39a83d66aefbdf744f4054  fs.rs
  a41beffcf2ecd2b331c71cc7d6d2e7ca18f85e613106abee770821dd0e53be14  path.rs
  beea876a1583b502268458d5ed9f967d6380f38845c4b316f38cbd07c53bfe0d  sys/fs/mod.rs
  61f4ef3a4b679a38182e76634f96e551ef0b21b06c5695f36187f557d1efc232  sys/fs/unix.rs
  bdb7c2b35e531e63075cf71948872388a90589aa3b40fbe2788a13c0e5c8d9d1  os/unix/process.rs
  6c706c9a79d6a6ca3870a605800d7a74ba98cf41764c12cd4538a37812bba6aa  sys/pal/unix/mod.rs
  ff3d8dab421d35123cce1a8fc54e579ed9f5a13b55f34c39d92be9371394e426  rt.rs
  68a9ad768fb1e8a6c33db1581e84e5c89ba994077119ef6dbde04fbf130046d2  sys/args/unix.rs
  dc756711ec75fcd0e1ae97169d2481d2cf617f39262784411f450c482f90502a  sys/args/common.rs
  5db4bdbca5facd9f5df12a17709ca0e7df82acd462bf6e117106752f559f84b3  os/unix/ffi/os_str.rs
  918a4e12fdb6786d3ec600dd4b699230b640889f4e5ef4b56671772107f42a40  ../../core/src/ffi/c_str.rs
  4707bb7cb940f1978e7dd535f6dc862baabade4e67dc4440435b8517c3ca91e3  env.rs
  93d0ca8a08d7b5ea9abb86c6bd88068ee878b4e2ba4dd59e0a400756d5e2065d  sys/env/unix.rs
  8d536b8de3d2c94ec256208eec6a70f8e3cda0da98a64c797a57c9eaab43080b  sys/process/unix/mod.rs
  HASHES
  for source in ${rustPlatform.rustLibSrc} ${staticRustLibSrc}; do
    (cd "$source/std/src" && sha256sum --check --strict) < expected
  done
  cd ${staticRustLibSrc}/std/src
  mkdir -p "$out"
  block() { echo '{'; sed -n "$1" "$reader"; echo '}'; }
  reader=sys/process/unix/unix.rs
  # Linux, the default SIGPIPE policy, and the shim's inherited configuration
  # specialize do_exec. Model signal and errno together and index the hooks.
  sed -n '373s/let ret = sys::signal(libc::SIGPIPE, libc::SIG_DFL);/io.reset_pipe()/p' "$reader" > "$out/reset.rs"
  block '373,376p' | sed \
    -e 's/sys::signal(/kernel.signal(/' \
    -e 's/io::Error::last_os_error()/last_error(kernel)/' > "$out/raw_reset.rs"
  sed -n '389s/callback()?;/io.callback(index)/p' "$reader" > "$out/callback.rs"
  # Here Ok represents non-returning replacement, and Err the observed errno.
  sed -n '413s/libc::execvp(self.get_program_cstr().as_ptr(), self.get_argv().as_ptr());/musl_execvp(io, program, argv, address, environment)/p' "$reader" > "$out/exec.rs"
  sed -n '414s/Err(io::Error::last_os_error())/native_invocation::last_error(kernel)/p' "$reader" > "$out/return-exec-error.rs"

  # Interpret a C-string pointer as its owned string, and a null pointer as
  # None. Keep the updates to both occupied slots and the null terminator.
  reader=sys/process/unix/common/cstring_array.rs
  block '18,20p' | sed 's/ptr::null()/None/' > "$out/array_new.rs"
  block '25,27p' | sed 's/let ptr = \&mut self.ptrs\[\.\.argc\]\[index\];/if index >= argc { unreachable!() }/; s/let old = mem::replace(ptr, item.into_raw());/self.ptrs.set(index, Some(item));/' > "$out/array_write.rs"
  block '37,43p' | sed 's/ptr::null()/None/; s/self.ptrs\[argc\] = item.into_raw();/self.ptrs.set(argc, Some(item));/' > "$out/array_push.rs"
  test "$(sed -n '47p' "$reader")" = '    pub fn as_ptr(&self) -> *const *const c_char {'
  test "$(sed -n '48p' "$reader")" = '        self.ptrs.as_ptr()'
  test "$(sed -n '49p' "$reader")" = '    }'

  reader=sys/process/unix/common.rs
  # Keep the pinned fallback literal and sticky flag assignment even for
  # caller-supplied Unix strings that CString::new rejects.
  sed -n '/^fn os2c(/,/^}$/p' "$reader" | sed -e '1c{' \
    -e 's/CString::new(s.as_bytes()).unwrap_or_else(|_e| {/match c_string(bytes) { Ok(word) => word, Err(_e) => {/' \
    -e 's/c"\([^"]*\)"\.to_owned()/copy_word(b"\1")/;s/^    })$/    } }/' > "$out/os2c.rs"
  block '165,189p' | sed \
    -e '/let program_kind =/d; /program_kind,/d' \
    -e 's/args.push(program.clone());/args.push(copy_word(\&program));/' \
    -e '/^[[:space:]]*program,$/c\            line: CommandLine { program, args },' \
    -e '/^[[:space:]]*args,$/d' \
    -e 's/env: Default::default(),/env_clear: false, env_modified: false,/' \
    -e '/cfg(target_os = "linux")/d; /create_pidfd: false/d' > "$out/command_new.rs"
  block '193,195p' | sed 's/self.args/self.line.args/' > "$out/command_arg0.rs"
  block '199,200p' | sed 's/self.args/self.line.args/' > "$out/command_arg.rs"
  block '323p' > "$out/register.rs"
  block '362,372p' > "$out/setup_io.rs"
  block '343,344p' | sed 's/self.env.capture_if_changed()/self.capture_if_changed()/; s/maybe_env.map(|env| construct_envp(env, \&mut self.saw_nul))/maybe_env/' > "$out/capture_env.rs"
  reader=sys/process/env.rs
  block '42p' | sed 's/self.clear/self.env_clear/; s/self.vars.is_empty()/!self.env_modified/' > "$out/env_unchanged.rs"
  block '46p' | sed 's/Some(self.capture())/Some(())/' > "$out/env_capture.rs"
  # The only File effect in this source fragment requires an explicit or
  # redirected standard stream. In the inherited branch, no pipe is opened.
  reader=sys/process/unix/common.rs
  block '405p' | sed 's/Stdio::Inherit => //; s/)),/))/' > "$out/inherited_stdio.rs"
  reader=sys/process/unix/unix.rs
  block '230,236p' | sed \
    -e 's/if self.saw_nul()/if self.saw_nul/' \
    -e 's/return io::const_error!(ErrorKind::InvalidInput, \("[^"]*"\));/return Err(SetupError::InvalidInput(\1));/' \
    -e 's/match self.setup_io(default, true) {/let (ours, theirs) = self.setup_io(default, true)?; Ok((envp, ours, theirs))/' > "$out/exec_setup.rs"
  # The public spawn returns before standard stream setup, posix_spawn or fork
  # on a bad word, including when the command has no hooks.
  block '62,69p' | sed -e 's/let envp/let _envp/;s/self.saw_nul()/self.saw_nul/' \
    -e 's/return Err(io::const_error!(/return Some(SetupError::InvalidInput(/; /ErrorKind::InvalidInput,/d' \
    -e '/^}$/i\        None' > "$out/spawn_guard.rs"
  # CStr borrows expose the owned bytes preceding the implicit terminator.
  # The array iterator excludes the terminal null pointer; get_args skips argv[0].
  reader=sys/process/unix/common/cstring_array.rs
  sed -n '/CStringIter { iter: self.ptrs\[/s/.*self.ptrs\[\.\.\(self.ptrs.len() - 1\)\].*/vstd::slice::slice_subrange(self.ptrs.as_slice(),0, \1)/p' "$reader" > "$out/word_slots.rs"
  grep -Fxq '        self.iter.next().map(|&p| unsafe { CStr::from_ptr(p) })' "$reader"
  reader=sys/process/unix/common.rs
  block '258,262p' | sed 's/self.args.iter()/self.line.args.words().iter()/;s/CommandArgs { iter }/iter/' > "$out/argument_iter.rs"
  sed -n '/^    pub fn get_program(&self) -> &OsStr {$/,/^    }$/p' "$reader" | sed '1d;$d;s/OsStr::from_bytes(self.program.as_bytes())/self.line.get_program_cstr()/' > "$out/program_word.rs"
  sed -n '/^    pub fn get_program_cstr(/,/^    }$/p' "$reader" | sed '1d;$d;s/\&self.program/self.program.as_slice()/' > "$out/exec-program.rs"
  sed -n '/^    pub fn get_argv(/,/^    }$/p' "$reader" | sed '1d;$d' > "$out/exec-argv.rs"
  grep -Fxq '        self.iter.next().map(|cs| OsStr::from_bytes(cs.to_bytes()))' "$reader"
  grep -Fxq '        CommandArgs { inner: self.inner.get_args() }' process.rs
  # These public method calls select the extracted native implementation.
  grep -Fxq '        Command { inner: imp::Command::new(program.as_ref()) }' process.rs
  grep -Fxq '        self.inner.get_program()' process.rs
  grep -Fxq '        OsStr::from_bytes(self.program.as_bytes())' sys/process/unix/common.rs
  grep -Fxq '        self.inner.arg(arg.as_ref());' process.rs
  grep -Fxq '        self.as_inner_mut().set_arg_0(arg.as_ref());' os/unix/process.rs
  grep -Fxq '        self.as_inner_mut().exec(sys::process::Stdio::Inherit)' os/unix/process.rs
  grep -Fxq '        self.as_inner_mut().pre_exec(Box::new(f));' os/unix/process.rs

  # Bind the real shim entry and the public argument iterator to the original
  # argument storage used by the pinned copy loop below.
  entry_src=${src}/src/process/invocation.rs
  # These adapters are projected as a single effect. Check the entire body.
  single_call() {
    test "$(sed -n "/^    fn $1/,/^    }$/p" "$reader" | sed '1d;$d')" = "        $2" ||
      { echo "unexpected adapter body: $1 in $reader" >&2; exit 1; }
  }
  test "$(sed -n '/^fn main() -> ExitCode {$/,/^}$/p' ${src}/src/bin/tool-wrapper.rs)" = 'fn main() -> ExitCode {
      wrap_tool!(@forward)
  }'
  test "$(sed -n '/^    (@forward) => {$/,/^    };$/p' ${src}/src/lib.rs)" = '    (@forward) => {
          $crate::wrap_tool!(@initialize $crate::process::forward_main())
      };'
  reader=$entry_src
  test "$(sed -n '/^fn original_arguments()/,/^}$/p' "$reader")" = 'fn original_arguments() -> Original {
      Original(env::args_os())
  }'
  single_call 'next(' 'self.0.next().map(OsString::into_vec)'
  single_call 'arguments(' 'original_arguments()'
  single_call 'installed_executable(' 'executable()'
  single_call 'caller_state(' 'caller_state()'
  single_call 'unprepared(' 'InputFiles::default()'
  single_call 'label(' 'self.0 = Cow::Owned(OsStr::from_bytes(name).to_owned());'
  single_call 'restore_hook(' 'caller::needs_restore(self).then_some(move || caller::restore(&mut Restore, self))'
  grep -Fxq '    ArgsOs { inner: sys::args::args() }' env.rs
  grep -Fxq '    let (argc, argv) = imp::argc_argv();' sys/args/unix.rs
  grep -Fxq '        ARGC.store(argc, Ordering::Relaxed);' sys/args/unix.rs
  grep -Fxq '        ARGV.store(argv as *mut _, Ordering::Relaxed);' sys/args/unix.rs
  grep -Fxq '        let argv = ARGV.load(Ordering::Relaxed);' sys/args/unix.rs
  grep -Fxq '        let argc = if argv.is_null() { 0 } else { ARGC.load(Ordering::Relaxed) };' sys/args/unix.rs

  source ${./original-arguments.sh}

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
  reader=${src}/src/process.rs
  single_call 'create(' 'Command::new(OsStr::from_bytes(program))'
  single_call 'arg0(' 'CommandExt::arg0(self, OsStr::from_bytes(word));'
  single_call 'restore(&mut self, state:' 'state.restore(self);'
  single_call 'inherit(' 'inputs.attach(self);'
  single_call 'argument(' 'self.arg(OsStr::from_bytes(word));'
  single_call 'exec(' 'command.exec()'
  grep -Fxq '    if !files.is_empty() {' ${src}/src/files/inheritance.rs
  reader=${src}/src/process/invocation.rs
  {
    echo '{'
    sed -n '/pub fn restore(self, command: &mut Command) {$/,/^    }$/p' "$reader" | sed '1d; $d' | sed \
      -e 's/self.restore_hook()/restore_hook(state)/' \
      -e 's/unsafe { command.pre_exec(hook) }/self.register(hook)/'
    echo '}'
  } > "$out/caller_hook.rs"

  # Interpret readlink's raw output pointer as the bytes initialized in the
  # supplied capacity. PathBuf and OsString preserve their Unix byte view.
  test "$(sed -n '/^fn executable()/,/^}$/p' "$reader")" = 'fn executable() -> io::Result<PathBuf> {
      fs::read_link("/proc/self/exe")
  }'
  sed -n 's/    fs::read_link(\("\/proc\/self\/exe"\))/b\1/p' "$reader" > "$out/self_exe.rs"
  grep -Fxq '    fs_imp::read_link(path.as_ref())' fs.rs
  grep -Fxq '    with_native_path(path, &imp::readlink)' sys/fs/mod.rs
  reader=sys/fs/unix.rs
  sed -n '1910s/let mut buf = Vec::with_capacity(256);/io.capacity(256)/p' "$reader" > "$out/link_capacity.rs"
  block '1913,1918p' | sed \
    -e '/let buf_read =/d' \
    -e 's/cvt(unsafe { libc::readlink(p, buf.as_mut_ptr() as \*mut _, buf.capacity()) })? as usize;/io.read_link(p, capacity)/' \
    -e '/unsafe {$/,+2d' > "$out/link_read.rs"
  sed -n '1920s/.*if \(buf_read != buf.capacity()\) {.*/\1/p' "$reader" | sed 's/buf.capacity()/capacity/' > "$out/link_complete.rs"
  block '1921,1923p' | sed '/buf.shrink_to_fit()/d; s/Ok(PathBuf::from(OsString::from_vec(buf)))/Ok(buf)/' > "$out/link_return.rs"
  sed -n '1929s/buf.reserve(1);/io.grow(capacity, 1)/p' "$reader" > "$out/link_grow.rs"

  # Canonical procfs paths give a rooted Unix Components cursor. Preserve
  # the right-hand split, component classification, and remainder slices.
  reader=path.rs
  block '768,776p' | sed \
    -e '/if HAS_PREFIXES/d; /\/\/ the beginning/d; /\/\/ separately/d; /match comp {/d; /^        }$/d' \
    -e 's/b"\." => \(None\),.*/if comp.len() == 1 \&\& comp[0] == b\x27.\x27 { \1 }/' \
    -e 's/b"\.\." => \(.*\),/else if comp.len() == 2 \&\& comp[0] == b\x27.\x27 \&\& comp[1] == b\x27.\x27 { \1 }/' \
    -e 's/b"" => \(.*\),/else if comp.is_empty() { \1 }/' \
    -e 's/_ => \(.*\),/else { \1 }/' \
    -e 's/unsafe { OsStr::from_encoded_bytes_unchecked(comp) }/comp/' > "$out/path_component.rs"
  block '796,801p' | sed \
    -e 's/self.path\[start\.\.\].iter().rposition(|b| self.is_sep_byte(\*b))/right_separator(path, verus_exec_expr!(Ghost(split)))/' \
    -e 's/self\.path/path/g' \
    -e 's/Some(i) => (1, \(&path\[start + i + 1\.\.\]\)),/Some(i) => { proof! { assert(start as int + i as int + 1 < path.len()); } (1, \1) },/' \
    -e '/(comp.len() + extra,/i\        proof! { assert(comp@ =~= path@.skip(split)); }' \
    -e 's/unsafe { self.parse_single_component(comp) }/parse_component(comp)/' > "$out/path_back.rs"
  sed -n '981s/self.path = \&self.path\[\.\.self.path.len() - size\];/\&path[..path.len() - size]/p' "$reader" > "$out/path_pop.rs"
  block '2703,2706p' | sed 's/self.components().next_back().and_then(|p| match p {/match component {/;s/Component::Normal(p)/Some(Component::Normal(p))/;s/})$/}/' > "$out/path_name.rs"
  block '2638,2643p' | sed \
    -e 's/comp.and_then(|p| match p {/match component {/' \
    -e 's/Component::Normal(_) | Component::CurDir | Component::ParentDir/Some(Component::Normal(_) | Component::ParentDir)/' \
    -e 's/Some(comps.as_path())/Some(rest)/;s/})$/}/' > "$out/path_parent.rs"
  grep -Fxq '                    if comp.is_some() {' "$reader"
  grep -Fxq '        if comps.back == State::Body {' "$reader"
  grep -Fxq '            comps.trim_right();' "$reader"
  grep -Fxq '            if comp.is_some() {' "$reader"
  grep -Fxq '                return;' "$reader"
  grep -Fxq '            .and_then(|_| executable.parent())' ${src}/src/process/invocation.rs
  grep -Fxq '        self.as_ref().file_name().map(OsStrExt::as_bytes)' ${src}/src/process/invocation.rs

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

  wrapper=${src}
  source ${./supervised-command.sh}
  source ${./command-setup.sh}
  source ${./child-setup.sh}

  # The installed pass-through supplies an absolute, NUL-free path. Preserve
  # the slash test and the execve operands in musl's direct-path branch.
  cd "$TMPDIR"
  reader=${muslSrc}/src/process/execvp.c
  echo "7598e894f65360b1a01e00c12d630e2b6c85147f923027fc032ab55cb9c34d78  $reader" | sha256sum --check --strict
  awk '/if \(strchr\(file,/{print;getline;print}' "$reader" > direct-path
  cmp direct-path <(printf "\tif (strchr(file, '\\057'))\n\t\treturn execve(file, argv, envp);\n")
  grep -Fx '	return __execvpe(file, argv, __environ);' "$reader" >/dev/null
  {
    echo '{'
    sed -e '1s/if (strchr(file, .*))$/if program.contains(\&b\x27\/\x27) {/' \
      -e '2s/return execve(file, argv, envp);/return io.execve(program, argv, address, environment);/' direct-path
    echo '}'
    echo 'unreachable!()'
    echo '}'
  } > "$out/musl.rs"
  # Bind the actual musl syscall argument order and both Linux numbers.
  sed -n 's/^[[:space:]]*return syscall(SYS_execve, path, argv, envp);$/kernel.raw_execve(number, path, argv, envp)/p' \
    ${muslSrc}/src/process/execve.c > "$out/raw-execve.rs"
  for arch in aarch64 x86_64; do
    awk '$1 == "#define" && $2 == "__NR_execve" {print $3}' \
      "${muslSrc}/arch/$arch/bits/syscall.h.in" > "$out/execve-$arch.rs"
    test "$(wc -l < "$out/execve-$arch.rs")" -eq 1
  done
  for fragment in raw-execve return-exec-error; do test -s "$out/$fragment.rs"; done
  for fragment in reset raw_reset callback exec musl args array_new array_write array_push command_new command_arg0 command_arg register build_command append_word caller_hook setup_io capture_env env_unchanged env_capture inherited_stdio exec_setup; do
    test -s "$out/$fragment.rs"
  done
  for fragment in self_exe link_capacity link_read link_complete link_return link_grow path_component path_back path_pop path_name path_parent; do
    test -s "$out/$fragment.rs"
  done
''
