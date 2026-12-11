# Read the same pinned libstd that the process runtime checker validated.
reader=sys/process/unix/unix.rs
block '62,75p' | sed \
  -e 's/self.capture_env()/self.capture_env::<M>(input)/' \
  -e 's/return Err(io::const_error!(/return Err(/' \
  -e 's/self.saw_nul()/self.saw_nul/' \
  -e '/                ErrorKind::InvalidInput,/d' \
  -e 's/"nul byte found in provided data",/Failure::Nul/; s/^            ));$/            );/' \
  -e 's/self.setup_io(default, needs_stdin)/launch.setup_io()/' \
  -e 's/self.posix_spawn(\&theirs, envp.as_ref())/self.posix_spawn(launch)/' \
  -e 's/Ok((ret, ours))/Ok(Admission::Fast(ret, ours))/' \
  -e '/^}$/i\        Ok(Admission::Fork(ours, theirs, envp))' > "$out/supervised-spawn.rs"
# This guard closes the alternative spawn path for a registered wrapper hook.
block '467,475p' | sed \
  -e 's/self.get_gid()/self.credentials.gid/' \
  -e 's/self.get_uid()/self.credentials.uid/' \
  -e 's/self.env_saw_path() \&\& !self.program_is_path()/self.path_changed \&\& !self.program_is_path/' \
  -e 's/!self.get_closures().is_empty()/self.hooks > 0/' \
  -e 's/self.get_groups().is_some()/self.groups/; s/self.get_chroot().is_some()/self.chroot/' \
  -e '/^}$/i\        launch.fast_path()' > "$out/supervised-posix.rs"
block '342,344p' | sed \
  -e 's/self.get_cwd()/cwd/' \
  -e 's/cvt(libc::chdir(cwd.as_ptr()))/io.chdir(cwd)/' \
  -e '/^}$/i\        Ok(())' > "$out/supervised-chdir.rs"
block '397,411p' | sed \
  -e 's/let mut _reset = None;/let mut reset = None;/' \
  -e '/            struct Reset(/,/^            }$/d' \
  -e '/            impl Drop for Reset {/,/^            }$/d' \
  -e 's/_reset = Some(Reset(\*sys::env::environ()));/reset = Some(io.read_environ());/' \
  -e 's/\*sys::env::environ() = envp.as_ptr();/io.write_environ(envp);/' \
  -e '/^}$/i\        reset' > "$out/supervised-install.rs"
grep -Fxq '                        *sys::env::environ() = self.0;' "$reader"
grep -Fxq '        libc::execvp(self.get_program_cstr().as_ptr(), self.get_argv().as_ptr());' "$reader"
grep -Fxq '        Err(io::Error::last_os_error())' "$reader"

reader=sys/process/unix/common.rs
block '204p' | sed 's/os2c(dir, \&mut self.saw_nul)/checked(dir, \&mut self.saw_nul)/' > "$out/supervised-cwd.rs"
block '343,344p' | sed \
  -e 's/self.env.capture_if_changed()/input.capture_if_changed::<M>()/' \
  -e 's/maybe_env.map(|env| construct_envp(env, \&mut self.saw_nul))/if let Some(env) = maybe_env { proof! { captured_nul(input, env@); }; Some(construct_envp(env, \&mut self.saw_nul)) } else { None }/' > "$out/supervised-env.rs"
block '387,396p' | sed \
  -e '/reserve_exact/d; s/let Ok(item) = CString::new(k.into_vec())/safe_string(k)/' \
  -e 's/if safe_string(k)/if safe_string(\&k)/' \
  -e 's/k.push("=")/k.push(b\x27=\x27)/; s/k.push(\&v)/append(\&mut k, v);\n        proof! { assert(k@ =~= input + seq![b\x27=\x27] + v@); }/; s/result.push(item)/result.push(k)/' > "$out/supervised-entry.rs"

reader=sys/process/env.rs
block '46p' | sed 's/Some(self.capture())/Some(self.ordered)/' > "$out/supervised-capture.rs"

# Make sure these are the public adapters that select these std operations.
grep -Fxq '        self.inner.cwd(dir.as_ref().as_ref());' process.rs
grep -Fxq '        self.inner.env_mut().set(key.as_ref(), val.as_ref());' process.rs
grep -Fxq '        self.inner.env_mut().remove(key.as_ref());' process.rs
grep -Fxq '        self.inner.env_mut().clear();' process.rs
grep -Fxq '        self.inner.spawn(imp::Stdio::Inherit, true).map(Child::from_inner)' process.rs
grep -Fxq '            command.pre_exec(move || {' "$wrapper/src/process.rs"
grep -Fxq '        let mut handle = stdio::spawn(command)?;' "$wrapper/src/process.rs"
grep -Fxq '        command.spawn()' "$wrapper/src/process/stdio.rs"
grep -Fxq '    &raw mut environ' sys/env/unix.rs
reader=sys/process/env.rs
block '42p' | sed 's/self.vars.is_empty()/self.edits.is_empty()/' > "$out/supervised-unchanged.rs"
block '24,38p' | sed \
  -e '/pub fn capture/d' \
  -e 's/BTreeMap::<EnvKey, OsString>::new()/M::empty()/' \
  -e '/            for (k, v) in env::vars_os() {$/,+2c\            capture_inherited(\&mut result, \&self.inherited);' \
  -e '/        for (k, maybe_v) in \&self.vars {$/,/^        }$/c\        apply_edits(\&mut result, \&self.edits, verus_exec_expr!(Ghost(if self.clear { Seq::empty() } else { self.inherited@ })));' \
  -e 's/^        result$/        result.ordered()/' > "$out/supervised-overlay.rs"
block '28p' | sed 's/result.insert(k.into(), v)/result.insert(k, v)/' > "$out/supervised-inherited.rs"
block '32,36p' | sed \
  -e 's/if let \&Some(ref v) = maybe_v/if let Some(v) = maybe_v/;' \
  -e 's/k.clone(), v.clone()/k, v/' > "$out/supervised-edit.rs"
sed -i 's/Some(self.ordered)/Some(self.capture::<M>())/' "$out/supervised-capture.rs"

reader=sys/process/unix/unix.rs
block '413,414p' | sed \
  -e 's/libc::execvp(self.get_program_cstr().as_ptr(), self.get_argv().as_ptr());/let reply = exec(io,program,argv);/' \
  -e 's/Err(io::Error::last_os_error())/reply/' > "$out/supervised-exec.rs"

reader=sys/env/unix.rs
block '99,108p' | sed \
  -e "s/memchr::memchr(b'=', \&input\[1\.\.\]).map(|p| p + 1)/first_equal(input)/" \
  -e 's/pos.map(|p| {/if let Some(p) = pos { let length = input.len(); proof! { assert(p < input@.len()); assert(p < length); }/' \
  -e 's/^            ($/            Some((/; s/^            )$/            ))/' \
  -e 's/OsStringExt::from_vec(input\[\.\.p\].to_vec())/copy_slice(input, 0, p)/' \
  -e 's/OsStringExt::from_vec(input\[p + 1\.\.\].to_vec())/copy_slice(input, p + 1, length)/' \
  -e 's/})$/} else { None }/' > "$out/supervised-parse.rs"

reader=sys/process/unix/unix.rs
# The in-place entry captures env, rejects NULs, then prepares streams using
# the public inherited default and needs_stdin=true. The guard and owned ends
# live through the native call's Rust scope.
test "$(sed -n '229p;242p;244p' "$reader")" = '    pub fn exec(&mut self, default: Stdio) -> io::Error {
                    let _lock = sys::env::env_read_lock();
                    let Err(e) = self.do_exec(theirs, envp.as_ref());'
block '230,249p' | sed \
  -e 's/self.capture_env()/self.capture_env::<M>(input)/' \
  -e 's/self.saw_nul()/self.saw_nul/' \
  -e 's/return io::const_error!(ErrorKind::InvalidInput, "nul byte found in provided data");/return End::Failure(Failure::Nul);/' \
  -e 's/self.setup_io(default, true)/io.prepare(\&self.stream_command, default, true)/' \
  -e 's/Ok((_, theirs))/Ok((ours, theirs))/' \
  -e '18d' \
  -e '/^[[:space:]]*unsafe {$/d' \
  -e 's/let _lock = sys::env::env_read_lock();/let lock = io.lock();/' \
  -e 's/let Err(e) = self.do_exec(theirs, envp.as_ref());/let before = verus_exec_expr!(Ghost(io.tail().trace().len()));\n                    let end = run_in_place(io,self,theirs,envp.as_ref(), \&lock);\n                    let effects = verus_exec_expr!(Ghost(io.tail().trace().skip(before@ as int)));/' \
  -e 's/^                    e$/                    let end = finish(io,ours,lock,end);\n                    proof! { check_run(start,io.history(),input,envp,ours,theirs,lock,end,effects@); }\n                    end/' \
  -e 's/Err(e) => e,/Err(e) => {\n                proof! { assert(io.history().skip(start.len() as int) =~= seq![ExecStep::Prepare(Err(e))]); }\n                End::Failure(Failure::Native(e))\n            },/' > "$out/supervised-in-place.rs"
reader=os/unix/process.rs
test "$(sed -n '57p;216p;219p' "$reader")" = '    #[unstable(feature = "setgroups", issue = "90747")]
    #[unstable(feature = "process_chroot", issue = "141298")]
    #[unstable(feature = "process_setsid", issue = "105376")]'
test "$(sed -n '248p' "$reader")" = '    fn exec(&mut self) -> io::Error {'
block '251p' | sed 's/self.as_inner_mut().exec(sys::process::Stdio::Inherit)/command.in_place::<L,M>(input,io,crate::native_pipes::Stdio::Inherit)/' > "$out/supervised-exec-extension.rs"
reader=sys/process/unix/unix.rs
block '389p' | sed 's/callback()?;/io.hook(index)/' > "$out/supervised-hook.rs"
# The verified child routines preserve this order around the separately
# contracted descriptor, credential, session and signal blocks.
test "$(sed -n '290p;333p;342p;346p;350p;373p;388p;397p;413p' "$reader")" = '        if let Some(fd) = stdio.stdin.fd() {
        if let Some(chroot) = self.get_chroot() {
        if let Some(cwd) = self.get_cwd() {
        if let Some(pgroup) = self.get_pgroup() {
        if self.get_setsid() {
                    let ret = sys::signal(libc::SIGPIPE, libc::SIG_DFL);
        for callback in self.get_closures().iter_mut() {
        let mut _reset = None;
        libc::execvp(self.get_program_cstr().as_ptr(), self.get_argv().as_ptr());'
# Each translated call represents the named contiguous source interval.
# Registration is pinned by pre_exec.rs and the fork dispatch above.
block '290,414p' | sed \
  -e '2,/^        if let Some(cwd)/c\        let remapped = configure_streams(io,streams);\n        if let Err(error) = remapped { return Err(StageError::Native(error)); }\n        proof_decl! { let ghost start = io.trace(); }\n        proof! { assert(start.len() == original.len() + 1); }\n        native!(configure_credentials(io,credentials),start);\n        native!(child_cwd(io,cwd),start);' \
  -e '/^            cvt(libc::chdir(cwd.as_ptr()))?;$/,+1d' \
  -e '/^        if let Some(pgroup)/,/^        for callback in self.get_closures()/c\        native!(io.before_hooks(),start);\n        let ready = verus_exec_expr!(Ghost(io.trace()));\n        let hook_reply = run_hooks(io, hooks);\n        check_hook_failure!(io.trace(), ready, start, cwd, credentials, hooks, hook_reply);\n        if let Err(error) = hook_reply {\n            proof! { assert(io.trace().last() == io.trace().skip(ready@.len() as int).last()); }\n            observe!(start,hook_reply);\n            return Err(StageError::Hook(error));\n        }' \
  -e '/^            callback()?;$/,+1d' \
  -e '/^        let mut _reset = None;/,/^        Err(io::Error::last_os_error())$/c\        let before = verus_exec_expr!(Ghost((io.trace(), io.directory(), io.environ())));\n        let reply = child_exec(io, program, argv, env);\n        check_exec_attempt!(io.trace(), ready, before, start, cwd, credentials, hooks, program, argv, env, reply);\n        observe!(start,reply);\n        native!(reply,start);\n        Ok(())' > "$out/supervised-child.rs"

reader=sys/env/unix.rs
block '84,86p' | sed 's/if let Some(key_value) = parse(CStr::from_ptr(\*environ).to_bytes()) {/let row = parse(\&raw[index]); proof! { parse_matches(raw@[index as int]@,row); } if let Some(key_value) = row {/' > "$out/supervised-snapshot-row.rs"
grep -Fxq '        let _guard = env_read_lock();' "$reader"
grep -Fxq '                while !(*environ).is_null() {' "$reader"
grep -Fxq '                    environ = environ.add(1);' "$reader"
grep -Fxq '    VarsOs { inner: env_imp::env() }' env.rs
grep -Fxq 'pub use crate::ffi::OsString as EnvKey;' sys/process/unix/mod.rs

grep -Fxq '        self.vars.insert(key, Some(value.to_owned()));' sys/process/env.rs
grep -Fxq '            self.vars.remove(&key);' sys/process/env.rs
grep -Fxq '            self.vars.insert(key, None);' sys/process/env.rs
grep -Fxq '        self.clear = true;' sys/process/env.rs
grep -Fxq '        self.vars.clear();' sys/process/env.rs
grep -Fxq '        let (input, output) = sys::net::Socket::new_pair(libc::AF_UNIX, libc::SOCK_SEQPACKET)?;' sys/process/unix/unix.rs
grep -Fxq '        let pid = unsafe { self.do_fork()? };' sys/process/unix/unix.rs
grep -Fxq '            let Err(err) = unsafe { self.do_exec(theirs, envp.as_ref()) };' sys/process/unix/unix.rs
