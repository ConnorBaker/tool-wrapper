# Read the same pinned libstd that the process runtime checker validated.
reader=sys/process/unix/unix.rs
block '342,344p' | sed \
  -e 's/self.get_cwd()/cwd/' \
  -e 's/cvt(libc::chdir(cwd.as_ptr()))/io.chdir(cwd)/' \
  -e '/^}$/i\        Ok(())' > "$out/supervised-chdir.rs"
block '397,411p' | sed \
  -e 's/let mut _reset = None;/let mut reset = None;/' \
  -e '/            struct Reset(/,/^            }$/d' \
  -e '/            impl Drop for Reset {/,/^            }$/d' \
  -e 's/_reset = Some(Reset(\*sys::env::environ()));/reset = Some(io.read_environ());/' \
  -e 's/\*sys::env::environ() = envp.as_ptr();/let address = io.environment_address(envp);\n            io.write_environ(address);/' \
  -e '/^}$/i\        reset' > "$out/supervised-install.rs"
grep -Fxq '                        *sys::env::environ() = self.0;' "$reader"
grep -Fxq '        libc::execvp(self.get_program_cstr().as_ptr(), self.get_argv().as_ptr());' "$reader"
grep -Fxq '        Err(io::Error::last_os_error())' "$reader"

reader=sys/process/unix/common.rs
block '204p' | sed 's/os2c(dir, \&mut self.saw_nul)/checked(dir, \&mut self.saw_nul)/' > "$out/supervised-cwd.rs"
block '343,344p' | sed \
  -e 's/self.env.capture_if_changed()/input.capture_if_changed::<M>()/' \
  -e 's/maybe_env.map(|env| construct_envp(env, \&mut self.saw_nul))/if let Some(env) = maybe_env { proof! { captured_nul(input, env@); }; Some(construct_envp(env, saw_nul)) } else { None }/' > "$out/supervised-env.rs"
test "$(sed -n '385p;397p;399p' "$reader")" = '    for (mut k, v) in env {
    }
    result'
block '384p' | sed 's/let mut result = CStringArray::with_capacity(env.len());/CStringArray::with_capacity(env.len())/' > "$out/supervised-env-array.rs"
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
  -e 's/self.capture_env()/self.capture_env::<M>()/' \
  -e 's/self.saw_nul()/self.saw_nul/' \
  -e 's/return io::const_error!(ErrorKind::InvalidInput, "nul byte found in provided data");/proof! { native_parent::no_hooks(\&initial,\&self); } return (End::Failure(Failure::Nul),self);/' \
  -e 's/self.setup_io(default, true)/prepare(io, \&self, default, true)/' \
  -e 's/Ok((_, theirs))/Ok((ours, theirs))/' \
  -e '18d' \
  -e '/^[[:space:]]*unsafe {$/d' \
  -e 's/let _lock = sys::env::env_read_lock();/let prepared = verus_exec_expr!(Ghost(io.tail().table()));\n                    let lock = io.lock();/' \
  -e 's/let Err(e) = self.do_exec(theirs, envp.as_ref());/let before = verus_exec_expr!(Ghost(io.tail().trace().len()));\n                    let captured = verus_exec_expr!(Ghost(self));\n                    let (end,command) = run_in_place(io,self,theirs,envp.as_ref(), \&lock);\n                    let effects = verus_exec_expr!(Ghost(io.tail().trace().skip(before@ as int)));/' \
  -e 's/^                    e$/                    let end = finish(io,ours,lock,end);\n                    proof! { check_run(start,io.history(),\&command.env,prepared@,envp,ours,theirs,lock,end,effects@); native_parent::same_hooks(\&initial,\&captured@,\&command,effects@); }\n                    (end,command)/' \
  -e 's/Err(e) => e,/Err(e) => {\n                proof! { assert(io.history().skip(start.len() as int) =~= seq![ExecStep::Prepare(Err(e),Ghost(io.tail().table()))]); native_parent::no_hooks(\&initial,\&self); }\n                (End::Failure(Failure::Native(e)),self)\n            },/' > "$out/supervised-in-place.rs"
reader=os/unix/process.rs
test "$(sed -n '57p;216p;219p' "$reader")" = '    #[unstable(feature = "setgroups", issue = "90747")]
    #[unstable(feature = "process_chroot", issue = "141298")]
    #[unstable(feature = "process_setsid", issue = "105376")]'
test "$(sed -n '248p' "$reader")" = '    fn exec(&mut self) -> io::Error {'
block '251p' | sed 's/self.as_inner_mut().exec(sys::process::Stdio::Inherit)/command.in_place::<L,M>(io,crate::native_pipes::Stdio::Inherit)/' > "$out/supervised-exec-extension.rs"
reader=sys/process/unix/unix.rs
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
block '290,298p' | sed '2,10c\        configure_streams(\&mut io,streams)' > "$out/supervised-remap.rs"
block '300,414p' | sed \
  -e '2,/^        if let Some(cwd)/c\        native!(configure_credentials(\&mut io,credentials));\n        native!(child_cwd(\&mut io,cwd));' \
  -e '/^            cvt(libc::chdir(cwd.as_ptr()))?;$/,+1d' \
  -e '/^        if let Some(pgroup)/,/^        for callback in self.get_closures()/c\        native!(configure_final(\&mut io,\&command));\n        let ready = verus_exec_expr!(Ghost(io.trace()));\n        proof! { assert(native_parent::no_hook_events(ready@.skip(start.len() as int))); }\n        let (hook_reply,command,mut io,visited) = native_parent::run_direct_hooks(command,io);\n        io.record_hooks(ready,visited);\n        proof! { assert(io.trace().skip(ready@.len() as int) =~= visited@); }\n        let cwd = command.get_cwd();\n        check_hook_failure!(io.trace(), ready, start, cwd, credentials, command.pgroup, hooks, hook_reply, original, command, visited);\n        if let Err(error) = hook_reply {\n            proof! { assert(io.trace().last() == io.trace().skip(ready@.len() as int).last()); }\n            return (io,command,Err(StageError::Hook(error)));\n        }' \
  -e '/^            callback()?;$/,+1d' \
  -e '/^        let mut _reset = None;/,/^        Err(io::Error::last_os_error())$/c\        let before = verus_exec_expr!(Ghost((io.trace(), io.directory(), io.environ())));\n        let program = command.line.get_program_cstr();\n        let words = command.line.read_argv();\n        let argv = words.as_slice();\n        let reply = child_exec(\&mut io, program, argv, env);\n        check_exec_attempt!(io.trace(), ready, before, start, cwd, credentials, command.pgroup, hooks, program, argv, env, reply, original, command, visited);\n        let result = match reply { Ok(()) => Ok(()), Err(error) => Err(StageError::Native(error)) };\n        (io,command,result)' > "$out/supervised-child.rs"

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
