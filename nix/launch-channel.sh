# Read the pinned Linux branches selected for ordinary commands.
spawn=sys/process/unix/unix.rs
socket=sys/net/connection/socket/unix.rs
pal=sys/pal/unix/mod.rs
block() { echo '{'; sed -n "$1" "$2"; echo '}'; }

block '131,132p' "$socket" | sed \
  -e 's/cvt(libc::socketpair(fam, ty | libc::SOCK_CLOEXEC, 0, fds.as_mut_ptr()))?;/let fds = allocate_pair(io, fam, ty | SOCK_CLOEXEC, 0)?;/' \
  -e 's/Ok((Socket(FileDesc::from_raw_fd(fds\[0\])), Socket(FileDesc::from_raw_fd(fds\[1\]))))/Ok(fds)/' \
  > "$out/channel-socketpair.rs"
block '193p' "$spawn" | sed 's/cvt(libc::fork())/io.raw_fork(view,command,override_env,guard)/' > "$out/channel-fork.rs"
block '78p' "$spawn" | sed \
  -e 's/sys::net::Socket::new_pair(libc::AF_UNIX, libc::SOCK_SEQPACKET)/socketpair(io, AF_UNIX, SOCK_SEQPACKET)/' \
  -e '/^}$/i\        Ok((input,output))' > "$out/channel-allocate.rs"

# The first non-EINTR branch owns the rest of the protocol.
block '138,164p' "$spawn" | sed \
  -e 's/^        loop {$/        verus_exec_expr! { loop\n            invariant same_recv(io, start, input), start == old(io).trace(), io.table() == old(io).table(), io.pipe_history() == old(io).pipe_history(), unchanged_slots(old(io),io), native_commit::retains(old(io),io),\n            decreases io.recv_interrupts(),\n        {/' \
  -e '/^}$/i\        }' \
  -e '/^                Ok(0) =>/,/^                Err(ref e) if e.is_interrupted() => {}$/c\                Err(e) if e == EINTR => { remember_recv!(io.trace(), prior, start, input); }' \
  -e '/^                Err(e) => {$/,/^                Ok(..) => {$/d' \
  -e '/^                    \/\/ pipe I\/O/,/^                }$/c\                received => { finish_recv!(io.trace(), prior, start, input, bytes, received); return received; }' \
  -e 's/match input.read(\&mut bytes)/let prior = verus_exec_expr!(Ghost(io.trace()));\n            let before = verus_exec_expr!(Ghost(*io));\n            let reply = io.recv(input, bytes, 0);\n            proof! { preserved(\&before@,io,Event::Receive(input,0,reply,payload(reply,bytes@))); native_commit::frame_slots(old(io),\&before@,io); native_commit::retain(old(io),\&before@,io); }\n            match reply/' \
  > "$out/channel-read.rs"

block '249,254p' "$pal" | sed \
  -e 's/^    loop {$/    verus_exec_expr! { loop\n        invariant pid > 0, flags == 0, same_wait(io,start,pid,flags), start == old(io).trace(), io.table() == old(io).table(), io.pipe_history() == old(io).pipe_history(), unchanged_slots(old(io),io), native_commit::retains(old(io),io),\n        decreases io.wait_interrupts(),\n    {/' \
  -e '/^}$/i\    }' \
  -e 's/match cvt(f())/let prior = verus_exec_expr!(Ghost(io.trace()));\n        let before = verus_exec_expr!(Ghost(*io));\n        let reply = io.waitpid(pid,status,flags);\n        proof! { preserved(\&before@,io,Event::Wait(pid,flags,reply,received(reply,*status))); native_commit::frame_slots(old(io),\&before@,io); native_commit::retain(old(io),\&before@,io); }\n        match reply/' \
  -e 's/Err(ref e) if e.is_interrupted() => {}/Err(e) if e == EINTR => { remember_wait!(io.trace(),prior,start,pid,flags); }/' \
  -e 's/other => return other,/other => { finish_wait!(io.trace(),prior,start,pid,flags,other); return other; }/' \
  > "$out/channel-wait-retry.rs"

block '1036,1039p' "$spawn" | sed \
  -e 's/0 as c_int/0i32/' \
  -e 's/cvt_r(|| unsafe { libc::waitpid(self.pid, \&mut status, 0) })/wait_retry(io,pid,\&mut status,0)/' \
  -e '/self.status =/d' \
  -e 's/ExitStatus::new(status)/status/' > "$out/channel-wait.rs"

block '140,162p' "$spawn" | sed \
  -e '1a\        match read {' \
  -e 's/return Ok((p, ours))/return Outcome::Admit(pid)/' \
  -e '/let (errno, footer)/,/^                    );$/c\                    if !valid_footer(bytes) { return Outcome::Panic(Fault::Footer); }' \
  -e 's/let errno = i32::from_be_bytes(errno.try_into().unwrap());/let errno = decode_error(bytes);/' \
  -e 's/assert!(p.wait().is_ok(), "wait() should either return Ok or panic");/if let Err(e) = reap(io,pid) { return Outcome::Panic(Fault::Wait(e)); }/' \
  -e 's/return Err(Error::from_raw_os_error(errno));/return Outcome::Error(errno);/' \
  -e '/Err(ref e) if e.is_interrupted()/d' \
  -e 's/panic!("the CLOEXEC pipe failed: {e:?}")/Outcome::Panic(Fault::Read(e))/' \
  -e 's/panic!("short read on the CLOEXEC pipe")/Outcome::Panic(Fault::Short)/' \
  -e '/^}$/i\        }' > "$out/channel-resolve.rs"

block '120,121p' "$spawn" | sed \
  -e 's/rtassert!(output.write(\&bytes).is_ok());/let reply = io.write(output,\&bytes); proof! { preserved(old(io),io,Event::Send(output,bytes@,reply)); } if reply.is_err() { return ChildEnd::Abort; }/' \
  -e 's/unsafe { libc::_exit(1) }/ChildEnd::Exit(1)/' > "$out/channel-send.rs"

# Record the exact interfaces that the typed effects stand for.
grep -Fxq '        self.recv_with_flags(buf.unfilled(), 0)?;' "$socket"
grep -Fxq '            libc::recv(' "$socket"
grep -Fxq '        self.0.write(buf)' "$socket"
grep -Fxq '            libc::write(' sys/fd/unix.rs
grep -Fxq '        if !$e {' rt.rs
grep -Fxq '            rtabort!(concat!("assertion failed: ", stringify!($e)));' rt.rs
grep -Fxq '            drop(input);' "$spawn"
grep -Fxq '        drop(output);' "$spawn"
grep -Fxq '        let mut p = unsafe { Process::new(pid, pidfd) };' "$spawn"
grep -Fxq '        Process { pid, status: None, pidfd }' "$spawn"
sed -n 's/^        Process { pid, status: None, pidfd }/Process { pid, origin }/p' "$spawn" > "$out/channel-process.rs"
grep -Fxq '            create_pidfd: false,' sys/process/unix/common.rs

test "$(sed -n '93,94p' "$spawn")" = '        let env_lock = sys::env::env_read_lock();
        let pid = unsafe { self.do_fork()? };'
grep -Fxq '    ENV_LOCK.read().unwrap_or_else(PoisonError::into_inner)' sys/env/unix.rs
grep -Fxq '    crate::panicking::panic_count::set_always_abort();' panic.rs
sed -n '93s/let env_lock = sys::env::env_read_lock();/lock_environment(io)/p' "$spawn" > "$out/channel-environment-lock.rs"
block '124p' "$spawn" | sed 's/drop(env_lock)/unlock(io,guard)/' > "$out/channel-environment-unlock.rs"
block '97,98p' "$spawn" | sed \
  -e 's/crate::panic::always_abort()/io.always_abort(); proof! { preserved(\&forked,io,Event::AlwaysAbort); } let after_abort = verus_exec_expr!(Ghost(*io))/' \
  -e 's/drop(env_lock)/unlock(io,guard)/' \
  -e 's/mem::forget(env_lock)/let environment = verus_exec_expr!(Ghost(K::locked_environment(\&guard))); io.forget_environment(guard); proof! { preserved(\&after_abort@,io,Event::ForgetLock(environment@)); native_commit::retain(\&forked,\&after_abort@,io); native_commit::retain(old(io),\&forked,io); }/' > "$out/channel-child-isolate.rs"

block '125p' "$spawn" | sed 's/drop(output)/release(io,output)/' > "$out/channel-parent-close.rs"
block '99p' "$spawn" | sed 's/drop(input)/release(io,input)/' > "$out/channel-child-close.rs"
sed -n '96s/.*if \(pid == 0\) {/\1/p' "$spawn" > "$out/channel-child-branch.rs"
sed -n '135s/let mut bytes = \(.*\);/\1/p' "$spawn" > "$out/channel-receive-buffer.rs"
grep -Fxq '    if t.is_minus_one() { Err(io::Error::last_os_error()) } else { Ok(t) }' "$pal"
