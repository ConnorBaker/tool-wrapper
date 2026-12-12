{
  runCommand,
  rustPlatform,
  staticRustLibSrc,
  vendor,
  muslSrc,
  gnuSrc,
  xz,
}:
runCommand "rust-spawn-pipe-ownership" { } ''
  mkdir -p "$out"
  cat > "$TMPDIR/rust" <<'HASHES'
  58768a98842b356a37aaf8b0d61b52ffdf66d325f090f70f8eb60b8a4ca919d7  std/src/sys/pipe/unix.rs
  60b9f8098002b5388531f67e305637ce22b05b8b7e9388c2a93ddca542645f3b  std/src/process.rs
  1c0f874f1835e5befa6e8bdd65450903f475248b525d3b7b5e1ce861311a21d0  std/src/sys/process/unix/unix.rs
  44b7650a8fba666cd49bcf6af7e34c28a53bb0a49c2c6730f9516989db703bbd  std/src/sys/process/unix/common.rs
  baea17171eb861778e6b00c6998a16682449c9122f403401a39e1a6d1f6cfedc  std/src/os/fd/owned.rs
  2dab92cdbec51b006307496b24cc757d7b2bc4056eff156d0fff445f66c1d2f5  core/src/option.rs
  6c706c9a79d6a6ca3870a605800d7a74ba98cf41764c12cd4538a37812bba6aa  std/src/sys/pal/unix/mod.rs
  7ae90a0b33ebe207a7025ea0637ea4b9be1ac15631079bb2ef1079a9c3d0142d  std/src/sys/fd/unix.rs
  61f4ef3a4b679a38182e76634f96e551ef0b21b06c5695f36187f557d1efc232  std/src/sys/fs/unix.rs
  9d6d8134748d4fa301339478ed6fdeb5fa6f555d4c39a83d66aefbdf744f4054  std/src/fs.rs
  038fb0ad99eb2d21744410aa3fc9a6b99a4251fe0b978433f05dc0cd7cdde055  std/src/os/unix/fs.rs
  78710ae8be5b0d60e00bc265e13e99ce3bbe7e43b597d4e415f84f8be827ee75  std/src/io/error.rs
  4ac04298541758028422e9460960618d460d7ea1b9d627a34d7e224809ed452d  std/src/sys/io/error/unix.rs
  f61c893fce373f4234a7a304ec1314984857189040431ff9a415b6a55b9fe8dc  core/src/io/error.rs
  HASHES
  for source in ${rustPlatform.rustLibSrc} ${staticRustLibSrc}; do
    (cd "$source" && sha256sum --check --strict) < "$TMPDIR/rust"
  done
  cd ${staticRustLibSrc}/std/src

  # Lower only pipe allocation's initialized descriptor output. Keep which
  # returned endpoint is moved into each parent and child field.
  {
    echo '{'
    sed -n '9p;28,29p' sys/pipe/unix.rs | sed \
      -e 's/cvt(libc::pipe2(fds.as_mut_ptr(), libc::O_CLOEXEC))/allocate_pipe(io, \&mut fds, O_CLOEXEC)/' \
      -e 's/Pipe::from_raw_fd(fds\[0\])/pipe_endpoint(io,fds[0],false)/g' \
      -e 's/Pipe::from_raw_fd(fds\[1\])/pipe_endpoint(io,fds[1],true)/g'
    echo '}'
  } > "$out/pipe.rs"

  common=sys/process/unix/common.rs
  test "$(sed -n '1597p' process.rs)" = '        Stdio(imp::Stdio::MakePipe)'
  for stream in stdin stdout stderr; do
    grep -Fxq "        self.inner.$stream(cfg.into().0);" process.rs
    grep -Fxq "        self.$stream = Some($stream);" "$common"
  done
  {
    echo '{'
    sed -n '404,432p;434,440p;444p' "$common" | sed \
      -e 's/match \*self/match *stdio/; s/libc::STDERR_FILENO/2/; s/fd.duplicate()/duplicate(io,fd)/' \
      -e 's/StaticFd(fd)/StaticFd(ref fd)/; s/FileDesc::from_inner(fd.try_clone_to_owned()?)/duplicate(io,fd)?/' \
      -e 's/= pipe()?/\= pipe(io)?/' \
      -e 's/File::open_c(DEV_NULL, \&opts)/open_null(io, DEV_NULL, \&opts)/; s/fd.into_inner()/fd/'
    echo '}'
  } > "$out/stdio.rs"

  {
    echo '{'
    sed -n '362,372p' "$common" | sed \
      -e 's/self\.\(stdin\|stdout\|stderr\)/command.\1/g' \
      -e 's/stdin.to_child_stdio(true)?/step!(stdin, true)/' \
      -e 's/stdout.to_child_stdio(false)?/step!(stdout, false; s0, their_stdin, our_stdin)/' \
      -e 's/stderr.to_child_stdio(false)?/step!(stderr, false; s1, their_stdout, our_stdout; s0, their_stdin, our_stdin)/' \
      -e '/let (their_stdin,/a proof_decl! { let ghost s1 = io.table(); }' \
      -e '/let (their_stdout,/a proof_decl! { let ghost s2 = io.table(); }' \
      -e '/Ok((ours, theirs))/i proof! { account(s0, s1, s2, io.table(), ours, theirs); }'
    echo '}'
  } > "$out/setup.rs"
  test "$(sed -n '71p' sys/process/unix/unix.rs)" = '        let (ours, theirs) = self.setup_io(default, needs_stdin)?;'
  test "$(sed -n '73,75p' sys/process/unix/unix.rs | sed 's/^[[:space:]]*//' | paste -sd ' ')" = 'if let Some(ret) = self.posix_spawn(&theirs, envp.as_ref())? { return Ok((ret, ours)); }'
  test "$(sed -n '140p' sys/process/unix/unix.rs)" = '                Ok(0) => return Ok((p, ours)),'
  test "$(sed -n '65,68p' sys/process/unix/unix.rs | sed 's/^[[:space:]]*//' | paste -sd ' ')" = 'return Err(io::const_error!( ErrorKind::InvalidInput, "nul byte found in provided data", ));'
  {
    echo '{'
    sed -n '467,475p' sys/process/unix/unix.rs | sed \
      -e 's/self.get_gid()/command.credentials.gid/; s/self.get_uid()/command.credentials.uid/' \
      -e 's/self.env_saw_path() \&\& !self.program_is_path()/io.changed_path_search(command)/' \
      -e 's/self.get_closures()/command.hooks/' \
      -e 's/self.get_groups().is_some()/false/; s/self.get_chroot().is_some()/false/'
    echo 'Ok(Some(()))'
    echo '}'
  } > "$out/fast-guard.rs"
  {
    echo '{'
    sed -n '62,75p' sys/process/unix/unix.rs | sed \
      -e 's/self.capture_env()/supervised_command::capture_environment::<K::EnvMap>(\&command.env,\&mut command.saw_nul)/' \
      -e 's/self.saw_nul()/command.saw_nul/' \
      -e 's/return Err(io::const_error!(/return Err(K::Error::invalid_command());/' \
      -e '/                ErrorKind::InvalidInput,/d' \
      -e '/                "nul byte found in provided data",/d' \
      -e '/^            ));$/d' \
      -e 's/self.setup_io(default, needs_stdin)/setup_io(io, command, default, needs_stdin)/' \
      -e '/let (ours, theirs) = setup_io/a proof_decl! { let ghost prepared_at = *io; let ghost selected = theirs; }' \
      -e 's/Some(ret) = self.posix_spawn(\&theirs, envp.as_ref())?/Some(_) = fast_guard(io, command)?/' \
      -e 's/return Ok((ret, ours));/unreachable!();/'
    echo 'let result = finish_spawn(io, command, attempt, verus_exec_expr!(Ghost(origin)), ours, theirs, envp.as_ref());'
    echo 'proof! { native_commit::retain(old(io),&prepared_at,io); assert(io.pipe_history().launches.last().0 == selected); }'
    echo 'result'
    echo '}'
  } > "$out/start.rs"
  sed -n '140s/.*Ok(0) => return \(.*\),/\1/p' sys/process/unix/unix.rs > "$out/spawn-success.rs"
  # Every initialized stdio field is stored in an owning wrapper. Pair locals
  # unwind in reverse binding order while completed structs drop in field order.
  test "$(sed -n '114,118p' "$common" | paste -sd ' ')" = 'pub struct ChildPipes {     pub stdin: ChildStdio,     pub stdout: ChildStdio,     pub stderr: ChildStdio, }'
  test "$(sed -n '120,123p' "$common" | paste -sd ' ')" = 'pub enum ChildStdio {     Inherit,     Explicit(c_int),     Owned(FileDesc),'
  grep -Fxq 'pub type ChildPipe = crate::sys::pipe::Pipe;' "$common"
  grep -Fxq 'pub type Pipe = FileDesc;' sys/pipe/unix.rs
  grep -Fxq 'pub struct FileDesc(OwnedFd);' sys/fd/unix.rs
  test "$(sed -n '298,302p' process.rs | paste -sd ' ')" = 'pub(crate) struct StdioPipes {     pub stdin: Option<imp::ChildPipe>,     pub stdout: Option<imp::ChildPipe>,     pub stderr: Option<imp::ChildPipe>, }'
  test "$(sed -n '/^pub struct Child {$/,/^}$/p' process.rs | grep -E '^    (pub[(]crate[)] handle|pub std(in|out|err)):' | sed 's/^ *//' | paste -sd '|')" = \
    'pub(crate) handle: imp::Process,|pub stdin: Option<ChildStdin>,|pub stdout: Option<ChildStdout>,|pub stderr: Option<ChildStderr>,'
  if grep -Eq '^impl Drop for (Child|Process) ' process.rs sys/process/unix/unix.rs; then exit 1; fi

  {
    echo '{'
    sed -n '269,274p' process.rs | sed 's/io\.\(stdin\|stdout\|stderr\)\.map(Child\(Stdin\|Stdout\|Stderr\)::from_inner)/match io.\1 { Some(pipe) => Some(map_\L\2\E(pipe)), None => None }/'
    echo '}'
  } > "$out/child.rs"
  for stream in Stdin Stdout Stderr; do
    case "$stream" in Stdin) line=380;; Stdout) line=450;; Stderr) line=520;; esac
    sed -n "''${line}s/Child$stream/Endpoint/p" process.rs > "$out/$stream.rs"
  done
  sed -n '1097s/self.inner.spawn(imp::Stdio::Inherit, true).map(Child::from_inner)/match start(io, command, attempt, Stdio::Inherit, true) { Ok(pair) => Ok(from_inner(pair)), Err(error) => Err(error) }/p' process.rs > "$out/spawn.rs"
  test "$(sed -n '2370p' process.rs)" = '        self.handle.id()'
  test "$(sed -n '990p' sys/process/unix/unix.rs)" = '        self.pid as u32'
  test "$(sed -n '1901p' ../../core/src/option.rs)" = '        mem::replace(self, None)'
  sed -n '220s/let _ = libc::close(self.fd.as_inner());/close_endpoint(io,end.inner, true)/p' os/fd/owned.rs > "$out/close.rs"

  sed -n '218s/crate::sys::fs::debug_assert_fd_is_open(self.fd.as_inner());/check_open(io,fd)/p' \
    os/fd/owned.rs > "$out/guard-owner-check.rs"
  {
    echo '{'
    sed -n '967,971p' sys/fs/unix.rs | sed \
      -e 's/core::ub_checks::check_library_ub()/io.library_ub_checks()/' \
      -e 's/unsafe { libc::fcntl(fd, libc::F_GETFD) }/library_getfd(io,fd)/' \
      -e 's/errno() == libc::EBADF/io.errno_word() == EBADF/' \
      -e 's/rtabort!("IO Safety violation: owned file descriptor already closed");/proof! { assert(false); } unreachable!();/'
    echo '}'
  } > "$out/guard-ub-check.rs"

  sed 's/end.inner, true/owner, false/' "$out/close.rs" > "$out/scope-drop.rs"

  grep -Fxq '        Ok(Self(self.0.try_clone()?))' sys/fd/unix.rs
  grep -Fxq '        self.as_fd().try_clone_to_owned()' os/fd/owned.rs
  {
    echo '{'
    sed -n '118p;128,129p' os/fd/owned.rs | sed \
      -e 's/libc::F_DUPFD_CLOEXEC/F_DUPFD_CLOEXEC/' \
      -e 's/cvt(unsafe { libc::fcntl(self.as_raw_fd(), cmd, 3) })/duplicate_once(io, fd.as_raw_fd(), cmd, 3, fd)/' \
      -e 's/Ok(unsafe { OwnedFd::from_raw_fd(fd) })/Ok(fd)/'
    echo '}'
  } > "$out/duplicate.rs"

  # Device and marker opens share File::open_c. Marker options pass through
  # the public forwarding methods into this same Unix options record.
  fs=sys/fs/unix.rs
  grep -Fxq '        OpenOptions(fs_imp::OpenOptions::new())' fs.rs
  grep -Fxq '        self.0.write(write);' fs.rs
  grep -Fxq '        self.as_inner_mut().mode(mode);' os/unix/fs.rs
  grep -Fxq '        self.0.create_new(create_new);' fs.rs
  grep -Fxq '        self._open(path.as_ref())' fs.rs
  grep -Fxq '        fs_imp::File::open(path, &self.0).map(|inner| File { inner })' fs.rs
  grep -Fxq '        run_path_with_cstr(path, &|path| File::open_c(path, opts))' "$fs"
  sed -n '35s/\&CStr = c/\&[u8; 9] = b/p' "$common" > "$out/null-path.rs"
  {
    echo '{'
    sed -n '1113,1124p' "$fs"
    echo '}'
  } > "$out/null-options.rs"
  sed -n '1128s/;/ /p' "$fs" > "$out/null-read.rs"
  sed -n '1131s/;/ /p' "$fs" > "$out/null-write.rs"
  sed -n '1143s/;/ /p' "$fs" > "$out/open-create-new.rs"
  sed -n '1151s/ as mode_t;/ as i32/p' "$fs" > "$out/open-mode.rs"
  {
    echo '{'
    sed -n '1155,1157p' "$fs" | sed -e 's/Ok(libc::\(O_[A-Z]*\))/Some(\1)/'
    echo '_ => None,'
    echo '} }'
  } > "$out/null-access.rs"
  {
    echo '{'
    sed -n '1180,1184p;1188,1189p' "$fs" | sed 's/return Err(io::Error::new(/return None;/'
    echo '_ => return None, }'
    sed -n '1200,1201p;1205p' "$fs" | sed 's/Ok(match/Some(match/;s/libc:://g'
    echo '_ => return None,'
    echo '}) }'
  } > "$out/null-create.rs"
  grep -Fxq 'pub struct File(FileDesc);' "$fs"
  grep -Fxq '        Self(unsafe { FromRawFd::from_raw_fd(raw_fd) })' sys/fd/unix.rs
  grep -Fxq '        Self { fd: ValidRawFd::new(fd).expect("fd != -1") }' os/fd/owned.rs
  test "$(sed -n '1735p' "$fs")" = '        self.0'
  test "$(sed -n '38p' "$fs")" = '    lstat as lstat64, off_t as off64_t, open as open64, stat as stat64,'
  grep -Fxq 'use libc::{dirent64, fstat64, ftruncate64, lseek64, lstat64, off64_t, open64, stat64};' "$fs"
  {
    echo '{'
    sed -n '1233,1236p;1241p' "$fs" | sed \
      -e 's/libc:://g; s/ as c_int//g' \
      -e 's/opts.get_access_mode()?/access/; s/opts.get_creation_mode()?/creation/; s/O_ACCMODE/mask/' \
      -e 's/let fd = cvt_r(|| unsafe { open64(path.as_ptr(), flags, opts.mode) })?;/(flags,opts.mode)/'
    echo '}'
  } > "$out/open-args.rs"
  {
    echo '{'
    sed -n '1241,1242p' "$fs" | sed \
      -e 's/cvt_r(|| unsafe { open64(path.as_ptr(), flags, opts.mode as c_int) })/retry_null(io,path,flags,mode)/' \
      -e 's/Ok(File(unsafe { FileDesc::from_raw_fd(fd) }))/Ok(fd)/'
    echo '}'
  } > "$out/null-open.rs"
  libc=${vendor}/libc-0.2.191/src/unix/linux_like
  {
    echo 'vstd::prelude::verus! {'
    sed -n -E '/^pub const O_(RDONLY|WRONLY):/p' "$libc/mod.rs"
    sed -n -E '/^pub const O_(CLOEXEC|ACCMODE):/p' "$libc/linux/musl/mod.rs"
    sed -n '/^pub const O_ACCMODE:/s/O_ACCMODE/GNU_ACCMODE/p' "$libc/linux/gnu/mod.rs"
    sed -n -E '/^pub const O_(CREAT|EXCL):/p' "$libc/linux/musl/b64/aarch64/mod.rs"
    sed -n '/^pub const EINTR:/p' "$libc/linux_l4re_shared.rs"
    echo '}'
  } | sed 's/pub const/pub(super) const/; s/c_int/i32/' > "$out/null-constants.rs"
  grep -Fxq 'pub type mode_t = u32;' "$libc/linux/mod.rs"
  for arch in aarch64 x86_64; do
    grep -Fxq 'pub const O_CLOEXEC: c_int = 0x80000;' "$libc/linux/gnu/b64/$arch/mod.rs"
    for flavor in gnu musl; do
      grep -Fxq 'pub const O_CREAT: c_int = 64;' "$libc/linux/$flavor/b64/$arch/mod.rs"
      grep -Fxq 'pub const O_EXCL: c_int = 128;' "$libc/linux/$flavor/b64/$arch/mod.rs"
    done
  done
  (
    cd ${muslSrc}
    sha256sum --check --strict <<'HASHES'
  ada3215946a79da13834950cdacab667c0bffdbb6bd7fbbb348bd0bf82fe2c88  src/fcntl/open.c
  4f9158fa2a76d09d5e51c432c47f3ea67eb5ded62b3964cb277791a4997b79c8  src/internal/syscall.h
  4eed462d9419cbaedeea23869fc24cd764ea5cdca6a219ad111a0c35a9a5d919  src/unistd/pipe2.c
  6dbdeac47ffce25607ce4b1ea6dcb6205ba7e03489ffc10e3ba5946a9c655cf7  src/fcntl/fcntl.c
  3ca3d2ad2511ee4d62703296643513c6e9cd90426927e0128684bbcb9d6f1e6f  src/unistd/pipe.c
  HASHES
    grep -Eq '^#define EINVAL[[:blank:]]+22$' arch/generic/bits/errno.h
    {
      echo '{'
      sed -n '24,28p' src/fcntl/fcntl.c | sed \
        -e 's/int ret = __syscall(SYS_fcntl, fd, F_DUPFD_CLOEXEC, arg);/let raw = io.fcntl_duplicate(opcode,source,command,minimum,fd);/' \
        -e 's/if (ret != -EINVAL) {/if raw != -22 {/' \
        -e 's/if (ret >= 0)/if raw >= 0 { proof_decl! { let ghost copied = *io; }/' \
        -e 's/__syscall(SYS_fcntl, ret, F_SETFD, FD_CLOEXEC);/proof! { io.descriptor_cut(); } repeat_cloexec(io,raw as i32,2,1); proof! { native_commit::retain(\&before,\&copied,io); } }/' \
        -e 's/return __syscall_ret(ret);/raw/'
      echo '} else {'
      echo 'proof_decl! { let ghost refused = *io; }'
      sed -n '30,37p' src/fcntl/fcntl.c | sed \
        -e 's/ret = __syscall(SYS_fcntl, fd, F_DUPFD_CLOEXEC, 0);/let probe = io.fcntl_duplicate(opcode,source,command,0,fd); proof! { native_commit::retain(\&before,\&refused,io); }/' \
        -e 's/if (ret != -EINVAL) {/if probe != -22 {/' \
        -e 's/if (ret >= 0) __syscall(SYS_close, ret);/if probe >= 0 { proof_decl! { let ghost temporary = *io; } let _ = io.kernel_close(closing,probe as i32); proof! { native_commit::retain(\&before,\&temporary,io); assert(current_slots(io) =~= current_slots(\&before)); } }/' \
        -e 's/return __syscall_ret(-EINVAL);/-22i64/' \
        -e 's/^[[:blank:]]*}$/} else {/' \
        -e 's/ret = __syscall(SYS_fcntl, fd, F_DUPFD, arg);/proof_decl! { let ghost retested = *io; } let plain = io.fcntl_duplicate(opcode,source,0,minimum,fd); proof! { native_commit::retain(\&before,\&retested,io); }/' \
        -e 's/if (ret >= 0) __syscall(SYS_fcntl, ret, F_SETFD, FD_CLOEXEC);/proof! { assert(plain < 0); }/' \
        -e 's/return __syscall_ret(ret);/plain/'
      echo '} } }'
    } > "$out/musl-owned-duplicate.rs"
    grep -Eq '^#define __NR_pipe2[[:blank:]]+59$' arch/aarch64/bits/syscall.h.in
    grep -Eq '^#define __NR_pipe2[[:blank:]]+293$' arch/x86_64/bits/syscall.h.in
    grep -Eq '^#define __NR_pipe[[:blank:]]+22$' arch/x86_64/bits/syscall.h.in
    ! grep -Eq '^#define __NR_pipe[[:blank:]]' arch/aarch64/bits/syscall.h.in
    grep -Eq '^#define __NR_fcntl[[:blank:]]+25$' arch/aarch64/bits/syscall.h.in
    grep -Eq '^#define __NR_fcntl[[:blank:]]+72$' arch/x86_64/bits/syscall.h.in
    grep -Eq '^#define ENOSYS[[:blank:]]+38$' arch/generic/bits/errno.h
    sed -n '7s/return syscall(SYS_pipe, fd);/io.raw_pipe(22,None,fds)/p' \
      src/unistd/pipe.c > "$out/musl-legacy-x86.rs"
    sed -n '9s/return syscall(SYS_pipe2, fd, 0);/io.raw_pipe(59,Some(0),fds)/p' \
      src/unistd/pipe.c > "$out/musl-legacy-arm.rs"
    {
      echo '{'
      sed -n '8,16p;18p;22p' src/unistd/pipe2.c | sed \
        -e 's/if (!flag) return pipe(fd);/proof! { assert(flags != 0); }/' \
        -e 's/int ret = __syscall(SYS_pipe2, fd, flag);/let raw = io.raw_pipe(opcode,Some(flags),fds);/' \
        -e 's/if (ret != -ENOSYS) return __syscall_ret(ret);/if raw != -38 { raw } else {/' \
        -e 's/if (flag & ~(O_CLOEXEC|O_NONBLOCK)) return __syscall_ret(-EINVAL);/proof! { assert((flags \& !(524288i32 | 2048i32)) == 0) by (bit_vector) requires flags == 524288; }/' \
        -e 's/ret = pipe(fd);/proof_decl! { let ghost rejected = *io; } let plain = legacy_pipe(io,fds,target); proof! { native_commit::retain(\&before,\&rejected,io); }/' \
        -e 's/if (ret) return ret;/if plain != 0 { plain } else {/' \
        -e 's/if (flag & O_CLOEXEC) {/proof! { assert((flags \& 524288i32) != 0) by (bit_vector) requires flags == 524288; } proof_decl! { let ghost opened = *io; }/' \
        -e 's/__syscall(SYS_fcntl, fd\[0\], F_SETFD, FD_CLOEXEC);/let rd = fds[0]; let read_word = io.set_pipe_flag(flag_opcode,rd,2,1); proof_decl! { let ghost read = *io; }/' \
        -e 's/__syscall(SYS_fcntl, fd\[1\], F_SETFD, FD_CLOEXEC);/let wr = fds[1]; let write_word = io.set_pipe_flag(flag_opcode,wr,2,1); proof! { native_commit::retain(\&opened,\&read,io); native_commit::retain(\&before,\&opened,io); pipe_marked(\&before,\&opened,io,rd,wr,read_word,write_word); }/' \
        -e 's/if (flag & O_NONBLOCK) {/proof! { assert((flags \& 2048i32) == 0) by (bit_vector) requires flags == 524288; }/' \
        -e 's/return 0;/0i64/'
      echo '} } }'
    } > "$out/musl-pipe.rs"
    # The 64-bit syscall gate lowers open to openat where SYS_open is absent.
    grep -Fxq '#define __sys_open_cp3(x,pn,fl,mo) __syscall_cp3(SYS_open, pn, (fl)|O_LARGEFILE, mo)' src/internal/syscall.h
    grep -Fxq '#define __sys_open_cp3(x,pn,fl,mo) __syscall_cp4(SYS_openat, AT_FDCWD, pn, (fl)|O_LARGEFILE, mo)' src/internal/syscall.h
    grep -Eq '^#define O_LARGEFILE[[:blank:]]+0400000$' arch/aarch64/bits/fcntl.h
    grep -Eq '^#define O_LARGEFILE[[:blank:]]+0100000$' arch/generic/bits/fcntl.h
    grep -Eq '^#define O_TMPFILE[[:blank:]]+020040000$' arch/aarch64/bits/fcntl.h
    grep -Eq '^#define O_TMPFILE[[:blank:]]+020200000$' arch/generic/bits/fcntl.h
    grep -Fxq '#define FD_CLOEXEC 1' include/fcntl.h
    for header in arch/aarch64/bits/fcntl.h arch/generic/bits/fcntl.h; do
      grep -Eq '^#define F_SETFD[[:blank:]]+2$' "$header"
      grep -Eq '^#define O_NONBLOCK[[:blank:]]+04000$' "$header"
      grep -Eq '^#define O_CREAT[[:blank:]]+0100$' "$header"
      grep -Eq '^#define O_CLOEXEC[[:blank:]]+02000000$' "$header"
    done
    {
      echo '{'
      sed -n '7p;9p;12p;14p;16p' src/fcntl/open.c | sed \
        -e 's/mode_t mode = 0;/let mut syscall_mode = 0u32;/' \
        -e 's/if ((flags \& O_CREAT) || (flags \& O_TMPFILE) == O_TMPFILE) {/if (flags_u32 \& O_CREAT as u32) != 0 || (flags_u32 \& tmpfile) == tmpfile {/' \
        -e 's/mode = va_arg(ap, mode_t);/syscall_mode = mode as u32;/' \
        -e 's/int fd = __sys_open_cp(filename, flags, mode);/match abi { Abi::Arm => OpenRequest { opcode:arm::__NR_OPENAT, start:Some(arm::AT_FDCWD), path, flags:flags_u32 | arm::O_LARGEFILE, mode:syscall_mode }, Abi::X86 => OpenRequest { opcode:x86::__NR_OPEN, start:None, path, flags:flags_u32 | x86::O_LARGEFILE, mode:syscall_mode } }/'
      echo '}'
    } > "$out/musl-open.rs"
    sed -n '17s/if (fd>=0 \&\& (flags \& O_CLOEXEC))/fd >= 0 \&\& (flags \& O_CLOEXEC as u32) != 0/p' src/fcntl/open.c > "$out/open-repeat.rs"
    grep -Fq '__syscall(SYS_fcntl, fd, F_SETFD, FD_CLOEXEC);' src/fcntl/open.c
    grep -Fq 'return __syscall_ret(fd);' src/fcntl/open.c
  )
  (
    cd "$TMPDIR"
    tar --use-compress-program=${xz.bin}/bin/xz -xf ${gnuSrc} --strip-components=1 --wildcards \
      '*/io/fcntl.h' '*/nptl/cancellation.c' '*/sysdeps/unix/sysdep.h' \
      '*/sysdeps/unix/sysv/linux/open64.c' '*/sysdeps/unix/sysv/linux/sysdep.h' \
      '*/sysdeps/unix/sysv/linux/fcntl64.c' '*/sysdeps/unix/sysv/linux/fcntl_nocancel.c' \
      '*/sysdeps/unix/sysv/linux/syscalls.list' \
      '*/sysdeps/unix/sysv/linux/bits/fcntl-linux.h' \
      '*/sysdeps/unix/sysv/linux/aarch64/bits/fcntl.h' '*/sysdeps/unix/sysv/linux/x86/bits/fcntl.h'
    sha256sum --check --strict <<'HASHES'
  91c6a8ff5eee5863af4f6b15b325741ef28c61c9ba5fe6c4e0168d3ecdabd254  io/fcntl.h
  cd92028ed11c634751d7fca1f5114c4de0fd0dc3092cf5e435560af0b0965443  nptl/cancellation.c
  386a679967870ed6dbec6fff5b0120d1b865a6e422575792b6eee374e8b873da  sysdeps/unix/sysdep.h
  5340aa674a446f71e94d22382179e2b42687096ba0fa842ebb37fdcc3abfe0bc  sysdeps/unix/sysv/linux/open64.c
  1a9e2c84a33536480b64ea3c4788ad458ae337bd11c937f8f892fa2b8e67678a  sysdeps/unix/sysv/linux/fcntl64.c
  039109d85b5bf40f746b48fd64ce406f07129728f3025d61362e2c02633b6d1a  sysdeps/unix/sysv/linux/fcntl_nocancel.c
  8f16f3485c532be1030c90a86770d19dcf74674d4480e2348b274b1ef3174c83  sysdeps/unix/sysv/linux/sysdep.h
  03f686b820b2bff6b4e19ca0463267148ab2e49386ea58abca6dc7fcd0725660  sysdeps/unix/sysv/linux/syscalls.list
  33ca5fffcf66a26c3c115c82ef3458f0147c86a4c6932645839d800a657222a3  sysdeps/unix/sysv/linux/bits/fcntl-linux.h
  fdfba4a3e1d7f6ce33fcab50a6c2ef80917a1c1bbd97f22deadfb697defe477d  sysdeps/unix/sysv/linux/aarch64/bits/fcntl.h
  385d7a9118790e783bb2c6273602faca25ffe71046606d1e3afbe19d5d67d4a8  sysdeps/unix/sysv/linux/x86/bits/fcntl.h
  HASHES
    grep -Fxq 'weak_alias (__libc_fcntl64, fcntl)' sysdeps/unix/sysv/linux/fcntl64.c
    grep -Fxq '  return __fcntl64_nocancel_adjusted (fd, cmd, arg);' sysdeps/unix/sysv/linux/fcntl64.c
    sed -n '63s/return INLINE_SYSCALL_CALL (fcntl64, fd, cmd, (void \*) arg);/io.fcntl_duplicate(opcode,source,command,minimum,fd)/p' \
      sysdeps/unix/sysv/linux/fcntl_nocancel.c > "$out/gnu-owned-duplicate.rs"
    sed -n -E 's/^pipe2[[:blank:]]+-[[:blank:]]+pipe2[[:blank:]]+i:fi[[:blank:]]+__pipe2[[:blank:]]+pipe2$/io.raw_pipe(opcode,Some(flags),fds)/p' \
      sysdeps/unix/sysv/linux/syscalls.list > "$out/gnu-pipe.rs"
    for arch in aarch64 x86; do
      grep -Eq '^# *define __O_LARGEFILE[[:blank:]]+0$' "sysdeps/unix/sysv/linux/$arch/bits/fcntl.h"
    done
    grep -Fxq '  (((oflag) & O_CREAT) != 0 || ((oflag) & __O_TMPFILE) == __O_TMPFILE)' io/fcntl.h
    grep -Eq '^# define O_CREAT[[:blank:]]+0100[[:blank:]]' sysdeps/unix/sysv/linux/bits/fcntl-linux.h
    grep -Fq '(020000000 | __O_DIRECTORY)' sysdeps/unix/sysv/linux/bits/fcntl-linux.h
    grep -Eq '^#define __O_DIRECTORY[[:blank:]]+040000$' sysdeps/unix/sysv/linux/aarch64/bits/fcntl.h
    grep -Eq '^# define __O_DIRECTORY[[:blank:]]+0200000$' sysdeps/unix/sysv/linux/bits/fcntl-linux.h
    {
      echo '{'
      sed -n '31p;33,34p;37p;39p;41,42p' sysdeps/unix/sysv/linux/open64.c | sed \
        -e 's/int mode = 0;/let mut syscall_mode = 0u32;/' \
        -e 's/if (__OPEN_NEEDS_MODE (oflag))/if (flags_u32 \& O_CREAT as u32) != 0 || (flags_u32 \& tmpfile) == tmpfile/' \
        -e 's/mode = va_arg (arg, int);/syscall_mode = mode as u32;/' \
        -e 's/return SYSCALL_CANCEL (openat, AT_FDCWD, file, oflag | O_LARGEFILE,/let opcode = if matches!(abi, Abi::Arm) { arm::__NR_OPENAT } else { x86::__NR_OPENAT }; OpenRequest { opcode, start:Some(arm::AT_FDCWD), path, flags:flags_u32,/' \
        -e 's/mode);/mode:syscall_mode }/'
      echo '}'
    } > "$out/gnu-open.rs"
    # Both GNU cancellation exits which return use the same unsigned error
    # comparison and thread-local errno write as the direct route.
    {
      echo '{'
      sed -n '77,79p' nptl/cancellation.c | sed \
        -e 's/return __glibc_unlikely (INTERNAL_SYSCALL_ERROR_P (r))/if (raw as u64) > 0xfffffffffffff000u64 {/' \
        -e 's/? SYSCALL_ERROR_LABEL (INTERNAL_SYSCALL_ERRNO (r))/(-1, -(raw as i32)) }/' \
        -e 's/: r;/else { (raw as i32,0) }/'
      echo '}'
    } > "$out/gnu-open-return.rs"
  )
  pal=sys/pal/unix/mod.rs
  sed -n '240s/t.is_minus_one()/raw == -1/;240s/io::Error::last_os_error()/error/;240s/Ok(t)/Ok(raw)/;240p' "$pal" > "$out/open-cvt.rs"
  # The same cvt_r decision follows each libc open. The caller proves
  # its own descriptor and namespace effects at the return from f().
  sed -n '250,253p' "$pal" | sed \
    -e 's/cvt(f())/answer/' \
    -e 's/Err(ref e) if e.is_interrupted()/Err(error) if crate::native_direct_output::interrupted(error)/' \
    > "$out/open-decision.rs"

  # The fork child uses the prepared peer descriptors before credentials,
  # group changes and hooks. Lower cvt_r's closure to an explicit source and
  # destination, retaining the retry and first-error branches from Rust.
  pal=sys/pal/unix/mod.rs
  grep -Fxq '        Error::from_raw_os_error(errno())' io/error.rs
  grep -Fxq '            ErrorData::Os(code) => is_interrupted(code),' ../../core/src/io/error.rs
  grep -Fxq '    errno == libc::EINTR' sys/io/error/unix.rs
  test "$(sed -n '104p' sys/process/unix/unix.rs)" = '            let Err(err) = unsafe { self.do_exec(theirs, envp.as_ref()) };'
  {
    echo '{'
    sed -n '484,487p;491p' "$common"
    echo '}'
  } > "$out/child-fd.rs"
  sed -n '240s/t.is_minus_one()/raw == -1/;240s/io::Error::last_os_error()/errno/;240s/Ok(t)/Ok(())/;240p' "$pal" > "$out/dup-cvt.rs"
  {
    cat <<'VERUS'
    #[verus_spec(invariant prefix(start,io.moves()), start == old(io).moves(),
        interrupts(io.moves(),start.len() as int,source,target), io.table() == old(io).table(),
        preserves_launch_context(old(io),io),
        decreases io.interruptions(),
    )]
    loop {
  VERUS
    echo 'proof_decl! { let ghost prior = io.moves(); }'
    sed -n '250,253p' "$pal" | sed \
      -e 's/cvt(f())/dup2(io, source, target)/' \
      -e 's/Err(ref e) if e.is_interrupted() => {}/Err(e) if e == EINTR => { proof! { retain_interrupt(prior, io.moves(), start, source, target); } }/' \
      -e 's/other => return other/other => { proof! { finish_move(prior, io.moves(), start, source, target, other); } return other; }/'
    echo '}'
  } > "$out/dup-retry.rs"
  {
    echo '{'
    sed -n '290,298p' sys/process/unix/unix.rs | sed -E \
    -e 's/if let Some\(fd\) = stdio\.([a-z]+)\.fd\(\) \{/let fd = stdio.\1.fd();/' \
    -e 's/cvt_r\(\|\| libc::dup2\(fd, libc::STDIN_FILENO\)\)\?;/route!(0, fd, (), (s0), r0, s1);/' \
    -e 's/cvt_r\(\|\| libc::dup2\(fd, libc::STDOUT_FILENO\)\)\?;/route!(1, fd, (r0), (s0,s1), r1, s2);/' \
    -e 's/cvt_r\(\|\| libc::dup2\(fd, libc::STDERR_FILENO\)\)\?;/route!(2, fd, (r0,r1), (s0,s1,s2), r2, s3);/' \
    -e '/^[[:space:]]*}$/d'
    echo 'finished!(Ok(()), (s0,s1,s2,s3), (r0,r1,r2));'
    echo 'Ok(())'
    echo '}'
  } > "$out/remap.rs"

  guard=${../src/process/stdio.rs}
  rustix_flags=${vendor}/rustix-1.1.6/src/backend/linux_raw/fs/types.rs
  grep -Fxq '        const PATH = linux_raw_sys::general::O_PATH;' "$rustix_flags"
  grep -Fxq '        const CLOEXEC = linux_raw_sys::general::O_CLOEXEC;' "$rustix_flags"
  for arch in aarch64 x86_64; do
    uapi=${vendor}/linux-raw-sys-0.12.1/src/$arch/general.rs
    grep -Fxq 'pub const O_PATH: u32 = 2097152;' "$uapi"
    grep -Fxq 'pub const O_CLOEXEC: u32 = 524288;' "$uapi"
    grep -Fxq 'pub const F_DUPFD: u32 = 0;' "$uapi"
    case "$arch" in aarch64) pipe2=59;; x86_64) pipe2=293;; esac
    grep -Fxq "pub const __NR_pipe2: u32 = $pipe2;" "$uapi"
  done
  grep -Fxq '    protect(&mut Native, command, 0)' "$guard"
  grep -Fxq '        command.spawn()' "$guard"
  {
    echo '{'
    sed -n '/^    fn reserve(/,/^    }/p' "$guard" | sed '1d;$d' | sed \
      -e 's/super::invocation::descriptor_flags(\([^)]*\))/descriptor_flags(io,\1)/' \
      -e 's/io::Error::last_os_error()/io.last_error()/' \
      -e 's/error.raw_os_error() != Some(libc::EBADF)/io.error_number(\&error) != EBADF/' \
      -e 's/open(c"\([^"]*\)", /open_root(io,verus_exec_expr!(Ghost(before)),slot,b"\1", /' \
      -e 's/OFlags::PATH/PATH_FLAG/; s/OFlags::CLOEXEC/CLOEXEC_FLAG/; s/Mode::empty()/0/' \
      -e 's/drop(owner)/close_holder(io, owner)/' \
      -e 's/io::Error::other(CONFLICT)/io.conflict(CONFLICT)/'
    echo '}'
  } > "$out/reserve-stdio.rs"
  {
    echo '{'
    sed -n '/^    fn release(/,/^    }/p' "$guard" | sed '1d;$d; s/drop(owner)/close_holder(io, owner)/'
    echo '}'
  } > "$out/release-stdio.rs"
  app=${../src/process.rs}
  {
    echo '{'
    sed -n '/^impl launch::Parent for LinuxLaunch/,/^}/p' "$app" | \
      sed -n '/^    fn spawn(/,/^    }/p' | sed '1,/^    ) ->/d;$d' | sed \
        -e 's/stdio::spawn(command)/guarded_spawn(io, command)/' \
        -e '/drop(handle.stdin.take())/i proof_decl! { let ghost spawned_at = io.kernel; } proof! { closed_input_frame(io.kernel.table(),initial,endpoint(handle.stdin),endpoint(handle.stdout),endpoint(handle.stderr)); }' \
        -e 's/drop(handle.\(stdin\|stdout\|stderr\).take())/close_input(\&mut io.kernel, handle.\1.take())/' \
        -e '/close_input(/a proof! { native_commit::retain(\&old(io).kernel,\&spawned_at,\&io.kernel); }'
    echo '}'
  } > "$out/adapter.rs"
  {
    echo '{'
    sed -n '/^impl launch::Parent for LinuxLaunch/,/^}/p' "$app" |
      sed -n '/^    fn release_child(/,/^    }/p' | sed '1,/^    ) ->/d;$d;s/drop(child.handle)/close_child(io, child.handle)/'
    echo '}'
  } > "$out/release-child.rs"
  sed -n '/^impl supervision::DirectChild for LinuxChild/,/^}/p' "$app" | \
    sed -n '/^    fn has_output_pipes(/,/^    }/p' | sed '1d;$d' > "$out/admit.rs"
  sed -n '/^impl supervision::DirectChild for LinuxChild/,/^}/p' "$app" | \
    sed -n '/^    fn pid(/,/^    }/p' | sed '1d;$d' | \
    sed 's/Pid::from_child(\&self.handle).as_raw_pid()/pid(\&self.handle)/' > "$out/pid.rs"

  for f in pipe musl-pipe musl-legacy-arm musl-legacy-x86 gnu-pipe stdio setup start spawn-success child close Stdin Stdout Stderr spawn adapter release-child admit pid reserve-stdio release-stdio guard-owner-check guard-ub-check scope-drop child-fd dup-cvt dup-retry remap duplicate gnu-owned-duplicate musl-owned-duplicate null-path null-options null-read null-write open-mode open-create-new open-args open-repeat null-access null-create null-open null-constants open-decision open-cvt musl-open gnu-open gnu-open-return; do
    test -s "$out/$f.rs"
  done
''
