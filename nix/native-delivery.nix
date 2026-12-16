{
  gnuSrc,
  muslSrc,
  runCommand,
  stdenv,
  vendor,
  xz,
}:
runCommand "linux-native-delivery" { } ''
  mkdir -p "$out"
  app=${../src/process.rs}
  linux=${../src/process/linux.rs}
  sed -n '/^const WATCHED:/,/^};/p' "$linux" | sed 's/libc:://g' > "$out/watched.rs"

  # Pass the abstract signal set and receipt fields instead of C pointers.
  {
    echo '{'
    awk '/^pub[(]super[)] fn receive_signal\(/,/^}/' "$linux" | sed '1,/^).*{$/d;$d' | sed \
      -e 's/MaybeUninit::<libc::siginfo_t>::zeroed()/None/' \
      -e 's/unsafe { libc::sigwaitinfo(watched, info.as_mut_ptr()) }/libc_wait(io, watched_set, \&mut info)/' \
      -e 's/check_errno(number)/check_errno(io, number)/; s/libc::EINTR/EINTR/; s/io::Error::from_raw_os_error(error)/error/' \
      -e 's/Signal::from_named_raw(number)/named(number)/' \
      -e 's/unsafe { info.assume_init_ref().si_code } == libc::SI_KERNEL/read_code(info) == SI_KERNEL/'
    echo '}'
  } > "$out/receive.rs"
  {
    echo '{'
    awk '/^fn check_errno\(/,/^}/' "$linux" | sed '1d;$d' |       sed 's/unsafe { \*libc::__errno_location() }/io.errno()/'
    echo '}'
  } > "$out/errno.rs"
  sed 's/io.errno()/io.receive_errno()/' "$out/errno.rs" > "$out/receive-errno.rs"
  {
    echo '{'
    awk '/^pub[(]super[)] fn watched_signals\(/,/^}/' "$linux" | sed '1d;$d' | sed \
      -e '/^    unsafe {$/d; /^    }$/d' \
      -e 's/std::mem::zeroed()/Mask { word: 0 }/' \
      -e 's/libc::sigemptyset(\&raw mut watched);/sigemptyset(libc, \&mut watched);/' \
      -e '/for number in WATCHED.members() {/c\        let members = WATCHED.members(); let mut i = 0; #[verus_spec(invariant i <= members.len(), members@ == seq![1,15,10,12,2,3,20,21,22,18,17], watched.word == prefix(members@, i as nat), forall|j:int| 0 <= j < members.len() ==> 1 <= #[trigger] members@[j] < 32, decreases members.len() - i)] while i < members.len() { let number = members[i];' \
      -e 's/libc::sigaddset(\&raw mut watched, number);/sigaddset(libc, \&mut watched, number); proof! { assert(prefix(members@,(i + 1) as nat) == (prefix(members@,i as nat) | (1u64 << ((number - 1) as u32)))); } i += 1;/'
    echo '}'
  } > "$out/mask.rs"
  sed -i '/^        watched$/i\        proof! { complete_mask(members@); }' "$out/mask.rs"

  {
    echo 'verus_exec_expr!({'
    sed -n '/^pub fn exit_status(status: WaitStatus) -> i32 {$/,/^}$/p' "$app" |
      sed '1d;$d;s/completion::propagate(\&mut LinuxExit, status)/completion::propagate(io, status)/'
    echo '})'
  } > "$out/exit.rs"
  sed -n '/^impl completion::ExitIo for LinuxExit/,/^}/p' "$linux" > "$TMPDIR/exit"
  exit_body() {
    {
      echo 'verus_exec_expr!({'
      awk -v start="^    fn $1[(]" '$0 ~ start,/^    }/' "$TMPDIR/exit" | sed '1d;$d' | sed \
        -e 's/unsafe { libc::signal(signal, libc::SIG_DFL) };/reset(\&mut self.native, signal, 0)/' \
        -e 's/unsafe { libc::raise(signal) };/raise(\&mut self.native, signal)/' \
        -e '/^        unsafe {$/d; /^        }$/d' \
        -e 's/std::mem::zeroed()/Mask { word: 0 }/' \
        -e 's/libc::sigemptyset(\&raw mut only)/abi::sigemptyset(self.native.exit_libc(), \&mut only)/' \
        -e 's/if libc::sigaddset(\&raw mut only, signal) != 0/if !abi::add_if_admitted(self.native.exit_libc(), \&mut only, signal)/' \
        -e 's/libc::sigprocmask(libc::SIG_UNBLOCK, \&raw const only, std::ptr::null_mut())/unblock_one(\&mut self.native, SIG_UNBLOCK, only, false, Ghost(signal))/'
      echo '})'
    } > "$out/exit-$1.rs"
  }
  for method in reset unblock raise; do
    exit_body "$method"
  done

  body() {
    local start="$1"
    shift
    echo '{'
    awk -v start="$start" '$0 ~ start,/^    }/' "$linux" | sed '1d;$d' | sed "$@"
    echo '}'
  }
  {
    echo '{'
    awk '/^    pub fn run_command[(]/,/^    }/' "$app" | sed '1d;$d' |
      sed 's/Self::run_command_report(\([^,]*\), \([^,]*\), /run_command(pipes, \1, \2, signals, process, target, \&mut Silent, /'
    echo '}'
  } > "$out/public-run-command.rs"
  awk '/^    fn run_command_report[(]/,/^    }$/' "$app" |
    sed '1,/ -> RunReport {$/d;$d' > "$TMPDIR/report-command"
  head -n 1 "$TMPDIR/report-command" |
    sed 's/linux::supervise(/supervise_command(parent, /;s/lease);/lease, signals, kernel, arch, libc); (report,command)/' |
    { echo '{'; cat; echo '}'; } > "$out/run-command.rs"
  {
    echo '{'
    echo 'let mut written = None;'
    tail -n +2 "$TMPDIR/report-command" |
      sed -e 's/RunOutcome::/launch::CommandResult::/' \
        -e 's/launch_failed(name, command.get_program(), error);/written = Some(diagnostic.write(\&mut actor, name, command.program_word(), error));/' \
        -e 's/drop(command);/let retiring = verus_exec_expr!(Ghost(actor)); let (actor,callbacks) = command_drop::release(actor,command);/' \
        -e 's/^        report$/        (report,retiring,actor,callbacks,written)/'
    echo '}'
  } > "$out/report-retire.rs"
  test "$(wc -l < "$out/run-command.rs")" -eq 3
  test "$(wc -l < "$out/report-retire.rs")" -gt 4
  {
    echo '{'
    sed -n '/^pub(super) fn supervise(/,/^}$/p' "$linux" | sed '1d;$d' | sed \
      -e 's/launch::run(/drive(/;s/\&mut LinuxLaunch { saved: \(.*\) },/parent, \1,/' \
      -e 's/\&mut LinuxSignalIo,/signals,/' \
      -e 's/rustix::process::getpid().as_raw_pid()/getpid(kernel, arch)/' \
      -e 's/\&watched_signals(),/\&watched_signals(libc), expected,/'
    echo '}'
  } > "$out/supervise-command.rs"
  body '^    fn protect[(]' 's/self.saved/*saved/' > "$out/protect-guard.rs"
  {
    echo '{'
    sed -n '/^impl launch::Parent for LinuxLaunch {$/,/^}$/p' "$linux" |
      sed -n '/^    fn release[(]/,/^    }/p' | sed '1d;$d;s/self.saved/*saved/'
    echo '}'
  } > "$out/release-guard.rs"
  test "$(wc -l < "$out/release-guard.rs")" -gt 2
  body '^    fn drop[(]' \
    's/self.saved.take()/saved.take()/;s/setup.restore(\&mut LinuxSignalIo)/setup.restore(signals)/' > "$out/drop-guard.rs"

  # The sigset_t buffer is 128 bytes. On LP64 Linux its first 64-bit
  # word contains the whole signal domain. Zeroed Rust storage supplies the tail.
  cd "$TMPDIR"
  tar --use-compress-program=${xz.bin}/bin/xz -xf ${gnuSrc} --strip-components=1 --wildcards \
    '*/signal/sigempty.c' '*/signal/sigaddset.c' \
    '*/sysdeps/unix/sysv/linux/sigsetops.h' \
    '*/sysdeps/unix/sysv/linux/bits/types/__sigset_t.h' \
    '*/sysdeps/unix/sysv/linux/internal-signals.h' \
    '*/sysdeps/unix/sysv/linux/bits/signum-arch.h' '*/bits/signum-generic.h' \
    '*/sysdeps/posix/raise.c' '*/sysdeps/posix/signal.c' '*/signal/sigaction.c' '*/stdlib/abort.c' '*/nptl/pthread_kill.c' \
    '*/nptl/pthread_sigmask.c' '*/sysdeps/unix/sysv/linux/libc_sigaction.c' \
    '*/sysdeps/unix/sysv/linux/sigprocmask.c' \
    '*/sysdeps/unix/sysv/linux/sigwaitinfo.c' '*/sysdeps/unix/sysv/linux/sigtimedwait.c' \
    '*/sysdeps/unix/sysv/linux/kernel-features.h' '*/nptl/cancellation.c' '*/sysdeps/unix/sysdep.h' \
    '*/sysdeps/unix/sysv/linux/aarch64/syscall_cancel.S' '*/sysdeps/unix/sysv/linux/x86_64/syscall_cancel.S' \
    '*/sysdeps/unix/sysv/linux/aarch64/arch-syscall.h' '*/sysdeps/unix/sysv/linux/x86_64/64/arch-syscall.h' \
    '*/sysdeps/unix/sysv/linux/bits/siginfo-consts.h'
  sha256sum --check --strict <<'HASHES'
  446d1c74e9b04c359f3b6b6b875019d949052b967eb5c6480e7d2f7e469df6b9  sysdeps/unix/sysv/linux/sigwaitinfo.c
  6c2597a35e6a3e6bb86b905229994b69a72983e4e13a47aed93f35fc2d85a22e  sysdeps/unix/sysv/linux/sigtimedwait.c
  bbb8ab5aed26002dd50de8ce0f95acde802dc4f562779ececfa9198beaa0afaf  sysdeps/unix/sysv/linux/kernel-features.h
  cd92028ed11c634751d7fca1f5114c4de0fd0dc3092cf5e435560af0b0965443  nptl/cancellation.c
  386a679967870ed6dbec6fff5b0120d1b865a6e422575792b6eee374e8b873da  sysdeps/unix/sysdep.h
  f0ecf5320282f50e2e3e750268061c404a499045f7ef0e487242b89977b0e8e2  sysdeps/unix/sysv/linux/aarch64/syscall_cancel.S
  61fb63f8b6e3a139a8e3c2f5f3a3f8971817ba463f54eeb905c661015fa44018  sysdeps/unix/sysv/linux/x86_64/syscall_cancel.S
  35baefa3a44cc71c0446cf09c90daa3a099f8f5584f802d69288e64a08851969  sysdeps/unix/sysv/linux/bits/siginfo-consts.h
  29ecbc1f5c91f6455904f2ba653744dac471be7ff49ee744fcdf03742ef69113  signal/sigempty.c
  dcb03249ef1d316ab1c228f6c7820cee3c3b4a816fc353edf49addfd3b8b1f94  signal/sigaddset.c
  f6a032b90f3ef436d337b0a1c3290fbea5ceccc142c989b2c4ba44f2f514896c  sysdeps/unix/sysv/linux/sigsetops.h
  05291a7d38bb1d0da1ed01c09fe85fa2b1f4d5bc708e06bb930efec672db08d5  sysdeps/unix/sysv/linux/bits/types/__sigset_t.h
  5e328843535217693bbe8b1e2fa3c393cb20cf637b49e0d3ace21b10ab7e261e  sysdeps/unix/sysv/linux/internal-signals.h
  a369d13c5ba9c9a1ce656000a58b2aed5938bc61a788136403a5abb59a701c65  sysdeps/posix/raise.c
  7df7f49233a79f0641dc98fa275b3992c173935f77311247ddfb01d9d2065d99  sysdeps/posix/signal.c
  7a3cf99d4ba2ee55f2283776e235b02f0d4ad5c8381df2842eca26de52b58932  signal/sigaction.c
  3211db61097ae3554efc786ece2b3880dee828e80cd076cd9e73034c5dbc6770  stdlib/abort.c
  080fa719751e59adc721fcb50c0fabe6668b502cc1376cb39cc954638c895480  nptl/pthread_kill.c
  e8579f9874a86e0e7c7c6f681a469ebdc2bc49c964fc7eed487af5ec66e6573d  nptl/pthread_sigmask.c
  b2e1759382088711247dfd2e672531a540a26f962318c080593a124ea8417dbe  sysdeps/unix/sysv/linux/libc_sigaction.c
  a0215914d7ef65cf68dec9062e4abc3367208fa4b5e0a40321e730497f815a53  sysdeps/unix/sysv/linux/sigprocmask.c
  HASHES
  grep -Fq '__pthread_kill (__pthread_self (), sig)' sysdeps/posix/raise.c
  grep -Fq 'if (pd == THREAD_SELF)' nptl/pthread_kill.c
  block() { echo 'verus_exec_expr!({'; cat; echo '})'; }
  grep -Fxq 'weak_alias (__bsd_signal, signal)' sysdeps/posix/signal.c
  grep -Fq 'kact.k_sa_handler = act->sa_handler;' sysdeps/unix/sysv/linux/libc_sigaction.c
  sed -n '34,35p;41,45p' sysdeps/posix/signal.c | sed \
    -e 's/if (handler == SIG_ERR || sig < 1 || sig >= NSIG/if handler == usize::MAX || number < 1 || number >= 65/' \
    -e 's/|| is_internal_signal (sig))/|| matches!(number, 32 | 33) { return false; }/' \
    -e 's/act.sa_handler = handler;/let mut act = empty_action(); act.sa_sigaction = handler;/' \
    -e 's/__sigemptyset (\&act.sa_mask)/abi::sigemptyset(Libc::Gnu, \&mut act.sa_mask)/' \
    -e 's/__sigaddset (\&act.sa_mask, sig);/add_to_empty(\&mut act.sa_mask, number);/' \
    -e 's/__sigismember (\&_sigintr, sig) ? 0 : SA_RESTART/if io.interrupted(number) { 0 } else { SA_RESTART }/' \
    -e 's/if (__sigaction (sig, \&act, \&oact) < 0)/protected_sigaction(io, number, act)/' | block > "$out/gnu-reset.rs"
  grep -Fq 'if (sig <= 0 || sig >= NSIG || is_internal_signal (sig))' signal/sigaction.c
  grep -Fq 'INTERNAL_SYSCALL_CALL (rt_sigprocmask, SIG_BLOCK, &sigall_set, oset,' sysdeps/unix/sysv/linux/internal-signals.h
  grep -Fq 'INTERNAL_SYSCALL_CALL (rt_sigprocmask, SIG_SETMASK, set, NULL,' sysdeps/unix/sysv/linux/internal-signals.h
  grep -Fq '.__val = {[0 ...  __NSIG_WORDS-1 ] =  -1 }' sysdeps/unix/sysv/linux/internal-signals.h
  protected_action() {
    { echo 'let mut set = Mask { word: 0 };'; cat; } | sed \
      -e 's/if (sig == SIGABRT) {/if number == SIGABRT {/' \
      -e 's/__block_all_sigs(\&set);/set = private_mask(io,SIG_BLOCK,Mask { word:u64::MAX },true,Ghost(number));/' \
      -e 's/UNLOCK(__abort_lock);/io.abort_unlock();/' \
      -e 's/LOCK(__abort_lock);/io.abort_lock();/' \
      -e 's/int r = __libc_sigaction *(sig, \(act, oact\|sa, old\));/let ghost pre_action = *io; let r = install_default(io, number, input); let ghost post_action = *io;/' \
      -e 's/__restore_sigs(\&set);/private_mask(io,SIG_SETMASK,set,false,Ghost(number));/' \
      -e 's/return r;/proof { finish_reset(\&start, \&pre_action, \&post_action, io, number, r, input); } r/' \
      -e '/^$/d' | block
  }
  sed -n '36,44p' signal/sigaction.c | sed \
    -e 's/if (sig == SIGABRT)$/if (sig == SIGABRT) {/' \
    -e 's/.*__abort_lock_wrlock.*/__block_all_sigs(\&set);\nLOCK(__abort_lock);\n}/' \
    -e 's/.*__abort_lock_unlock.*/UNLOCK(__abort_lock);\n__restore_sigs(\&set);\n}/' | protected_action > "$out/protected-sigaction.rs"
  test "$(sed -n '62,63p;69,70p' stdlib/abort.c | xargs)" = \
    'internal_signal_block_all (set); __libc_rwlock_wrlock (lock); __libc_rwlock_unlock (lock); internal_signal_restore_set (set);'
  sed -n '42,44p' nptl/pthread_kill.c | sed \
    -e 's/pid_t tid = INTERNAL_SYSCALL_CALL (gettid);/let tid = io.gettid();/' \
    -e 's/int ret = INTERNAL_SYSCALL_CALL (tgkill, __getpid (), tid, signo);/let pid = io.getpid(); let ret = thread_send(io, opcode, [pid as i64,tid as i64,number as i64,0,0,0], Ghost(number));/' \
    -e 's/return INTERNAL_SYSCALL_ERROR_P (ret) ? INTERNAL_SYSCALL_ERRNO (ret) : 0;/ret/' | block > "$out/gnu-raise.rs"
  grep -Eq '^#define __SIGRTMIN[[:space:]]+32$' sysdeps/unix/sysv/linux/bits/signum-arch.h
  grep -Eq '^#define __SIGRTMAX[[:space:]]+64$' sysdeps/unix/sysv/linux/bits/signum-arch.h
  grep -Eq '^#define _NSIG[[:space:]]+\(__SIGRTMAX \+ 1\)$' bits/signum-generic.h
  sed -n '27,28p' signal/sigaddset.c |
    sed -e 's/if (set == NULL || signo <= 0 || signo >= NSIG/if number <= 0 || number >= 65/'       -e 's/is_internal_signal (signo))/matches!(number, 32 | 33) { return false; }/' | sed '1i {' | sed '$a }' > "$out/gnu-admit.rs"
  ops=sysdeps/unix/sysv/linux/sigsetops.h
  # Mask admission checks the range and reserved values before editing word zero.
  # One iteration of the GNU clearing loop writes word zero.
  sed -n '54s/set->__val\[cnt\] = 0;/{ mask.word = 0; }/p' "$ops" > "$out/gnu-empty.rs"
  {
    echo '{'
    sed -n '102,104p' "$ops" | sed \
      -e 's/unsigned long int mask = __sigmask (sig);/let bit = 1u64 << (((number - 1) % 64) as u32);/' \
      -e 's/int word = __sigword (sig);/let word = (number - 1) \/ 64; proof! { assert(word == 0); }/' \
      -e 's/set->__val\[word\] |= mask;/mask.word |= bit;/'
    echo '}'
  } > "$out/gnu-add.rs"

  # LP64 selects the one-call GNU time64 path. Both supported syscall
  # headers provide the native number and no distinct time64 alternate.
  gnu_linux=sysdeps/unix/sysv/linux
  grep -Fq '__WORDSIZE == 64' "$gnu_linux/kernel-features.h"
  grep -Fq 'define __NR_rt_sigtimedwait_time64 __NR_rt_sigtimedwait' "$gnu_linux/sigtimedwait.c"
  grep -Fxq '#define __NR_rt_sigtimedwait 137' "$gnu_linux/aarch64/arch-syscall.h"
  grep -Fxq '#define __NR_rt_sigtimedwait 128' "$gnu_linux/x86_64/64/arch-syscall.h"
  sed -n 's/^#define __NR_tgkill \([0-9]*\)$/\1i64/p' "$gnu_linux/aarch64/arch-syscall.h" > "$out/aarch64-tgkill.rs"
  sed -n 's/^#define __NR_tgkill \([0-9]*\)$/\1i64/p' "$gnu_linux/x86_64/64/arch-syscall.h" > "$out/x86_64-tgkill.rs"
  for header in "$gnu_linux/aarch64/arch-syscall.h" "$gnu_linux/x86_64/64/arch-syscall.h"; do
    if grep -q 'rt_sigtimedwait_time64' "$header"; then exit 1; fi
  done
  grep -Fq '#define __NSIG_WORDS (ALIGN_UP ((_NSIG - 1), ULONG_WIDTH) / ULONG_WIDTH)' "$ops"
  grep -Fq '#define __NSIG_BYTES (__NSIG_WORDS * (ULONG_WIDTH / UCHAR_WIDTH))' "$ops"
  grep -Fq 'result == -EINTR && cancel_enabled_and_canceled (ch)' nptl/cancellation.c
  sed -n '25s/return __sigtimedwait (set, info, NULL);/gnu_sigtimedwait(io, set, info, 0)/p' \
    "$gnu_linux/sigwaitinfo.c" > "$out/gnu-sigwaitinfo.rs"
  {
    echo '{'
    sed -n '31,32p;61,62p;64p' "$gnu_linux/sigtimedwait.c" | sed \
      -e 'N; s/result = SYSCALL_CANCEL (rt_sigtimedwait_time64, set, info, timeout,\n[[:space:]]*__NSIG_BYTES);/let result = gnu_return(raw_receive(io,nr,set,info,timeout,8)).0;/' \
      -e 's/if (result != -1 \&\& info != NULL \&\& info->si_code == SI_TKILL)/if result != -1 \&\& *info == Some(SI_TKILL) {/' \
      -e 's/info->si_code = SI_USER;/*info = Some(SI_USER); }/; s/return result;/result/'
    echo '}'
  } > "$out/gnu-sigtimedwait.rs"

  # The active 64-bit musl route has no timeout and retries raw EINTR.
  (
    cd ${muslSrc}
    sha256sum --check --strict <<'HASHES'
  81bb0d0abe09554c24ee017b7330294a32eaaa9fa1554c5fc14f826336616a5f  src/signal/sigwaitinfo.c
  b4a019683d8993f48d6337acb3587fa522c45bc02e138d7c78008bf7918f702f  src/signal/sigtimedwait.c
  9bf39f2e3d932dcee04e145bc7fce93f2f6908d08f3a0512a20d642450c437c2  src/thread/__syscall_cp.c
  aedb26402bbafc18e00129040379d906f9e391302e41752584e3ac1ac3259fb1  src/thread/pthread_cancel.c
  5216f39b30b3a5ba66cbba9b1d5096f76de744110977d6be84b08d5fbc033a53  src/thread/aarch64/syscall_cp.s
  3d84c844e6a26b934f80fd35e0c7d814b184e489fdd71cd95b176b8ed15be618  src/thread/x86_64/syscall_cp.s
  4f9158fa2a76d09d5e51c432c47f3ea67eb5ded62b3964cb277791a4997b79c8  src/internal/syscall.h
  9cd943f0b64dc05f8e4e6e44ed996c37c26e11a6fcbcb6c909efc74fa3fe63b3  src/signal/sigemptyset.c
  cd1ca87b0c108ddb9fbb90f0fb869c9f051aacb0b483d542d2a7588873f7e558  src/signal/sigaddset.c
    5ffb46a04122de060329c46c1d3a0410db1fd9a629745bba75525365dfc01cd0  src/signal/signal.c
    f552c570774c9092b83cae411681e9036550dbf8078348b06a1abf8171ce3646  src/signal/sigaction.c
    48c66663ec46741ef28ff42d21a6bc61cf44d65896271c3515209872e9b1f6bf  src/signal/sigprocmask.c
    2c662f584cb042b82cf69608aeb11a27bde26066610877fbfc7a5f8de29d43fc  src/signal/raise.c
    c0288b630002171684c42830f219ac2bc94a108f52e18dcddbd7405b3d5477e7  src/signal/block.c
    a08decb52c73a8e01d47f1ff8afd9c18e7ac942a66037aba5402e5daa387b079  src/thread/pthread_sigmask.c
  HASHES
    grep -Fq '__syscall(SYS_rt_sigprocmask, SIG_BLOCK, &app_mask, set, _NSIG/8)' src/signal/block.c
    grep -Fq '__syscall(SYS_rt_sigprocmask, SIG_BLOCK, &all_mask, set, _NSIG/8)' src/signal/block.c
    grep -Fq '__syscall(SYS_rt_sigprocmask, SIG_SETMASK, set, 0, _NSIG/8)' src/signal/block.c
    test "$(sed -n '11p' src/signal/block.c)" = "$(printf '\t-1UL')"
    grep -Fq 'ksa.handler = sa->sa_handler;' src/signal/sigaction.c
    grep -Fq 'if ((uintptr_t)sa->sa_handler > 1UL)' src/signal/sigaction.c
    sed -n '6,7p' src/signal/signal.c | sed \
      -e 's/struct sigaction sa_old, sa = { .sa_handler = func, .sa_flags = SA_RESTART };/let sa = Action { sa_sigaction: handler, sa_flags: SA_RESTART, ..empty_action() };/' \
      -e 's/if (__sigaction(sig, \&sa, \&sa_old) < 0)/musl_sigaction(io, number, sa)/' | block > "$out/musl-reset.rs"
    sed -n '67p' src/signal/sigaction.c | sed \
      -e 's/if (sig-32U < 3 || sig-1U >= _NSIG-1) {/if abi::musl_reserved(number) || (number - 1) as u32 >= 64 { return false; }/' \
      -e '$a protected_sigaction(io, number, input)' | block > "$out/musl-sigaction.rs"
    sed -n '75,84p' src/signal/sigaction.c | protected_action > "$TMPDIR/musl-action"
    diff -w "$out/protected-sigaction.rs" "$TMPDIR/musl-action"
    sed -n -e '/0xfffffffc7fffffff$/s/^[[:blank:]]*\(.*\)$/\1/p' src/signal/block.c > "$out/musl-app-mask.rs"
    sed -n '9,12p' src/signal/raise.c | sed \
      -e 's/__block_app_sigs(\&set);/let set = private_mask(io,SIG_BLOCK,Mask { word:APP_MASK },true,Ghost(number));/' \
      -e 's/int ret = syscall(SYS_tkill, __pthread_self()->tid, sig);/let tid = io.thread_tid(); let ret = thread_send(io, opcode, [tid as i64,number as i64,0,0,0,0], Ghost(number));/' \
      -e 's/__restore_sigs(\&set);/private_mask(io,SIG_SETMASK,set,false,Ghost(number));/' \
      -e 's/return ret;/ret/' | block > "$out/musl-raise.rs"
    grep -Eq '^#define __NR_rt_sigtimedwait[[:space:]]+137$' arch/aarch64/bits/syscall.h.in
    grep -Eq '^#define __NR_rt_sigtimedwait[[:space:]]+128$' arch/x86_64/bits/syscall.h.in
    for arch in aarch64 x86_64; do
      awk '$2 == "__NR_tkill" { print $3 "i64" }' "arch/$arch/bits/syscall.h.in" > "$out/$arch-tkill.rs"
      grep -Fxq '#define _NSIG 65' "arch/$arch/bits/signal.h"
    done
    sed -n '7p' src/signal/sigaddset.c |
      sed 's/if (s >= _NSIG-1 || sig-32U < 3) {/if (number - 1) as u32 >= 64 || musl_reserved(number) { return false; }/' | sed '1i {' | sed '$a }' > "$out/musl-admit.rs"
    sed -n '6s/set->__bits\[0\] = 0;/{ mask.word = 0; }/p' src/signal/sigemptyset.c > "$out/musl-empty.rs"
    {
      echo '{'
      sed -n '6p;11p' src/signal/sigaddset.c | sed \
        -e 's/unsigned s = sig-1;/let s = (number - 1) as u32;/' \
        -e 's@set->__bits\[s/8/sizeof \*set->__bits\] |= 1UL<<(s\&8\*sizeof \*set->__bits-1);@proof! { assert(s / 8 / 8 == 0); assert((s \& 63) == s) by (bit_vector) requires s < 64; } mask.word |= 1u64 << (s \& 63);@'
      echo '}'
    } > "$out/musl-add.rs"
    for arch in aarch64 x86_64; do
      grep -Eq '^#define _NSIG 65$' "arch/$arch/bits/signal.h"
      if grep -q 'rt_sigtimedwait_time64' "arch/$arch/bits/syscall.h.in"; then exit 1; fi
    done
    sed -n '5s/return sigtimedwait(mask, si, 0);/musl_sigtimedwait(io, set, info, 0)/p' \
      src/signal/sigwaitinfo.c > "$out/musl-sigwaitinfo.rs"
    sed -n '22s/return __syscall_cp(SYS_rt_sigtimedwait, mask, si, ts, _NSIG\/8);/raw_receive(io,nr,set,info,timeout,8)/p' \
      src/signal/sigtimedwait.c > "$out/musl-sigtimedwait-call.rs"
    test "$(sed -n '29p' src/signal/sigtimedwait.c | xargs)" = 'do ret = do_sigtimedwait(mask, si, timeout);'
    {
      echo '{'
      sed -n '30,31p' src/signal/sigtimedwait.c | sed \
        -e 's/while (ret==-EINTR);/if raw != -(EINTR as i64) {/' \
        -e 's/return __syscall_ret(ret);/return musl_return(raw).0; }/'
      echo '}'
    } > "$out/musl-sigtimedwait-complete.rs"
  )

  (
    cd ${vendor}/libc-0.2.191
    sha256sum --check --strict <<'HASHES'
  4b6ba534576035f3dd89d6d89c520d4c0a98f3a3e24ece70dff5970d2047d446  src/unix/linux_like/linux/gnu/b64/mod.rs
  1ce1eee49b1c7c5c02fe04b1539a0316becf0295763e3e18b1088895ed937373  src/unix/linux_like/linux/musl/b64/mod.rs
  HASHES
  )

  cd ${vendor}/rustix-1.1.6
  echo '666c0678a2da8bb309fade625016982c7dbe4313da9d74dfed99eac5d8c50a7c  src/signal.rs' | sha256sum --check --strict
  test "$(sed -n '273p' src/signal.rs)" = '            Self::from_named_raw_nonzero(sig)'
  test "$(sed -n '204p' src/signal.rs)" = '        self.0.get()'
  (
    cd src
    sha256sum --check --strict <<'HASHES'
  71d82dcce9d3cad4bf4cbfa343be688146829e8d111934e16b5766e066ead36a  process/id.rs
  d0b5a911940a07bb333ed709e2ecda31965a1aa979689d788af2a063272b0f43  backend/linux_raw/pid/syscalls.rs
  31b5cb3f0bb0674a07beb67026a23520d061217b034f40ccaa53c06ddff58336  pid.rs
  1bd94a915370530ef5883c16b984680c7dacb0100a660408716f4b86d0f5ea79  backend/linux_raw/conv.rs
  HASHES
    sed -n '114s/backend::pid::syscalls::getpid()/raw_getpid(io, arch)/p' process/id.rs > "$out/getpid.rs"
    sed -n '62s/Self(NonZeroI32::new_unchecked(raw))/raw/p' pid.rs > "$out/new-pid.rs"
    sed -n '86s/self.0.get()/pid/p' pid.rs > "$out/pid-word.rs"
    {
      echo '{'
      sed -n '15,16p' backend/linux_raw/pid/syscalls.rs | sed \
        -e 's/ret_usize_infallible(syscall_readonly!(__NR_getpid))/io.syscall_getpid(op)/' \
        -e 's/Pid::from_raw_unchecked/from_raw_unchecked/;s/as RawPid/as i32/'
      echo '}'
    } > "$out/raw-pid.rs"
  )
  signals='HUP INT QUIT USR1 USR2 TERM TSTP TTIN TTOU CONT CHLD'
  {
    echo '{ match number {'
    for s in $signals; do
      sed -n "s/^ *c::SIG$s => Some(Self::\([A-Z0-9]*\)),/SIG$s => Some(RUSTIX_\1),/p" src/signal.rs
    done
    echo '_ => None, } }'
  } > "$out/named.rs"
  for s in $signals; do
    sed -n "s/^ *pub const \([A-Z0-9]*\): Self = Self(unsafe { NonZeroI32::new_unchecked(c::SIG$s) });/const RUSTIX_\1: i32 = SIG$s;/p" src/signal.rs
  done > "$out/rustix.rs"

  cd ${vendor}/linux-raw-sys-0.12.1
  sha256sum --check --strict <<'HASHES'
  11ce9980908523605e6ce4c3bb5f1844d1cdd9f0633c1415070e07c084a725ae  src/aarch64/general.rs
  254249277e24d0a78c4e0c0b6f16f1c6584df42630680532e2688c4f1607c96e  src/x86_64/general.rs
  a2be41bad1ccce448bd6d344936fb959217d1ea9047c97a9f460de3695dbcb51  src/aarch64/errno.rs
  a2be41bad1ccce448bd6d344936fb959217d1ea9047c97a9f460de3695dbcb51  src/x86_64/errno.rs
  HASHES
  sed -n 's/^pub const __NR_getpid: u32 = \(.*\);/const PID_AARCH64: u32 = \1;/p' src/aarch64/general.rs > "$out/pid-opcodes.rs"
  sed -n 's/^pub const __NR_getpid: u32 = \(.*\);/const PID_X86_64: u32 = \1;/p' src/x86_64/general.rs >> "$out/pid-opcodes.rs"
  sed -n 's/^pub const __NR_rt_sigtimedwait: u32 = \(.*\);/const WAIT_ARM: u32 = \1;/p' src/aarch64/general.rs > "$out/wait-opcodes.rs"
  sed -n 's/^pub const __NR_rt_sigtimedwait: u32 = \(.*\);/const WAIT_X86: u32 = \1;/p' src/x86_64/general.rs >> "$out/wait-opcodes.rs"
  abi=src/${stdenv.hostPlatform.parsed.cpu.name}
  for s in $signals; do
    sed -n "s/^pub const SIG$s: u32 = \(.*\);/const SIG$s: i32 = \1;/p" "$abi/general.rs"
  done > "$out/constants.rs"
  sed -n 's/^pub const SIG_\(BLOCK\|UNBLOCK\|SETMASK\): u32 = \(.*\);/pub(super) const SIG_\1: i32 = \2;/p' "$abi/general.rs" > "$out/mask-operations.rs"
  sed -n 's/^pub const SIGABRT: u32 = \(.*\);/pub(super) const SIGABRT: i32 = \1;/p' "$abi/general.rs" >> "$out/mask-operations.rs"
  for cpu in aarch64 x86_64; do
    sed -n 's/^pub const SA_RESTART: u32 = \(.*\);/const SA_RESTART: u32 = \1;/p' "src/$cpu/general.rs" > "$out/$cpu-restart.rs"
  done
  cmp "$out/aarch64-restart.rs" "$out/x86_64-restart.rs"
  test -s "$out/aarch64-restart.rs"
  cat "$out/mask-operations.rs" >> "$out/constants.rs"
  sed -n 's/^pub const SI_KERNEL: u32 = \(.*\);/const SI_KERNEL: i32 = \1;/p' "$abi/general.rs" >> "$out/constants.rs"
  sed -n 's/^pub const EINTR: u32 = \(.*\);/const EINTR: i32 = \1;/p' "$abi/errno.rs" >> "$out/constants.rs"

  cat "$out/wait-opcodes.rs" >> "$out/constants.rs"
  sed -n 's/^pub const SI_USER: u32 = \(.*\);/const SI_USER: i32 = \1;/p; s/^pub const SI_TKILL: i32 = \(.*\);/const SI_TKILL: i32 = \1;/p' "$abi/general.rs" >> "$out/constants.rs"
  for f in gnu-sigwaitinfo gnu-sigtimedwait musl-sigwaitinfo musl-sigtimedwait-call musl-sigtimedwait-complete receive-errno; do
    test -s "$out/$f.rs"
  done

  # Interpret a Linux delivery that never resumes userspace as None. Lift
  # only effect calls. The production match and admission test decide which
  # calls are reached, and all returned values keep their original meaning.
  sed 's/completion::propagate/propagate/' "$out/exit.rs" > "$out/observed-exit.rs"
  {
    echo 'verus_exec_expr!({ Some('
    sed -n '/^pub(super) fn propagate</,/^}$/p' ${../src/process/completion.rs} |
      sed '1d;$d;
        s/proof_decl! { let ghost \(.*\) = \*io; }/let ghost \1 = io.native;/;
        s/io.reset(signal);/advance::<K,_>(io.attempt_reset(signal),signal,Ghost((beginning,io.native,io.native,io.native)))?;/;
        s/io.unblock(signal);/advance::<K,_>(io.native_unblock(signal),signal,Ghost((beginning,reset,io.native,io.native)))?;/;
        s/io.raise(signal);/let _ = advance::<K,_>(io.attempt_raise(signal),signal,Ghost((beginning,reset,mask,io.native)))?;/;
        s/proof! { assert(signal_path(.*)); }/proof { record(\&beginning,\&reset,\&mask,\&io.native,signal,status); }/'
    echo ') })'
  } > "$out/propagation.rs"
  sed -i 's/return false;/return Some(false);/; s/Ghost(signal));/Ghost(signal))?;/; s/^        true$/        Some(true)/' "$out/exit-unblock.rs"
  sed -i 's/return false;/return Some(false);/' "$out/gnu-reset.rs" "$out/musl-sigaction.rs"
  sed -i '
    /let mut set =/i let mut resumed = true;
    s/true,Ghost(number));/true,Ghost(number))?;/
    s/^private_mask(\(.*\));$/resumed = private_mask(\1).is_some();/
    s/r, input); } r$/r, input, resumed); } if resumed { Some(r) } else { None }/
  ' "$out/protected-sigaction.rs"
  sed -i 's/Ghost(number));/Ghost(number))?;/; s/^[[:space:]]*ret$/Some(ret)/' "$out/musl-raise.rs"
  for fragment in watched receive errno mask gnu-empty gnu-add musl-empty musl-add named rustix constants exit observed-exit propagation exit-reset exit-unblock exit-raise new-pid getpid pid-word raw-pid pid-opcodes supervise-command run-command protect-guard release-guard drop-guard; do
    test -s "$out/$fragment.rs"
  done
''
