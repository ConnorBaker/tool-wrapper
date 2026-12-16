# Trace the fork-internal mask scopes in the pinned GNU and musl sources.
set -euo pipefail
gnu=$1
musl=$2
out=$3
cd "$TMPDIR"
tar -xf "$gnu" glibc-2.44/{posix/fork.c,sysdeps/nptl/_Fork.c,stdlib/abort.c,sysdeps/unix/sysv/linux/{arch-fork.h,internal-signals.h,sigsetops.h,kernel-features.h,aarch64/{arch-syscall.h,kernel-features.h},x86_64/{64/arch-syscall.h,kernel-features.h},bits/sched.h}}
sha256sum --check --strict <<'HASHES'
ddb56992be4604198bc0e321a12a1a8e7700e80816db1614b02087352da2cb8a  glibc-2.44/posix/fork.c
f0913adaa1007b2a0c01d730101d6690482a5e2c7fbabbd5bf53e01dbfa848b4  glibc-2.44/sysdeps/nptl/_Fork.c
3211db61097ae3554efc786ece2b3880dee828e80cd076cd9e73034c5dbc6770  glibc-2.44/stdlib/abort.c
70bc963eb39f823032ecb83e53b26c04d0268e6f5a4a0fa868063f24e49e06cf  glibc-2.44/sysdeps/unix/sysv/linux/arch-fork.h
5e328843535217693bbe8b1e2fa3c393cb20cf637b49e0d3ace21b10ab7e261e  glibc-2.44/sysdeps/unix/sysv/linux/internal-signals.h
f6a032b90f3ef436d337b0a1c3290fbea5ceccc142c989b2c4ba44f2f514896c  glibc-2.44/sysdeps/unix/sysv/linux/sigsetops.h
HASHES
(cd "$musl" && sha256sum --check --strict) <<'HASHES'
f8905c8b826131ef7cc89ba37ab18cc2e4f29ced4e26c55818f1deb2eb5fe65d  src/process/fork.c
3821faa03c1718620f1f4804133aa7473065c2f34f9cb49708b7930787e0e9e5  src/process/_Fork.c
c0288b630002171684c42830f219ac2bc94a108f52e18dcddbd7405b3d5477e7  src/signal/block.c
HASHES
gnu_linux=glibc-2.44/sysdeps/unix/sysv/linux
gnu_fork=glibc-2.44/sysdeps/nptl/_Fork.c
gnu_masks=glibc-2.44/sysdeps/unix/sysv/linux/internal-signals.h
musl_fork="$musl/src/process/fork.c"
musl_inner="$musl/src/process/_Fork.c"
musl_masks="$musl/src/signal/block.c"

# The public fork symbol reaches this _Fork on both GNU Linux ABIs.
grep -Fxq 'weak_alias (__libc_fork, fork)' glibc-2.44/posix/fork.c
grep -Fxq '  pid_t pid = _Fork ();' glibc-2.44/posix/fork.c
grep -Fxq '      int save_errno = errno;' glibc-2.44/posix/fork.c
grep -Fxq '      if (pid < 0)' glibc-2.44/posix/fork.c
grep -Fq '__set_errno (save_errno);' glibc-2.44/posix/fork.c
grep -Fxq '  lastrun = __run_prefork_handlers (multiple_threads);' glibc-2.44/posix/fork.c
grep -Fxq '      __run_postfork_handlers (atfork_run_parent, multiple_threads, lastrun);' glibc-2.44/posix/fork.c
grep -Fxq '  internal_signal_block_all (set);' glibc-2.44/stdlib/abort.c
grep -Fxq '  internal_signal_restore_set (set);' glibc-2.44/stdlib/abort.c
grep -Fxq '   .__val = {[0 ...  __NSIG_WORDS-1 ] =  -1 }' "$gnu_masks"
grep -Fq 'INTERNAL_SYSCALL_CALL (rt_sigprocmask, SIG_BLOCK, &sigall_set, oset,' "$gnu_masks"
grep -Fq 'INTERNAL_SYSCALL_CALL (rt_sigprocmask, SIG_SETMASK, set, NULL,' "$gnu_masks"
grep -Fq '__NSIG_BYTES);' "$gnu_masks"
grep -Fq 'define __NSIG_BYTES' glibc-2.44/sysdeps/unix/sysv/linux/sigsetops.h
gnu_clone="$gnu_linux/arch-fork.h"
grep -Fq 'CLONE_CHILD_SETTID | CLONE_CHILD_CLEARTID | SIGCHLD' "$gnu_clone"
grep -Fxq '#undef __ASSUME_CLONE_DEFAULT' "$gnu_linux/aarch64/kernel-features.h"
grep -Fxq '#define __ASSUME_CLONE_BACKWARDS 1' "$gnu_linux/aarch64/kernel-features.h"
grep -Fxq '#define __ASSUME_CLONE_DEFAULT 1' "$gnu_linux/kernel-features.h"
! grep -Eq '^#(define|undef) __ASSUME_CLONE_(DEFAULT|BACKWARDS)' "$gnu_linux/x86_64/kernel-features.h"
child_set=$(awk '/^# +define CLONE_CHILD_SETTID[[:space:]]/ {print $4}' "$gnu_linux/bits/sched.h")
child_clear=$(awk '/^# +define CLONE_CHILD_CLEARTID[[:space:]]/ {print $4}' "$gnu_linux/bits/sched.h")
test -n "$child_set" && test -n "$child_clear"
flags=$(( child_set | child_clear | 17 ))
gnu_birth() {
    local nr=$1
    local text=$2
    local args
    args=$(printf '%s' "$text" | sed \
        -e "s/flags/Some(Argument::Flags(${flags}u64))/" \
        -e 's/ctid/Some(Argument::ChildTid)/g; s/0\b\|NULL/Some(Argument::Zero)/g')
    test -n "$args"
    printf 'BirthCall { number:%su32, arguments:[%s] }\n' "$nr" "$args"
}
gnu_number() { awk '$2 == "__NR_clone" {print $3}' "$gnu_linux/$1/arch-syscall.h"; }
gnu_birth "$(gnu_number aarch64)" "$(sed -n 's/.*INLINE_SYSCALL_CALL (clone, \(flags, 0, NULL, 0, ctid\));/\1/p' "$gnu_clone")" > "$out/gnu-arm.rs"
gnu_birth "$(gnu_number x86_64/64)" "$(sed -n 's/.*INLINE_SYSCALL_CALL (clone, \(flags, 0, NULL, ctid, 0\));/\1/p' "$gnu_clone")" > "$out/gnu-x86.rs"
sed -n \
  -e 's/.*__abort_lock_rdlock (\&original_sigmask);/ops.push(Op::Save(nr,0,u64::MAX,8));/p' \
  -e 's/.*pid_t pid = arch_fork (\&THREAD_SELF->tid);/ops.push(Op::Fork(fork));/p' \
  -e 's/.*__abort_lock_unlock (\&original_sigmask);/ops.push(Op::Restore(nr,2,8));/p' \
  "$gnu_fork" > "$out/gnu.rs"
test "$(wc -l < "$out/gnu.rs")" -eq 3

# The LP64, 65-signal variants have one word. Keep the app mask from C.
for arch in aarch64 x86_64; do
    grep -Eq '^#define _NSIG[[:space:]]+65$' "$musl/arch/$arch/bits/signal.h"
done
app=$(sed -n -E 's/^[[:space:]]*(0x[0-9a-f]{16})$/\1/p' "$musl_masks")
test -n "$app"
grep -Fxq "$(printf '\t-1UL')" "$musl_masks"
grep -Fq '__syscall(SYS_rt_sigprocmask, SIG_BLOCK, &all_mask, set, _NSIG/8);' "$musl_masks"
grep -Fq '__syscall(SYS_rt_sigprocmask, SIG_BLOCK, &app_mask, set, _NSIG/8);' "$musl_masks"
grep -Fq '__syscall(SYS_rt_sigprocmask, SIG_SETMASK, set, 0, _NSIG/8);' "$musl_masks"
grep -Fq '__fork_handler(-1);' "$musl_fork"
grep -Fq '__fork_handler(!ret);' "$musl_fork"
grep -Fq 'int errno_save = errno;' "$musl_fork"
grep -Fq 'if (ret<0) errno = errno_save;' "$musl_fork"
grep -Fq 'return __syscall_ret(ret);' "$musl_inner"
test "$(grep -Fc 'ret = __syscall(SYS_clone, SIGCHLD, 0);' "$musl_inner")" -eq 1
test "$(grep -Fc 'ret = __syscall(SYS_fork);' "$musl_inner")" -eq 1
test "$(grep -Fc '#ifdef SYS_fork' "$musl_inner")" -eq 1
! grep -Eq '^#define __NR_fork[[:space:]]' "$musl/arch/aarch64/bits/syscall.h.in"
arm_clone=$(awk '$2 == "__NR_clone" { print $3 }' "$musl/arch/aarch64/bits/syscall.h.in")
x86_fork=$(awk '$2 == "__NR_fork" { print $3 }' "$musl/arch/x86_64/bits/syscall.h.in")
printf 'BirthCall { number:%su32, arguments:[Some(Argument::Flags(17)),Some(Argument::Zero),None,None,None] }\n' "$arm_clone" > "$out/musl-arm.rs"
printf 'BirthCall { number:%su32, arguments:[None,None,None,None,None] }\n' "$x86_fork" > "$out/musl-x86.rs"
sed -n \
  -e 's/.*__block_all_sigs(\&set);/ops.push(Op::Save(nr,0,u64::MAX,65\/8));/p' \
  -e 's/.*ret = __syscall(SYS_fork);/ops.push(Op::Fork(fork));/p' \
  -e 's/.*__restore_sigs(\&set);/ops.push(Op::Restore(nr,2,65\/8));/p' \
  "$musl_inner" > "$TMPDIR/musl-inner.rs"
test "$(wc -l < "$TMPDIR/musl-inner.rs")" -eq 3
sed -n \
  -e "s/.*__block_app_sigs(\&set);/ops.push(Op::Save(nr,0,${app}u64,65\/8));/p" \
  -e '/pid_t ret = _Fork();/r musl-inner.rs' \
  -e 's/.*__restore_sigs(\&set);/ops.push(Op::Restore(nr,2,65\/8));/p' \
  "$musl_fork" > "$out/musl.rs"
test "$(wc -l < "$out/musl.rs")" -eq 5

for file in "$out/gnu.rs" "$out/musl.rs"; do
    sed -i '1i{' "$file"
    echo '}' >> "$file"
done
