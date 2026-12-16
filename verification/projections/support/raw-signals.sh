# Bind the pinned LP64 libc and kernel signal adapters.
set -euo pipefail
gnu=$1
musl=$2
linux=$3
vendor=$4
out=$5
cd "$TMPDIR"
tar -xf "$gnu" glibc-2.44/{signal/sigaction.c,nptl/pthread_sigmask.c,sysdeps/unix/sysv/linux/{sigprocmask.c,internal-signals.h,sigsetops.h,libc_sigaction.c,kernel_sigaction.h,{aarch64,x86_64}/libc_sigaction.c}}
tar -xf "$linux" linux-7.3/{kernel/signal.c,include/linux/{signal_types.h,signal.h},include/uapi/asm-generic/{signal.h,signal-defs.h},arch/{arm64,x86}/include/uapi/asm/signal.h}
sha256sum --check --strict <<'HASHES'
7a3cf99d4ba2ee55f2283776e235b02f0d4ad5c8381df2842eca26de52b58932  glibc-2.44/signal/sigaction.c
5628524ed3fde5451e1de751315908530ad32dcd98647edb417fae751285f28e  glibc-2.44/sysdeps/unix/sysv/linux/aarch64/libc_sigaction.c
b1becb1b3524d700b0da620e3e1ed3eed2e80047b5cee72de2a663e5349867b4  glibc-2.44/sysdeps/unix/sysv/linux/kernel_sigaction.h
b2e1759382088711247dfd2e672531a540a26f962318c080593a124ea8417dbe  glibc-2.44/sysdeps/unix/sysv/linux/libc_sigaction.c
7d4475005b1f79626a17f2d88562c8abcea28a6bc9d39e22ec0b6b2d3286c03b  glibc-2.44/sysdeps/unix/sysv/linux/x86_64/libc_sigaction.c
92c29473269b68c451736ca630be953aa301223328884cb89bc15c016c2eec6b  linux-7.3/arch/arm64/include/uapi/asm/signal.h
4aa8e8c9dd54a2ad66b9f95aba04040bcfeb6046ae5566e13e0dfbd834d271f1  linux-7.3/arch/x86/include/uapi/asm/signal.h
e8579f9874a86e0e7c7c6f681a469ebdc2bc49c964fc7eed487af5ec66e6573d  glibc-2.44/nptl/pthread_sigmask.c
a0215914d7ef65cf68dec9062e4abc3367208fa4b5e0a40321e730497f815a53  glibc-2.44/sysdeps/unix/sysv/linux/sigprocmask.c
5e328843535217693bbe8b1e2fa3c393cb20cf637b49e0d3ace21b10ab7e261e  glibc-2.44/sysdeps/unix/sysv/linux/internal-signals.h
f6a032b90f3ef436d337b0a1c3290fbea5ceccc142c989b2c4ba44f2f514896c  glibc-2.44/sysdeps/unix/sysv/linux/sigsetops.h
46f6edf89590adf4176d01a691d31526782f024a6c335590d5c511161e9004ce  linux-7.3/kernel/signal.c
f6b75a1b35c5fb2b0e5994964ce75ef30bcdd0a4d412f8755c0c791d56a7eab4  linux-7.3/include/linux/signal.h
cb4773aeeaf5521855e63b4449bc41a09d00f59650cf678868ac96755c2f5dba  linux-7.3/include/linux/signal_types.h
6b3e6cb49936df8565f3adce214586d423cc9e5cba4af5ba29b90d3e1f9d9c31  linux-7.3/include/uapi/asm-generic/signal-defs.h
936247c76acb82e5c82c58c2cddfe45fcb71230465f6c137966a8a285a3dc04c  linux-7.3/include/uapi/asm-generic/signal.h
HASHES
(cd "$musl" && sha256sum --check --strict) <<'HASHES'
42e3904f80c1a6b56b0df08a09428ebc30115e7b5916ee401d1cee08c0cacbbb  arch/x86_64/ksigaction.h
e1b61f93586a56191b20ed80ad7430ed927c9a1185a8edece0e64119f06fc4d1  src/internal/ksigaction.h
31d6608bb8325e2acd8311d54f6c9ba4217bb2fe9e468532f96a8aaf9273958b  src/internal/pthread_impl.h
f552c570774c9092b83cae411681e9036550dbf8078348b06a1abf8171ce3646  src/signal/sigaction.c
48c66663ec46741ef28ff42d21a6bc61cf44d65896271c3515209872e9b1f6bf  src/signal/sigprocmask.c
a08decb52c73a8e01d47f1ff8afd9c18e7ac942a66037aba5402e5daa387b079  src/thread/pthread_sigmask.c
82bc3d39e13cbb85ba355fc6e8e2b2d157e31d46e5c37369e67c22c5807cefa4  arch/aarch64/bits/signal.h
2d19278fada3340d48888783f0567b7f82946fc6964b19b77c07190ba2717400  arch/x86_64/bits/signal.h
HASHES

uapi="$vendor/linux-raw-sys-0.12.1/src"
syscall() { sed -n -E "s/^pub const __NR_$1: u32 = ([0-9]+);$/\1u32/p" "$uapi/$2/general.rs"; }
syscall rt_sigprocmask aarch64 > "$out/arm-mask-number.rs"
syscall rt_sigprocmask x86_64 > "$out/x86-mask-number.rs"
for arch in aarch64 x86_64; do
  grep -Eq '^#define _NSIG[[:space:]]+65$' "$musl/arch/$arch/bits/signal.h"
done
reader=glibc-2.44/nptl/pthread_sigmask.c
gnu_linux=glibc-2.44/sysdeps/unix/sysv/linux
grep -Fq '__pthread_sigmask (how, set, oset)' "$gnu_linux/sigprocmask.c"
grep -Fq 'SIGCANCEL       __SIGRTMIN' "$gnu_linux/internal-signals.h"
grep -Fq 'SIGSETXID       (__SIGRTMIN + 1)' "$gnu_linux/internal-signals.h"
grep -Fq '__sigdelset (set, SIGCANCEL);' "$gnu_linux/internal-signals.h"
grep -Fq '__sigdelset (set, SIGSETXID);' "$gnu_linux/internal-signals.h"
grep -Fq 'define __NSIG_BYTES' "$gnu_linux/sigsetops.h"
# The actual GNU argument may point to its filtered copy. Only its first
# word reaches the kernel. Both LP64 ABIs number these signals identically.
sed -n '31,32p;35p;37p' "$reader" | sed \
  -e 's/.*__sigismember (newmask, SIGCANCEL)).*/{ if input.word \& 0x180000000u64 != 0 {/' \
  -e '/__sigismember (newmask, SIGSETXID)/d' \
  -e 's/clear_internal_signals (\&local_newmask);/result = input.word \& !0x180000000u64;/' \
  -e 's/^    }/} }/' > "$out/gnu-mask-argument.rs"
tr '\n\t' '  ' < "$reader" | sed -n -E \
  's/.*INTERNAL_SYSCALL_CALL \(rt_sigprocmask, how, newmask, +oldmask, __NSIG_BYTES\).*/io.rt_sigprocmask(nr,how,input,copy_previous,8,verus_exec_expr!(Ghost(None)))/p' > "$out/gnu-mask-call.rs"
reader="$musl/src/thread/pthread_sigmask.c"
grep -Fq 'pthread_sigmask(how, set, old)' "$musl/src/signal/sigprocmask.c"
sed -n '9s/.*__syscall(SYS_rt_sigprocmask, how, set, old, _NSIG\/8);/io.rt_sigprocmask(nr,how,input,copy_previous,65\/8,verus_exec_expr!(Ghost(None)))/p' \
  "$reader" > "$out/musl-mask-call.rs"
sed -n -E '12s/old->__bits\[0\] \&= ~(0x[0-9a-f]+)ULL;/previous.word \& !\1u64/p' \
  "$reader" > "$out/musl-mask-saved.rs"

reader=linux-7.3/kernel/signal.c
grep -Eq '^#define _NSIG[[:space:]]+64$' linux-7.3/include/uapi/asm-generic/signal.h
sed -n '3403s/sigdelsetmask(\&new_set, sigmask(SIGKILL)|sigmask(SIGSTOP));/omit(input.word,0x40100u64)/p' \
  "$reader" > "$out/kernel-mask-filter.rs"
{
  echo 'match how {'
  sed -n '3315,3322p' "$reader" | sed \
    -e '/case /d; /break;/d' \
    -e 's/sigorsets(\&newset, \&tsk->blocked, set);/0 => before.word | input,/' \
    -e 's/sigandnsets(\&newset, \&tsk->blocked, set);/1 => before.word \& !input,/' \
    -e 's/newset = \*set;/_ => input,/'
  echo '}'
} > "$out/kernel-mask-operation.rs"

syscall rt_sigaction aarch64 > "$out/arm-action-number.rs"
syscall rt_sigaction x86_64 > "$out/x86-action-number.rs"
# The C layout on each LP64 target has three eight-byte fields followed by
# the mask. Project its first eight bytes, the only bytes read by the kernel.
grep -Fq '__sighandler_t k_sa_handler;' "$gnu_linux/kernel_sigaction.h"
grep -Fq 'unsigned long sa_flags;' "$gnu_linux/kernel_sigaction.h"
grep -Fq 'void (*sa_restorer) (void);' "$gnu_linux/kernel_sigaction.h"
grep -Fq 'sigset_t sa_mask;' "$gnu_linux/kernel_sigaction.h"
reader="$gnu_linux/libc_sigaction.c"
grep -Fq 'kact.k_sa_handler = act->sa_handler;' "$reader"
grep -Fq 'memcpy (&kact.sa_mask, &act->sa_mask, sizeof (sigset_t));' "$reader"
grep -Fq 'kact.sa_flags = (unsigned int) act->sa_flags;' "$reader"
echo 'KernelAction { handler:a.sa_sigaction, flags:a.sa_flags as u64, restorer:Restorer::Unspecified, mask:a.sa_mask }' > "$out/gnu-action-fields.rs"
sed -n -E 's/.*if \(\(kact\)->sa_flags & SA_RESTORER\).*/{ if raw.flags \& 0x04000000u64 != 0 {/p;
    s/.*\(kact\)->sa_restorer = \(act\)->sa_restorer.*/raw.restorer = a.sa_restorer; } }/p' \
    "$gnu_linux/aarch64/libc_sigaction.c" > "$out/gnu-arm-restorer.rs"
sed -n -E 's/.*\(kact\)->sa_flags \|= SA_RESTORER.*/{ raw.flags |= 0x04000000u64;/p;
    s/.*\(kact\)->sa_restorer = \&restore_rt.*/raw.restorer = Restorer::GnuRt; }/p' \
    "$gnu_linux/x86_64/libc_sigaction.c" > "$out/gnu-x86-restorer.rs"
grep -Fq 'oact->sa_handler = koact.k_sa_handler;' "$reader"
grep -Fq 'memcpy (&oact->sa_mask, &koact.sa_mask, sizeof (sigset_t));' "$reader"
grep -Fq 'oact->sa_flags = koact.sa_flags;' "$reader"
grep -Fq 'RESET_SA_RESTORER (oact, &koact);' "$reader"
echo 'Action { sa_sigaction:raw.handler, sa_mask:raw.mask, sa_flags:flags, sa_restorer:raw.restorer }' > "$out/gnu-action-saved.rs"
tr '\n\t' '  ' < "$reader" | sed -n -E \
    's/.*INLINE_SYSCALL_CALL \(rt_sigaction, sig, +act \? \&kact : NULL, +oact \? \&koact : NULL, STUB \(act, +__NSIG_BYTES\)\).*/io.rt_sigaction(number,sig,arg,collect,8)/p' \
    > "$out/gnu-action-call.rs"

for arch in aarch64 x86_64; do
    grep -Eq '^#define SA_RESTORER[[:space:]]+0x04000000$' "$musl/arch/$arch/bits/signal.h"
    grep -Eq '^#define SA_SIGINFO[[:space:]]+4$' "$musl/arch/$arch/bits/signal.h"
done
test ! -e "$musl/arch/aarch64/ksigaction.h"
grep -Fxq '#define __restore __restore_rt' "$musl/arch/x86_64/ksigaction.h"
grep -Fq 'unsigned long flags;' "$musl/src/internal/ksigaction.h"
grep -Fq 'unsigned mask[2];' "$musl/src/internal/ksigaction.h"
grep -Fq '#define SIGPT_SET' "$musl/src/internal/pthread_impl.h"
grep -Fq '[sizeof(long)==4] = 3UL<<(32*(sizeof(long)>4))' "$musl/src/internal/pthread_impl.h"
reader="$musl/src/signal/sigaction.c"
grep -Fq 'ksa.handler = sa->sa_handler;' "$reader"
grep -Fq 'ksa.flags = sa->sa_flags;' "$reader"
grep -Fq 'ksa.flags |= SA_RESTORER;' "$reader"
grep -Fq 'ksa.restorer = (sa->sa_flags & SA_SIGINFO) ? __restore_rt : __restore;' "$reader"
grep -Fq 'memcpy(&ksa.mask, &sa->sa_mask, _NSIG/8);' "$reader"
echo 'KernelAction { handler:a.sa_sigaction, flags:musl_flags(a.sa_flags) | 0x04000000u64, restorer:if matches!(abi,Abi::X86) || a.sa_flags & 4u32 != 0 { Restorer::MuslRt } else { Restorer::Musl }, mask:a.sa_mask }' > "$out/musl-action-fields.rs"
grep -Fq 'old->sa_handler = ksa_old.handler;' "$reader"
grep -Fq 'old->sa_flags = ksa_old.flags;' "$reader"
grep -Fq 'memcpy(&old->sa_mask, &ksa_old.mask, _NSIG/8);' "$reader"
echo 'Action { sa_sigaction:raw.handler, sa_mask:raw.mask, sa_flags:flags, sa_restorer:out.sa_restorer }' > "$out/musl-action-saved.rs"
sed -n 's/.*__syscall(SYS_rt_sigaction, sig, sa?\&ksa:0, old?\&ksa_old:0, _NSIG\/8);/io.rt_sigaction(number,sig,arg,collect,65\/8)/p' \
    "$reader" > "$out/musl-action-call.rs"
grep -Fq 'if ((uintptr_t)sa->sa_handler > 1UL)' "$reader"
grep -Fq 'if (!libc.threaded && !unmask_done)' "$reader"
grep -Fq 'SIGPT_SET, 0, _NSIG/8);' "$reader"
grep -Fq 'unmask_done = 1;' "$reader"
cat > "$out/musl-action-initial.rs" <<'EOF'
{
    if input.sa_sigaction > 1 {
        if io.caught_handler(sig) {
            proof_decl! { let ghost before = *io; }
            let (raw,pending) = io.rt_sigprocmask(mask_number,1,Mask { word:0x300000000 },false,65/8,verus_exec_expr!(Ghost(None)));
            proof! {
                preserves_child_bit(before.blocked(),io.blocked(),raw.word);
                assert(wake::same_guard(&before,io));
                assert(wake::same_guard(&start,&before));
                if wake::guarded(&start) {
                    wake::unpurged(before.schedule(),io.schedule(),pending@,pending@.signals);
                }
            }
            io.mark_unmasked(sig);
        }
    }
    proof! {
        assert(wake::same_guard(&start,io));
        if wake::guarded(&start) {
            assert(wake::undrained(start.schedule(),io.schedule()));
        }
    }
}
EOF

# Compose the LP64 UAPI flags directly from the pinned kernel declaration.
grep -Fq 'act->sa.sa_flags &= UAPI_SA_FLAGS;' linux-7.3/kernel/signal.c
grep -Fq 'oact->sa.sa_flags &= UAPI_SA_FLAGS;' linux-7.3/kernel/signal.c
{
    echo '('
    for flag in $(sed -n '/^#define UAPI_SA_FLAGS/,+2p' linux-7.3/include/linux/signal_types.h | tail -n +2 |
        grep -oE '(__ARCH_UAPI_SA_FLAGS|SA_[A-Z_]+)'); do
        if [ "$flag" = __ARCH_UAPI_SA_FLAGS ]; then
            arm=$(awk '/^#define SA_RESTORER[[:space:]]/{print $3}' linux-7.3/arch/arm64/include/uapi/asm/signal.h)
            x86=$(awk '/^#define SA_RESTORER[[:space:]]/{print $3}' linux-7.3/arch/x86/include/uapi/asm/signal.h)
            test "$arm" = "$x86"
            value=$arm
        else
            value=$(awk -v flag="$flag" '$1 == "#define" && $2 == flag {print $3}' linux-7.3/include/uapi/asm-generic/signal-defs.h)
        fi
        test -n "$value"
        echo "${value}u64 |"
    done
    echo '0u64)'
} > "$out/kernel-action-flags.rs"

# An explicit ignore, or the default disposition of an ignored signal,
# discards it from both thread and process pending queues.
grep -Fq 'if (sig_handler_ignored(sig_handler(p, sig), sig))' linux-7.3/kernel/signal.c
grep -Fq 'flush_sigqueue_mask(p, &mask, &p->signal->shared_pending);' linux-7.3/kernel/signal.c
grep -Fq 'flush_sigqueue_mask(p, &mask, &t->pending);' linux-7.3/kernel/signal.c
disposition_class() {
    echo '('
    for name in $(sed -n "/^#define SIG_KERNEL_${1}_MASK/,+2p" linux-7.3/include/linux/signal.h |
        grep -oE 'rt_sigmask\([A-Z]+\)' | cut -d '(' -f 2 | tr -d ')'); do
        number=$(awk -v name="$name" '$1 == "#define" && $2 == name {print $3}' linux-7.3/include/uapi/asm-generic/signal.h)
        test -n "$number"
        echo "sig == $number ||"
    done
    echo 'false)'
}
disposition_class IGNORE > "$out/kernel-default-ignored.rs"
disposition_class ONLY > "$out/kernel-only-action.rs"
sed -n '80,81p' linux-7.3/kernel/signal.c | sed \
    -e 's/return handler == SIG_IGN/handler == 1/' \
    -e 's/handler == SIG_DFL \&\& sig_kernel_ignore(sig)/handler == 0 \&\& default_ignored/; s/;//' \
    > "$out/kernel-ignored-action.rs"
sed -n '4377,4378p' linux-7.3/kernel/signal.c | sed \
    -e 's/if (!valid_signal(sig) || sig < 1 || (act \&\& sig_kernel_only(sig)))/if sig > 64 || sig < 1 || kernel_only {/' \
    -e 's/return -EINVAL;/Some(-22) } else { None }/' \
    > "$out/kernel-invalid-action.rs"

for file in "$out"/*.rs; do test -s "$file"; done
