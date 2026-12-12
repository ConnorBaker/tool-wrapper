# Interpret the Linux-musl branches of the pinned Rust entry and exec runtime.
rust_src=$1/std/src
musl_src=$2
(cd "$rust_src" && sha256sum --check --strict) <<'HASHES'
1084535565799fa30c42320309fa2cf4d95aacdfb022ce301b17b0a299e52109  thread/current.rs
d90dd05673d052597802f3f3f16a88aa0ed0647b59ef72253ec7c1c66c1f8bfa  thread/id.rs
b23163675b29d668da2a8fab0044202224f3e00a4f8fdf0afcec08fb86033d14  thread/main_thread.rs
8b5b1ed19a72016ef6e1df23872fecd67fe8b7687284d1ac91945b3b31f58df6  sys/pal/unix/stack_overflow.rs
fee6c675d1c0647dddf4aa124934f80880f2d144c3ec80ded8b857c3c724bcf6  sys/pal/unix/conf.rs
68a9ad768fb1e8a6c33db1581e84e5c89ba994077119ef6dbde04fbf130046d2  sys/args/unix.rs
93d0ca8a08d7b5ea9abb86c6bd88068ee878b4e2ba4dd59e0a400756d5e2065d  sys/env/unix.rs
1c0f874f1835e5befa6e8bdd65450903f475248b525d3b7b5e1ce861311a21d0  sys/process/unix/unix.rs
HASHES
(cd "$musl_src" && sha256sum --check --strict) <<'HASHES'
8b4c59369bc0ff1ceea35451349728052000977fa67bb0d94c6bc8d6a228d4b1  src/env/__environ.c
7598e894f65360b1a01e00c12d630e2b6c85147f923027fc032ab55cb9c34d78  src/process/execvp.c
e75d0c7893a58d9cba5795d3435a0b2a1d71e6e5597345cd8d8085ab25270997  src/process/execve.c
40d803615b9ef1e1f59cfd0a8fc025ff50d5308b56d4b76ecaec7a596bc92ec9  src/env/getenv.c
7914bb4b0b8c1f348e3057e4429693873052aa021046847e18f8deb5edf7b501  src/signal/sigaltstack.c
f552c570774c9092b83cae411681e9036550dbf8078348b06a1abf8171ce3646  src/signal/sigaction.c
f0acee38db856ed16a9dd647af69b8dce22cc950b38a1e65f16fa51c336ba37b  src/mman/mmap.c
6086bef900c10b86151f427c007329a6ca843dbd466f19fab432a13dfc4c1b58  src/mman/mprotect.c
803fa64a3da9fac2377d96929d964e9e39c825fbd382c101885ea96693db61ec  src/conf/sysconf.c
b98dbdf4a6fb9ac81aafaa3bc31dcf2c6ebfbc65e864ebee6862d39341a1fcb8  src/unistd/dup.c
ada3215946a79da13834950cdacab667c0bffdbb6bd7fbbb348bd0bf82fe2c88  src/fcntl/open.c
6dbdeac47ffce25607ce4b1ea6dcb6205ba7e03489ffc10e3ba5946a9c655cf7  src/fcntl/fcntl.c
8be43ce3826bc12035299d8d88443856cc2c5f139e7d2ddfdfe3fa83f9a7dedb  src/select/poll.c
HASHES

reader=$rust_src/rt.rs
# Err denotes a non-returning runtime failure in the interpreted fragments.
{
    echo '{'
    sed -n '173s/unsafe { init(argc, argv, sigpipe) }/initialize(io, argc, argv, sigpipe)?/p; 175s/let ret_code = panic::catch_unwind(main).*/Ok(io.run_main())/p' "$reader"
    echo '}'
} > "$out/rust_entry.rs"
sed -n '114s/unsafe { main_thread::set(thread::current_id()) };/io.set_main_thread()/p' "$reader" > "$out/main_thread.rs"
grep -Fxq '        sys::init(argc, argv, sigpipe)' "$reader"
grep -Fq '__rust_begin_short_backtrace(main).report().to_i32()' "$reader"

reader=$rust_src/sys/pal/unix/mod.rs
{
    echo '{'
    sed -n '26s/sanitize_standard_fds()/sanitize(io)?/p; 36s/reset_sigpipe(sigpipe)/reset_pipe(io, sigpipe)?/p; 38s/stack_overflow::init()/io.stack_overflow()?/p; 40s/crate::sys::args::init(argc, argv)/io.argument_cells().rust_init(argc, argv)/p' "$reader"
    echo 'Ok(())'
    echo '}'
} > "$out/pal_init.rs"
for name in DEFAULT INHERIT SIG_IGN SIG_DFL; do
    sed -n -E "161,164s/.*const $name: u8 = ([0-9]+);/\1/p" "$reader" > "$out/sigpipe_$name.rs"
    test -s "$out/sigpipe_$name.rs"
done
{
    echo '{'
    sed -n '167,177p' "$reader" | sed 's/libc::SIG_IGN/SIG_IGN/g; s/libc::SIG_DFL/SIG_DFL/g; s/ON_BROKEN_PIPE_USED.store(true, crate::sync::atomic::Ordering::Relaxed)/io.set_broken_pipe_used()/'
    sed -n '178s/rtassert!(signal(libc::SIGPIPE, handler) != libc::SIG_ERR);/if io.signal(SIGPIPE, handler) == SIG_ERR { return Err(Fatal::Sigpipe); }/p' "$reader"
    echo '}'
    echo 'Ok(())'
    echo '}'
} > "$out/startup_sigpipe.rs"
# Pair raw status and errno in Result. Keep dup fallback and open operands,
# poll inputs and disposition, and the probe predicates of both branches.
sed -n '53s/let mut opened_devnull = \(-1\);/\1/p' "$reader" > "$out/devnull_initial.rs"
{
    echo '{'
    sed -n '61,73p' "$reader" | sed -e 's/if libc::dup(opened_devnull) != -1 {/if let Ok(fd) = io.dup(opened_devnull) {/' \
        -e 's/return;/proof! { repair_below(before, io.image().0, fd, hole@); } return Ok(fd);/' \
        -e 's/opened_devnull = open(c"\([^"]*\)".as_ptr(), libc::O_RDWR, 0);/let result = io.open("\1", O_RDWR, 0);/' \
        -e 's/if opened_devnull == -1 {/if let Ok(fd) = result { *opened_devnull = fd; proof! { repair_below(before, io.image().0, fd, hole@); } return Ok(fd); } else {/' \
        -e 's/if opened_devnull != -1/if *opened_devnull != -1/;s/io.dup(opened_devnull)/io.dup(*opened_devnull)/' \
        -e 's/libc::abort();/return Err(Fatal::DevNull);/'
    echo '}'
} > "$out/devnull_repair.rs"
{
    echo '{'
    sed -n '91,95p' "$reader" | sed -e 's/let pfds: &mut \[_\] = &mut \[/let pollfds = [/' -e 's/libc::pollfd {/PollFd {/'
    sed -n '97s/while libc::poll(pfds.as_mut_ptr(), 3, \(0\)) == -1 {/io.poll(pollfds, 3, \1)/p' "$reader"
    echo '}'
} > "$out/poll_call.rs"
{
    echo '{'
    echo 'match errno {'
    sed -n '99s/libc::EINTR => continue,/EINTR => Some(true),/p; 105,110p' "$reader" |
        sed -e '/^ *\/\//d' -e 's/libc:://g; s/break '\''poll;/Some(false)/; s/abort()/None/'
    echo '}'
    echo '}'
} > "$out/poll_error.rs"
sed -n '114s/if pfd.revents \& libc::POLLNVAL == 0 {/revents \& POLLNVAL == 0/p' "$reader" > "$out/poll_skips.rs"
sed -n '133s/for fd in \(0\.\.3\) {/\1u32/p' "$reader" > "$out/getfd_range.rs"
sed -n '134s/^ *if libc::fcntl(fd, libc::F_GETFD) == -1 \&\& errno() == libc::EBADF {$/io.getfd(fd, F_GETFD) == Err(EBADF)/p' "$reader" > "$out/getfd_repair.rs"
for errno in EINTR EBADF EAGAIN ENOMEM EINVAL; do
    sed -n -E "s/^#define[[:space:]]+$errno[[:space:]]+([0-9]+)$/pub const $errno: i32 = \\1;/p" "$musl_src/arch/generic/bits/errno.h"
done > "$out/startup_errno.rs"
for pair in 'POLLNVAL include/poll.h' 'O_RDWR include/fcntl.h' 'F_GETFD arch/generic/bits/fcntl.h'; do
    read -r name file <<< "$pair"
    sed -n -E "s/^#define[[:space:]]+$name[[:space:]]+([0-9xa-fA-F]+)$/pub const $name: i32 = \\1;/p" "$musl_src/$file"
done > "$out/startup_os_constants.rs"

reader=$rust_src/sys/process/unix/unix.rs
grep -Fxq '                    let Err(e) = self.do_exec(theirs, envp.as_ref());' "$reader"
{
    echo '{'
    sed -n '398p;410,411p' "$reader" |
        sed 's/\*sys::env::environ() = envp.as_ptr()/environ = envp/'
    echo '}'
} > "$out/exec_environ.rs"
grep -Fxq '    &raw mut environ' "$rust_src/sys/env/unix.rs"
grep -Fxq 'weak_alias(__environ, environ);' "$musl_src/src/env/__environ.c"
sed -n '57s/return __execvpe(file, argv, __environ);/environ/p' "$musl_src/src/process/execvp.c" > "$out/execvp_environ.rs"
sed -n '7s/return syscall(SYS_execve, path, argv, envp);/envp/p' "$musl_src/src/process/execve.c" > "$out/execve_environ.rs"
for fragment in rust_entry main_thread pal_init startup_sigpipe devnull_initial devnull_repair \
    poll_call poll_error poll_skips getfd_range getfd_repair startup_errno startup_os_constants \
    exec_environ execvp_environ execve_environ; do
    test -s "$out/$fragment.rs"
done
