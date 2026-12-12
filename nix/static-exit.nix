{
  runCommand,
  staticRustLibSrc,
  muslSrc,
}:
runCommand "tool-wrapper-static-exit" { } ''
  mkdir -p "$out"
  cd ${staticRustLibSrc}/std/src
  sha256sum --check --strict <<'HASHES'
  60b9f8098002b5388531f67e305637ce22b05b8b7e9388c2a93ddca542645f3b  process.rs
  44b7650a8fba666cd49bcf6af7e34c28a53bb0a49c2c6730f9516989db703bbd  sys/process/unix/common.rs
  ff3d8dab421d35123cce1a8fc54e579ed9f5a13b55f34c39d92be9371394e426  rt.rs
  86fb31659a64ab6b5830e57b6ae506d9c3c5f424b585f4f90bb1f364cb64de04  sys/exit.rs
  1f153042bcb99252db274392242ff825bc51e39c6ccf2dbe080776fb4d894737  io/stdio.rs
  6c706c9a79d6a6ca3870a605800d7a74ba98cf41764c12cd4538a37812bba6aa  sys/pal/unix/mod.rs
  HASHES
  grep -Fxq 'pub struct ExitCode(imp::ExitCode);' process.rs
  grep -Fxq 'pub struct ExitCode(u8);' sys/process/unix/common.rs
  grep -Fxq '        ExitCode(imp::ExitCode::from(code))' process.rs
  sed -n '601s/Self(code)/ExitCode(code)/p' sys/process/unix/common.rs > "$out/code_from.rs"
  sed -n '2714p' process.rs > "$out/report.rs"
  grep -Fxq '        self.0.as_i32()' process.rs
  sed -n '595p' sys/process/unix/common.rs > "$out/as_i32.rs"
  sed -n '206s/.*__rust_begin_short_backtrace(main)\.report().to_i32().*/main.report().as_i32()/p' rt.rs > "$out/report_main.rs"
  # The runtime's cleanup closure first handles Rust stdout. The Unix PAL
  # cleanup body is empty. The Linux exit claim uses this thread's TLS errno
  # address for its first-caller CAS and can abort or wait if already claimed.
  grep -Fxq '        crate::io::cleanup();' rt.rs
  grep -Fxq '        sys::cleanup();' rt.rs
  grep -Fxq 'pub unsafe fn cleanup() {}' sys/pal/unix/mod.rs
  grep -Fxq '        if let Some(lock) = stdout.try_lock() {' io/stdio.rs
  grep -Fxq '            let this_thread_id = crate::sys::io::errno_location();' sys/exit.rs
  grep -Fxq '            match EXITING_THREAD_ID.compare_exchange(ptr::null_mut(), this_thread_id, Acquire, Relaxed) {' sys/exit.rs
  {
    echo '{'
    sed -n '185p;187p;190p;192p' rt.rs | sed \
      -e 's/^ *cleanup();/io.step(Phase::RustCleanup)?;/' \
      -e 's/crate::sys::exit::unique_thread_exit();/io.step(Phase::RustClaim)?;/'
    echo '}'
  } > "$out/runtime_tail.rs"

  cd ${muslSrc}
  sha256sum --check --strict <<'HASHES'
  5e5487e579a3c8f14fcb38bb54f2ede10a74f94130ebb9134dcba8d5f28c0cf4  src/env/__libc_start_main.c
  65942b44a804ddd3f669c156cf0736ec235febb4a8a3266e8c506b95b9bfa572  src/exit/exit.c
  624597e4f70b5dd19e4a1458e6e2e6314c07ed016ac93e065c1d3de70d06fc6e  src/exit/_Exit.c
  fb7374c2045d1eef5bba63cf75138f9b708b23d8de512eb2ab37a28d6d0d039e  src/exit/atexit.c
  9862e7c37e38efca52e0174401c717afc49c327fcd6954e8a0d241252ff4ee56  src/stdio/__stdio_exit.c
  384a465d0f677301e3faed0f3d0e38aa991e65132d360da9eb0ce1d3494d48bf  arch/aarch64/bits/syscall.h.in
  9a1f95e86f647cb81c94b70cbddba8989df6dae2dc51f86ac198399fc9e1f0ad  arch/x86_64/bits/syscall.h.in
  HASHES
  sed -n '95s/exit(main(argc, argv, envp));/code_c/p' src/env/__libc_start_main.c > "$out/crt_tail.rs"
  grep -Fxq '	int prev = a_cas(exit_lock, 0, tid);' src/exit/exit.c
  {
    echo '{'
    echo 'io.step(Phase::MuslClaim)?;'
    sed -n '43,46p' src/exit/exit.c | sed \
      -e 's/__funcs_on_exit();/io.step(Phase::AtExit)?;/' \
      -e 's/__libc_exit_fini();/io.step(Phase::Finalizers)?;/' \
      -e 's/__stdio_exit();/io.step(Phase::Stdio)?;/' \
      -e 's/_Exit(\(.*\));/Ok(exit_syscall(io,arch,\1))/'
    echo '}'
  } > "$out/musl_tail.rs"
  sed -n '6s/__syscall(SYS_exit_group, \(.*\));/io.exit_group(arch,exit_group_number(arch),\1)/p' src/exit/_Exit.c > "$out/group.rs"
  grep -Fxq '	for (;;) __syscall(SYS_exit, ec);' src/exit/_Exit.c
  for arch in aarch64 x86_64; do
    sed -n -E 's/^#define __NR_exit_group[[:space:]]+([0-9]+)$/\1/p' "arch/$arch/bits/syscall.h.in" > "$out/$arch.rs"
  done
  for fragment in "$out"/*.rs; do test -s "$fragment"; done
''
