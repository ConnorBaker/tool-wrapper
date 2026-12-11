{
  runCommand,
  muslSrc,
  staticRustLibSrc,
  src,
}:
runCommand "musl-1.2.6-static-startup" { } ''
  cd ${muslSrc}
  sha256sum --check <<'HASHES'
  012269a9166c76a4812d5b2437a43589ad1759999bd369d571527ef345615999  crt/crt1.c
  7540730b9b5bb77a7a054ece8312c4316754460c01ebf2e9d3a238d501deee9b  crt/rcrt1.c
  004ef1460ba6e530b46485f1a5074e49a8a187bdae65e8664543171299aeb37e  ldso/dlstart.c
  14dcdc316f356e3d51217c1a2d73e7942d852d7f42be3308afce19e927a97999  arch/aarch64/crt_arch.h
  3dceeb0644f95a5003201705ac78ba869b595c729d868d56f4fd84824a857a7b  arch/x86_64/crt_arch.h
  5e5487e579a3c8f14fcb38bb54f2ede10a74f94130ebb9134dcba8d5f28c0cf4  src/env/__libc_start_main.c
  HASHES
  (cd ${staticRustLibSrc}/std/src && sha256sum --check) <<'HASHES'
  ff3d8dab421d35123cce1a8fc54e579ed9f5a13b55f34c39d92be9371394e426  rt.rs
  6c706c9a79d6a6ca3870a605800d7a74ba98cf41764c12cd4538a37812bba6aa  sys/pal/unix/mod.rs
  HASHES
  mkdir -p "$out"
  # Tie the linked initializer contract to the shipped macro and binary.
  cp ${src}/src/bin/tool-wrapper.rs "$out/entrypoint.rs"
  sed -n '/^macro_rules! wrap_tool {$/,/^}$/p' ${src}/src/lib.rs > "$out/macro.rs"
  sed -n '/^pub extern "C" fn save_invocation() {$/,/^}$/p' ${src}/src/process/invocation.rs > "$out/capture.rs"
  (cd "$out" && sha256sum --check) <<'HASHES'
  1f0c286b8535faa4d8b7965b36c3ac67a0f46f10d8fdc50a947ec702c3c0bae4  entrypoint.rs
  968a5d0e7dfd77d745a85c1a23e3cc4ffbc5be14401d003d90637798bd383af4  macro.rs
  a8e458b8a4a9416cde77fa11c7ec6b95fd4271392ed3aecf3a7107c56f8e35ec  capture.rs
  HASHES
  # Both pinned assembly entry points pass the initial SP before aligning
  # their own stack. Specialize long, uintptr_t and function pointers to LP64.
  block() { { echo '{'; sed -n "$1" "$2"; echo '}'; } > "$out/$3.rs"; }
  crt=crt/crt1.c
  startup=src/env/__libc_start_main.c
  block '16,18p' "$crt" start
  sed -i -e 's/int argc = p\[0\]/let argc = count/' \
    -e 's/char \*\*argv = (void \*)(p+1)/let argv = p + WORD/' \
    -e 's/__libc_start_main(main, argc, argv, _init, _fini, 0);/libc_start_main(io, argc, argv, aux, first, end)/' "$out/start.rs"
  # The x86_64 static PIE repairs its own R_RELATIVE entries, then passes
  # the original stack pointer to __dls2, the position-independent CRT entry.
  block '13p' crt/rcrt1.c pie_start
  sed -i 's/__libc_start_main(main, \*sp, (void \*)(sp+1), _init, _fini, 0);/libc_start_main(io, count, sp + WORD, aux, first, end)/' "$out/pie_start.rs"
  sed -n '111s/base = (size_t)dynv - ph->p_vaddr;/dynv - dynamic_offset/p' ldso/dlstart.c > "$out/load_base.rs"
  block '140,141p' ldso/dlstart.c relative
  sed -i -e 's/size_t \*rel_addr = (void \*)(base + rel\[0\]);/let address = base + offset;/' \
    -e 's/\*rel_addr = base + rel\[2\];/(address, base + addend)/' "$out/relative.rs"
  sed -n '136s/rel = (void \*)(base+dyn\[DT_RELA\]);/base + table/p' ldso/dlstart.c > "$out/rela_first.rs"
  sed -n '138s/.*for (; \(rel_size\); .*/\1 != 0/p' ldso/dlstart.c > "$out/rela_range.rs"
  sed -n '138s/.*rel+=3, rel_size-=3\*sizeof(size_t)) {.*/rel += WIDTH; rel_size -= WIDTH;/p' ldso/dlstart.c > "$out/rela_stride.rs"
  # Substitute for TLS/stack-protector setup, the secure descriptor repair,
  # and the compiler barrier preserving the same stage2 target.
  sed -n '42,43p' "$startup" | sed \
    -e 's/if (aux\[AT_UID\]==aux\[AT_EUID\] \&\& aux\[AT_GID\]==aux\[AT_EGID\]/aux.uid == aux.euid \&\& aux.gid == aux.egid/' \
    -e 's/\&\& !aux\[AT_SECURE\]) return;/\&\& aux.secure == 0/' > "$out/ordinary.rs"
  block '75,86p' "$startup" libc_start
  sed -i -e 's/char \*\*envp = argv+argc+1/let envp = argv + argc as usize * WORD + WORD/' \
    -e 's/__init_libc(envp, argv\[0\]);/io.libc_init(envp, argv); if !ordinary(aux) { io.secure_stdio(); } proof! { assert(io.log() =~= prefix(aux, argv, envp)); }/' \
    -e '/lsm2_fn \*stage2 = libc_start_main_stage2;/d' \
    -e '/__asm__/d' \
    -e 's/return stage2(main, argc, argv);/libc_start_main_stage2(io, argc, argv, first, end, aux)/' "$out/libc_start.rs"
  block '91,95p' "$startup" stage2
  sed -i -e 's/char \*\*envp = argv+argc+1/let envp = argv + argc as usize * WORD + WORD/' \
    -e 's/__libc_start_init();/libc_start_init(io, first, end); proof_decl! { let ghost initialized = io.log(); }/' \
    -e 's/exit(main(argc, argv, envp));/io.rust_main(argc, argv, envp); proof! { assert(io.log().drop_last() =~= initialized); assert(io.log().take(prefix(aux, argv, envp).len() as int) =~= prefix(aux, argv, envp)); }/' "$out/stage2.rs"
  # Retain the loop initializer, strict end comparison, stride and indirect
  # call separately so Verus can attach the same invariant to its while form.
  sed -n '61s/_init();/io.legacy_init()/p' "$startup" > "$out/legacy.rs"
  sed -n '62s/uintptr_t a = (uintptr_t)\&__init_array_start;/first/p' "$startup" > "$out/first.rs"
  sed -n '63s/.*for (; \(a<(uintptr_t)\&__init_array_end\); .*/\1/p' "$startup" | sed 's/(uintptr_t)\&__init_array_end/end/' > "$out/range.rs"
  sed -n '63s/.*; \(a+=sizeof(void(\*)())\)).*/\1/p' "$startup" | sed 's/sizeof(void(\*)())/WORD/' > "$out/stride.rs"
  sed -n '64s/(\*(void (\*\*)(void))a)();/io.constructor(a, first)/p' "$startup" > "$out/call.rs"
  for fragment in ordinary legacy first range stride call load_base rela_first rela_range rela_stride; do
    test -s "$out/$fragment.rs"
  done
  sed -i 's/^/{ /;s/$/ }/' "$out/rela_stride.rs"
''
