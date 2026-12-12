{
  runCommand,
  muslSrc,
  staticRustLibSrc,
  src,
}:
runCommand "musl-1.2.6-static-startup" { } ''
  cd ${muslSrc}
  sha256sum --check --strict <<'HASHES'
  012269a9166c76a4812d5b2437a43589ad1759999bd369d571527ef345615999  crt/crt1.c
  7540730b9b5bb77a7a054ece8312c4316754460c01ebf2e9d3a238d501deee9b  crt/rcrt1.c
  004ef1460ba6e530b46485f1a5074e49a8a187bdae65e8664543171299aeb37e  ldso/dlstart.c
  14dcdc316f356e3d51217c1a2d73e7942d852d7f42be3308afce19e927a97999  arch/aarch64/crt_arch.h
  3dceeb0644f95a5003201705ac78ba869b595c729d868d56f4fd84824a857a7b  arch/x86_64/crt_arch.h
  5e5487e579a3c8f14fcb38bb54f2ede10a74f94130ebb9134dcba8d5f28c0cf4  src/env/__libc_start_main.c
  6cb2c2f1ce53b87b9c7f2452010925ddf3356c4ae40d5e8a77f7bee3960febd6  src/env/__init_tls.c
  2ea4d8cf6758daddecf8973913ac196ffa76fdb355cea391ca890aeafdc2ac6c  src/env/__stack_chk_fail.c
  7a0e9b3afecb9d0d5e02d07994f402a90f2e082209ce6565f4e0cdd03721832a  src/thread/aarch64/__set_thread_area.c
  9a6299228be5f8f467652263e8f98c1f9ab2e0937243589b8c5642f0ebe3236d  src/thread/x86_64/__set_thread_area.s
  e21f0af30f4d3f72d924c0e322a18ab0e2782eacf052d8b29ddb96536cebade5  arch/aarch64/pthread_arch.h
  aeed976249571c9150401ee20e3d307516872bdac13665d40f0e5bdb62ffb57a  arch/x86_64/pthread_arch.h
  31d6608bb8325e2acd8311d54f6c9ba4217bb2fe9e468532f96a8aaf9273958b  src/internal/pthread_impl.h
  28c2656a8b7e8ef827113c0daeb55a270f77542291a2e3518064b57ac6e54f52  src/internal/libc.h
  384a465d0f677301e3faed0f3d0e38aa991e65132d360da9eb0ce1d3494d48bf  arch/aarch64/bits/syscall.h.in
  9a1f95e86f647cb81c94b70cbddba8989df6dae2dc51f86ac198399fc9e1f0ad  arch/x86_64/bits/syscall.h.in
  HASHES
  (cd ${staticRustLibSrc}/std/src && sha256sum --check --strict) <<'HASHES'
  ff3d8dab421d35123cce1a8fc54e579ed9f5a13b55f34c39d92be9371394e426  rt.rs
  6c706c9a79d6a6ca3870a605800d7a74ba98cf41764c12cd4538a37812bba6aa  sys/pal/unix/mod.rs
  HASHES
  mkdir -p "$out"
  bash ${./rust-startup.sh} ${staticRustLibSrc} ${muslSrc}
  # Tie the linked initializer contract to the shipped macro and binary.
  cp ${src}/src/bin/tool-wrapper.rs "$out/entrypoint.rs"
  sed -n '/^macro_rules! wrap_tool {$/,/^}$/p' ${src}/src/lib.rs > "$out/macro.rs"
  sed -n '/^pub extern "C" fn save_invocation() {$/,/^}$/p' ${src}/src/process/invocation.rs > "$out/capture.rs"
  (cd "$out" && sha256sum --check --strict) <<'HASHES'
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
  # Do not enter stage2 after a nonreturning TLS setup. The projection
  # retains the secure repair and the barrier's original stage2 target.
  grep -Fq 'a_crash();' src/env/__init_tls.c
  sed -n '42,43p' "$startup" | sed \
    -e 's/if (aux\[AT_UID\]==aux\[AT_EUID\] \&\& aux\[AT_GID\]==aux\[AT_EGID\]/aux.uid == aux.euid \&\& aux.gid == aux.egid/' \
    -e 's/\&\& !aux\[AT_SECURE\]) return;/\&\& aux.secure == 0/' > "$out/ordinary.rs"
  block '75,86p' "$startup" libc_start
  sed -i -e 's/char \*\*envp = argv+argc+1/let envp = argv + argc as usize * WORD + WORD/' \
    -e 's/__init_libc(envp, argv\[0\]);/if !io.libc_init(envp, argv, aux) { return false; } if !ordinary(aux) { io.secure_stdio(); } proof! { assert(io.log() =~= prefix(aux, argv, envp)); }/' \
    -e '/lsm2_fn \*stage2 = libc_start_main_stage2;/d' \
    -e '/__asm__/d' \
    -e 's/return stage2(main, argc, argv);/libc_start_main_stage2(io, argc, argv, first, end, aux); true/' "$out/libc_start.rs"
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
  # Interpret array loads through valid Linux envp/auxv word slices.
  sed -n '18s/#define AUX_CNT \([0-9]*\)/\1/p' "$startup" > "$out/aux_cap.rs"
  sed -n '26s/__environ = envp;/env_address/p' "$startup" > "$out/environ.rs"
  sed -n '27s/for (i=0; \(envp\[i\]\); i++);/\1 != 0/p' "$startup" > "$out/env_more.rs"
  sed -n '27s/for (i=0; envp\[i\]; i++);/i += 1/p' "$startup" > "$out/env_step.rs"
  sed -n '28s/libc.auxv = auxv = (void \*)(envp+i+1);/env_address + (i + 1) * WORD/p' "$startup" > "$out/aux_at.rs"
  sed -n '29s/.*for (i=0; \(auxv\[i\]\); .*/\1 != 0/p' "$startup" > "$out/aux_more.rs"
  sed -n '29s/.*for (i=0; auxv\[i\]; \(i+=2\)).*/\1/p' "$startup" > "$out/aux_step.rs"
  sed -n '29s/.*if (\(auxv\[i\]<AUX_CNT\)) \(aux\[auxv\[i\]\] = auxv\[i+1\];\)/if \1 { \2 }/p' "$startup" > "$out/aux_store.rs"
  sed -n '32s/libc.page_size = aux\[AT_PAGESZ\];/aux[AT_PAGESZ]/p' "$startup" > "$out/aux_page.rs"
  for tag in PAGESZ UID EUID GID EGID SECURE IGNORE HWCAP HWCAP2 HWCAP3 HWCAP4; do
    sed -n -E "s/^#define[[:space:]]+AT_$tag[[:space:]]+([0-9]+)$/\1/p" include/elf.h > "$out/at_$tag.rs"
    test -s "$out/at_$tag.rs"
  done

  tls=src/env/__init_tls.c
  # Specialize the C size_t arithmetic and pthread layout to the linked LP64
  # image; the native gate checks the TLS header and builtin bounds.
  sed -n '114,115p' "$tls" | sed -e 's/main_tls.size += (-main_tls.size - (uintptr_t)main_tls.image)/size + (0u64.wrapping_sub(size).wrapping_sub(image))/' \
    -e 's/\& (main_tls.align-1);/\& (align - 1)/' -e '1s/size + (/size + ((/' -e '2s/$/)/' > "$out/tls_size_pad.rs"
  sed -n '118,119p' "$tls" | sed -e 's/main_tls.offset += (-GAP_ABOVE_TP + (uintptr_t)main_tls.image)/GAP + (image.wrapping_sub(GAP)/' \
    -e 's/\& (main_tls.align-1);/\& (align - 1))/' > "$out/tls_offset_pad.rs"
  sed -n '126,131p' "$tls" | sed -e 's/libc.tls_size = /(/' -e 's/sizeof(void \*)/WORD as u64/g' -e 's/sizeof(struct pthread)/PTHREAD/' \
    -e '/^#if/d; /^#endif/d;' -e 's/+ main_tls.offset/+ above_offset/' \
    -e 's/main_tls.size + main_tls.align/size + align/' -e 's/+ MIN_TLS_ALIGN-1 \& -MIN_TLS_ALIGN;/+ WORD as u64 - 1) \& !(WORD as u64 - 1)/' > "$out/tls_size.rs"
  sed -n '133s/if (libc.tls_size > sizeof builtin_tls) {/tls_size > BUILTIN/p' "$tls" > "$out/tls_needs_mapping.rs"
  sed -n '47s/dtv = (uintptr_t\*)(mem + libc.tls_size) - (libc.tls_cnt + 1);/mem + tls_size - 2 * WORD as u64/p' "$tls" > "$out/tls_dtv_above.rs"
  sed -n '49s/mem += -((uintptr_t)mem + sizeof(struct pthread)) \& (libc.tls_align-1);/mem + (0u64.wrapping_sub(mem + PTHREAD) \& 7)/p' "$tls" > "$out/tls_td_above.rs"
  block '60,61p' "$tls" tls_td_below
  sed -i -e 's/mem += libc.tls_size - sizeof(struct pthread);/let aligned = mem + tls_size - PTHREAD;/' \
    -e 's/mem -= (uintptr_t)mem \& (libc.tls_align-1);/aligned - (aligned \& 7)/' "$out/tls_td_below.rs"
  sed -n '54s/dtv\[i\] = (uintptr_t)(mem + p->offset) + DTP_OFFSET;/td + PTHREAD + offset/p' "$tls" > "$out/tls_template_above.rs"
  sed -n '65s/dtv\[i\] = (uintptr_t)(mem - p->offset) + DTP_OFFSET;/td - offset/p' "$tls" > "$out/tls_template_below.rs"
  sed -n '149s/if (__init_tp(__copy_tls(mem)) < 0)/install_tp(io, td, above, lock)/p' "$tls" > "$out/tls_install.rs"
  sed -n '18s/int r = __set_thread_area(TP_ADJ(p));/io.thread_area(tp, above)/p' "$tls" > "$out/thread_area.rs"
  sed -n '19s/if (r < 0) return -1;/r < 0/p' "$tls" > "$out/thread_error.rs"
  sed -n '22s/td->tid = __syscall(SYS_set_tid_address, \&__thread_list_lock);/io.set_clear_tid(lock)/p' "$tls" > "$out/clear_tid.rs"
  area=src/thread/aarch64/__set_thread_area.c
  # Index relative to the borrowed libc.auxv, through its terminating tag.
  sed -n '13s/.*for (size_t \*v = libc.auxv; .*/0usize/p' "$area" > "$out/aarch64_aux_first.rs"
  sed -n '13s/.*; \*v; .*/auxv[i] != 0/p' "$area" > "$out/aarch64_aux_more.rs"
  sed -n '13s/.*; v\(+=.*\)) {.*/i\1/p' "$area" > "$out/aarch64_aux_stride.rs"
  block '14,23p' "$area" aarch64_aux_pair
  sed -i -E -e 's/if \((.*)\) \{/if \1 {/' -e 's/v\[0\]/tag/g; s/v\[1\]/value/g;' \
    -e 's/~+/!/; s/BITRANGE/bitrange/g' -e 's@ /\*.*\*/@@' "$out/aarch64_aux_pair.rs"
  for fragment in aux_cap environ env_more env_step aux_at aux_more aux_step aux_store aux_page \
    aarch64_aux_first aarch64_aux_more aarch64_aux_stride aarch64_aux_pair \
    tls_size_pad tls_offset_pad tls_size tls_needs_mapping tls_dtv_above tls_td_above tls_template_above tls_template_below tls_install thread_area thread_error clear_tid; do
    test -s "$out/$fragment.rs"
  done
''
