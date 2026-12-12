{
  runCommand,
  rustPlatform,
  staticRustLibSrc,
  src,
}:
runCommand "rust-linux-strong-owners" { } ''
  cat > expected <<'HASHES'
  b2f806b0f696a181018072625dceed25304aa97dfef6a79bac9800d529afdd0e  alloc/src/sync.rs
  3949baaebc3310d1a88a097d3b31b02445bfcad74b196ea4f6ea776de368ab97  alloc/src/alloc.rs
  e0c798ff16cf1770ef3266d28440d93dd65402b3afe1df4e184f15af17fb1e3e  alloc/src/vec/mod.rs
  a0816ad0f39b947889771bf06930bf8e0c4ce794846d83863349697ec7c415ec  alloc/src/vec/spec_extend.rs
  760cb37a7639e6c7287f197f1d59c70b81f510870a58f21f64bbc79641e0f62b  alloc/src/boxed.rs
  60b9f8098002b5388531f67e305637ce22b05b8b7e9388c2a93ddca542645f3b  std/src/process.rs
  bdb7c2b35e531e63075cf71948872388a90589aa3b40fbe2788a13c0e5c8d9d1  std/src/os/unix/process.rs
  44b7650a8fba666cd49bcf6af7e34c28a53bb0a49c2c6730f9516989db703bbd  std/src/sys/process/unix/common.rs
  HASHES
  for source in ${rustPlatform.rustLibSrc} ${staticRustLibSrc}; do
    (cd "$source" && sha256sum --check --strict) < expected
  done
  cd ${staticRustLibSrc}
  mkdir -p "$out"
  arc=alloc/src/sync.rs
  sed -n '56s/.*= \(.*\);/\1/p' "$arc" > "$out/max.rs"
  sed -n '441s/.*AtomicUsize::new(\(.*\)),/\1/p' "$arc" > "$out/strong.rs"
  grep -Fxq '            weak: atomic::AtomicUsize::new(1),' "$arc"
  grep -Fxq '        atomic::fence(Acquire)' "$arc"
  grep -Fxq '        let _weak = Weak { ptr: self.ptr, alloc: &self.alloc };' "$arc"
  # Lower the atomic step and global-allocator pointer projection. Keep the
  # actual overflow predicate and distinguish abort from a returning clone.
  {
    echo '{'
    sed -n '2417p;2434,2438p' "$arc" |
      sed -e 's/self.inner().strong.fetch_add/self.fetch_add/' \
        -e 's/abort();/return CloneReply::Abort;/' \
        -e 's/unsafe { Self::from_inner_in(self.ptr, self.alloc.clone()) }/CloneReply::Retained(self.slot)/'
    echo '}'
  } > "$out/clone.rs"
  {
    echo '{'
    sed -n '2868,2870p;2900p;2911p' "$arc" |
      sed -e 's/self.inner().strong.fetch_sub/self.fetch_sub/' \
        -e 's/acquire!(self.inner().strong)/self.acquire(Acquire)/'
    echo '}'
  } > "$out/drop.rs"
  sed -n '2149s/unsafe { ptr::drop_in_place(\&mut (\*self.ptr.as_ptr()).data) };/self.drop_data()/p' "$arc" > "$out/drop-slow.rs"
  # The first Arc in the still-initialized suffix is the current owner.
  sed -e 's/if self.fetch_sub(1, Release) != 1 {/let prior = io.fetch_release(files, index, live, 1);\n        if prior != 1 {/' \
    -e 's/return;/return prior;/' -e 's/self.acquire(Acquire)/proof_decl! { let ghost after_fetch = *io; } io.acquire_last(owner, prior)/' \
    -e 's/self.drop_slow();/proof_decl! { let ghost before_close = *io; }\n        io.drop_file::<F>(owner);\n        proof! { retain(old(io),\&after_fetch,\&before_close); retain(old(io),\&before_close,io); }\n        prior/' "$out/drop.rs" > "$out/drop-occurrence.rs"

  # The compiler drops Command's initialized fields in declaration order.
  # The callback field owns Vec<Box<dyn FnMut>>, whose pinned Drop passes
  # exactly its initialized extent to the slice drop primitive.
  grep -Fxq '    inner: imp::Command,' std/src/process.rs
  test "$(sed -n '100p;102,104p' std/src/sys/process/unix/common.rs)" = '    closures: Vec<Box<dyn FnMut() -> io::Result<()> + Send + Sync>>,
      stdin: Option<Stdio>,
      stdout: Option<Stdio>,
      stderr: Option<Stdio>,'
  test "$(sed -n '4358p' alloc/src/vec/mod.rs)" = '            self.as_mut_ptr().cast_slice(self.len).drop_in_place()'
  grep -Fxq '            let layout = Layout::for_value_raw(ptr.as_ptr());' alloc/src/boxed.rs
  grep -Fxq '                self.1.deallocate(From::from(ptr.cast()), layout);' alloc/src/boxed.rs
  sed -n '4358s/self.as_mut_ptr().cast_slice(self.len).drop_in_place()/{ let len = hooks.len(); drop_slice(\&mut flags,hooks,len,owner) }/p' \
    alloc/src/vec/mod.rs > "$out/command-callbacks.rs"

  sed -n '4358s/self.as_mut_ptr().cast_slice(self.len).drop_in_place()/release_arcs(io,files.0.as_slice(),live)/p' \
    alloc/src/vec/mod.rs > "$out/input-files.rs"

  # The active application payload is File and the callback is a moved
  # Installed, with a Drop body already checked by public_exec.
  wrapper=${src}/src
  # The Arc value view cannot see a leaked sibling of a moved owner.
  # Review creation and every use of the private vector in this bridge.
  awk '/^pub\(super\) fn (register|store)</,/^}/' "$wrapper/files/staged.rs" |
    sha256sum | grep -Fxq "2dacaadff3f51a75a10f87d0bdeb284f459efeb5ba8a41a89e59c6b204781e59  -"
  awk '/^pub\(super\) fn reserve</,/^}/' "$wrapper/files/inputs.rs" |
    sha256sum | grep -Fxq "5554dfd48e618881a29d7bcd713d711d2b3ec108c0725a659a57bb6621fd0411  -"
  grep -Fxq 'pub type InputFiles = staged::Owners<Arc<File>>;' "$wrapper/files.rs"
  grep -Fxq '        owned.extend_from_slice(files);' "$wrapper/files/inheritance.rs"
  grep -Fxq '        files: HookFiles::Owned(duplicate.above_stdio(lease)?),' "$wrapper/files/inheritance.rs"
  grep -Fxq '    move || installed.enable()' "$wrapper/files/hook.rs"
  for file in "$out"/*.rs; do test -s "$file"; done
''
