{
  runCommand,
  staticRustLibSrc,
  muslSrc,
  gnuSrc,
  xz,
}:
runCommand "public-byte-path-branches" { } ''
  paths=${../src/path_prefix_map.rs}
  stores=${../src/nix_store.rs}
  mkdir -p "$out"
  body() {
    awk -v start="$2" 'index($0, start) == 1 {take = 1} take {print} take && /^    }$/ {exit}' "$1" |
      sed '1d;$d'
  }
  emit() {
    { echo 'verus_exec_expr!({'; body "$1" "$2"; echo '})'; } > "$out/$3.rs"
  }

  emit "$paths" '    pub fn from_environment(' environment
  # The fixed UTF-8 ASCII literal has these identical Unix bytes.
  sed -i -e 's/env::var_os("/var_os(environment, b"/; s/value.as_deref()/value/; s/as_bytes()/as_slice()/' "$out/environment.rs"
  bash ${./environment-lookup.sh} ${staticRustLibSrc} ${muslSrc} ${gnuSrc} ${xz.bin}/bin/xz "$out"
  emit "$paths" '    pub fn parse(' parse
  emit "$paths" '    pub const fn is_empty(' empty
  emit "$paths" '    pub fn remap(' remap
  emit "$stores" '    pub fn from_bytes(' bare_hash
  emit "$stores" '    pub fn from_store_path(' store_path

  cat > prefix-invariant.rs <<'VERUS'
        invariant 0 <= n <= base.len(), n <= full.len(),
            prefix.remaining() == base.skip(n), components.remaining() == full.skip(n),
            base.take(n) == full.take(n),
        decreases base.len() - n,
        {
            let ghost prior = prefix.remaining();
            let Some(expected) = prefix.next() else {
                proof! { assert(n == base.len()); assert(base =~= full.take(n)); }
                break;
            };
            proof! {
                assert(prior.len() == base.len()-n);
                assert(prior[0] == expected@);
                assert(prior[0] == base[n]);
                assert(prior.skip(1) =~= prefix.remaining());
                assert(prior.skip(1) =~= base.skip(n+1));
            }
  VERUS
  cat > prefix-after.rs <<'VERUS'
            proof! {
                assert(before.len() > 0);
                assert(before[0] == expected@);
                assert(before[0] == full[n]);
                assert(full.take(n+1) =~= base.take(n+1));
                assert(before.skip(1) =~= components.remaining());
                assert(before.skip(1) =~= full.skip(n+1));
                n = n + 1;
            }
  VERUS
  cat > prefix-before.rs <<'VERUS'
            let ghost before = components.remaining();
            let candidate = components.next();
  VERUS
  cat > prefix-reject.rs <<'VERUS'
                proof! {
                    if base.is_prefix_of(full) {
                        assert(base.len() <= full.len());
                        assert(full[n] == base[n]);
                        assert(before[0] == full[n]);
                    }
                }
  VERUS
  cat > store-tail.rs <<'VERUS'
        let ghost tail = components.remaining();
  VERUS
  cat > store-name.rs <<'VERUS'
        proof! { assert(tail[0] == item@); assert(components.remaining() =~= tail.skip(1)); }
  VERUS
  # Compare the native component stream in place. The byte-view tokens come
  # from the pinned Unix cursor, including the distinguished root and dot.
  sed -i \
    -e 's/path.components()/Forward::components(path)/' \
    -e 's/for expected in store_dir.components() {/let mut prefix = Forward::components(store_dir); proof_decl! { let ghost base = path_parts(store_dir@); let ghost full = path_parts(path@); let ghost mut n = 0int; }\n        loop/' \
    -e '/loop$/r prefix-invariant.rs' \
    -e '/if components.next()/e cat prefix-before.rs' \
    -e 's/components.next() != Some(expected)/!equal_component(candidate,expected)/' \
    -e 's/components.next().is_none()/candidate.is_none()/' \
    -e '/^            if .* {/r prefix-reject.rs' \
    -e '/^            }$/r prefix-after.rs' \
    -e '/let Some(Component::Normal(item))/e cat store-tail.rs' \
    -e 's/let Some(Component::Normal(item)) = components.next()/let Some(item) = as_normal(components.next())/' \
    -e '/let has_parent =/e cat store-name.rs' \
    -e 's/components.any(|part| matches!(part, Component::ParentDir))/contains_parent(\&mut components)/;s/item.as_bytes()/item/' "$out/store_path.rs"
  emit "$stores" '    pub fn blank_in(' blank_hash
  sed -i 's/\.map(Self)/.map(Self::wrap)/' "$out"/{bare_hash,store_path}.rs
  direct=${../src/files.rs}
  artifact=${../src/artifact.rs}
  # Select the whole method body independently of a multiline signature.
  method() {
    awk -v start="$2" 'index($0,start)==1 {found=1} found && !inside && /[{]$/ {inside=1;next}
      inside && /^    }$/ {exit} inside {print}' "$1"
  }
  method "$direct" '    pub fn rewrite_text(' | sed 's/self.edit(/generated_edit(actor,target,self, /;s/|output| output.rewrite(rewrite)/Text(rewrite)/' > "$out/generated_rewrite.rs"
  {
    echo 'verus_exec_expr!({'
    method "$direct" '    pub fn edit(' | sed 's/\&mut DirectOutput/io/;s/map_err(|cause| {/map_err(|cause| -> (e: DirectEditError<P,E>) ensures e.path==self.path, e.cause==cause {/'
    echo '})'
  } > "$out/generated_edit.rs"
  method "$direct" '    pub fn new(path: PathBuf)' | sed 's/output_metadata(\&path)/io.lookup_path(\&path)/' > "$out/generated_new.rs"
  sed -n '/^impl fmt::Display for DirectEditError {/,/^}$/p' "$direct" > display
  {
    echo '{'
    method display '    fn fmt(' | sed -e 's/write!(f, "{}: ", quoted_path(\&self.path))/f.path("{}: ",\&self.path)/' \
      -e 's/write!(f, "\([^"]*{e}[^"]*\)")/f.with_error("\1",e)/g' \
      -e 's/write!(f, "\([^"]*{error}[^"]*\)")/f.with_error("\1",error)/g'
    echo '}'
  } > "$out/generated_fmt.rs"
  sed -n '/^impl std::error::Error for DirectEditError {/,/^}$/p' "$direct" > source
  { echo '{'; method source '    fn source('; echo '}'; } > "$out/generated_source.rs"

  # Project the file variant. Reject changes anywhere in the variant dispatch,
  # including other operations before admission or after the file write.
  method "$artifact" '    pub fn rewrite(' > actual
  diff -bu actual - <<'RUST'
        self.check_edit_mode()?;
        match self {
            Self::Bytes(output) => rewrite::borrowed(output, edit),
            Self::File(open) => rewrite::file(&mut open.file, &mut open.size, edit),
        }
  RUST
  sed -n -e '1i{' -e '1s/self.check_edit_mode()/positioned(io,fd)/p' \
    -e '/Self::File(open) =>/s/ *Self::File(open) => rewrite::file(.*),/file_bytes(io,size,edit,actual)/p' -e '$a}' actual > "$out/generated_bytes.rs"
  method "$artifact" '    fn check_edit_mode(' > actual
  diff -bu actual - <<'RUST'
        if let Self::File(open) = self {
            positioned(open.file)?;
        }
        Ok(())
  RUST
  sed -n '/^fn positioned(file: /,/^}$/p' "$artifact" | sed '1c{' | sed 's/appends(file)/mode.appends(fd)/;s/Ok(file)/Ok(())/' > "$out/generated_positioned.rs"
  # Erase only top-level ghost blocks; retain every executable statement,
  # including early and final returns. The callback observes its actual reply.
  executable() {
    awk -v start="$2" 'index($0,start)==1 {found=1} found && !inside && /[{]$/ {inside=1;next}
      inside && /^}$/ {exit} inside && /^    proof_decl!.*}$/ {next}
      inside && /^    proof! [{]$/ {ghost=1;next} ghost && /^    }$/ {ghost=0;next}
      inside && !ghost {print}' "$1"
  }
  {
    echo '{'
    executable ${../src/artifact/rewrite.rs} 'pub(super) fn file<F: Backing' |
      sed 's/edit.edit(\&io.snapshot(\*size)?)/call(edit,\&io.snapshot(*size)?,actual)/'
    echo '}'
  } > "$out/generated_file.rs"
  sed -n '/^fn admission_error(/,/^}$/p' "$artifact" | sed -e '1c{' \
    -e 's/admission::Rejection::/admission::Rejection::/g;s/io::Error::new(/E::invalid(/; /io::ErrorKind::InvalidInput,/d; s/io::Error::other(/E::other(/' > "$out/generated_error.rs"
  admission=${../src/artifact/admission.rs}
  {
    echo '{'
    executable "$admission" 'pub(super) fn edit_checked<' | sed \
      -e 's/admit(io, file, Some(expected))/admit_native(io,abi,file,expected)/' \
      -e 's/io.invoke(file, size, editor)/invoke_bytes(\&mut io.kernel,file,size,editor,record,verified)/'
    echo '}'
  } > "$out/generated_checked.rs"
  test "$(method "$direct" '    fn update(&mut self, file: &File')" = '        Artifact::edit_checked(file, size, editor)'
  method "$artifact" '    pub(crate) fn edit_checked(' > actual
  diff -bu actual - <<'RUST'
        admission::edit_checked(&mut FileInspection, file, size, |file, size| {
            editor(&mut Artifact::File(FileArtifact { file, size }))
        })
        .map_err(admission_error)
  RUST
''
