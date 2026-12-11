{ runCommand }:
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
  cat > environment-proof.rs <<'VERUS'
    proof {
        assert(environment.reads().last() == ("BUILD_PATH_PREFIX_MAP"@, observed(value)));
        assert((b"")@ =~= Seq::<u8>::empty());
    }
  VERUS
  # Interpret the Unix string and its borrow as the original byte vector.
  sed -i -e 's/env::var_os/environment.var_os/; s/value.as_deref()/value/; s/as_bytes()/as_slice()/' \
    -e '/let value =/r environment-proof.rs' "$out/environment.rs"
  emit "$paths" '    pub fn parse(' parse
  emit "$paths" '    pub const fn is_empty(' empty
  emit "$paths" '    pub fn remap(' remap
  emit "$stores" '    pub fn from_bytes(' bare_hash
  emit "$stores" '    pub fn from_store_path(' store_path

  cat > component-before.rs <<'VERUS'
    let ghost rest = components.remaining();
    proof {
        assert(suffix@[0] == Component::Normal(*item));
        assert(rest.map_values(|part: &Component| *part) =~= suffix@.skip(1));
    }
  VERUS
  cat > component-after.rs <<'VERUS'
    proof {
        let tail = suffix@.skip(1);
        if has_parent {
            let at = rest.len() - components.remaining().len() - 1;
            assert(0 <= at < rest.len());
            assert(*rest[at] == Component::ParentDir);
            assert(tail[at] == Component::ParentDir);
        } else {
            assert forall|i:int| 0 <= i < tail.len() implies !(#[trigger] tail[i] is ParentDir) by {
                assert(tail[i] == *rest[i]);
            }
        }
        assert(has_parent == tail.contains(Component::ParentDir));
    }
  VERUS
  # The path dependency supplies the component suffix and its borrowed names.
  sed -i \
    -e 's/path\.strip_prefix(store_dir)\.ok()?/paths.suffix(path, store_dir)?/' \
    -e 's/suffix\.components()/suffix.iter()/; s/item\.as_bytes()/*item/' \
    -e 's/\.any(|part| matches!(part, \(Component::[A-Za-z]*\)))/.any(|part: \&Component| -> (b: bool) ensures b == (*part is ParentDir), { matches!(part, \1) })/' \
    -e '/let has_parent =/e cat component-before.rs' \
    -e '/let has_parent =/r component-after.rs' "$out/store_path.rs"
  emit "$stores" '    pub fn blank_in(' blank_hash
  sed -i 's/\.map(Self)/.map(Self::wrap)/' "$out"/{bare_hash,store_path}.rs
  direct=${../src/files.rs}
  artifact=${../src/artifact.rs}
  # Select the whole method body independently of a multiline signature.
  method() {
    awk -v start="$2" 'index($0,start)==1 {found=1} found && !inside && /[{]$/ {inside=1;next}
      inside && /^    }$/ {exit} inside {print}' "$1"
  }
  method "$direct" '    pub fn rewrite_text(' | sed 's/self.edit(/self.edit(io, /;s/|output| output.rewrite(rewrite)/Text(rewrite)/' > "$out/generated_rewrite.rs"
  {
    echo 'verus_exec_expr!({'
    method "$direct" '    pub fn edit(' | sed 's/\&mut DirectOutput/io/;s/map_err(|cause| {/map_err(|cause| -> (e: DirectEditError<P,E>) ensures e.path==self.path, e.cause==cause {/'
    echo '})'
  } > "$out/generated_edit.rs"
  method "$direct" '    pub fn new(path: PathBuf)' | sed 's/output_metadata(\&path)/io.lookup(\&path)/' > "$out/generated_new.rs"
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
  sed -n -e '1i{' -e '1s/self.check_edit_mode()/positioned(mode,fd)/p' \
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
      -e 's/admit(io, file, Some(expected))/capture_admission(io,file,expected,record)/' \
      -e 's/io.invoke(file, size, editor)/invoke_bytes(io,file,size,editor,record)/'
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
