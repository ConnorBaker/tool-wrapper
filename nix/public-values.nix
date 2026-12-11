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
''
