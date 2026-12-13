{ runCommand, rustLibSrc }:
runCommand "library-wrapper-entry" { } ''
  source=${../src/process/invocation.rs}
  mkdir -p "$out"

  # These wrapper modes share the pinned argument, readlink and diagnostic
  # leaves with the packaged entry. Bind the public macro and the empty owner.
  macros=${../src/lib.rs}
  # Check all arms in order, including any added earlier arm and the initializer.
  sed -n '/^macro_rules! wrap_tool {$/,/^}$/p' "$macros" |
    sed '/^ *\/\//d' > "$TMPDIR/wrap-tool"
  cat <<'WRAP_TOOL' | cmp - "$TMPDIR/wrap-tool"
  macro_rules! wrap_tool {
      (launcher => $adapt:expr $(,)?) => {
          $crate::wrap_tool!(@invoke $crate::process::Invocation::Launcher, $adapt)
      };
      ($name:expr, $adapt:expr $(,)?) => {
          $crate::wrap_tool!(@invoke $crate::process::Invocation::Standalone($name), $adapt)
      };
      (@forward) => {
          $crate::wrap_tool!(@initialize $crate::process::forward_main())
      };
      (@invoke $invocation:expr, $adapt:expr) => {
          $crate::wrap_tool!(@initialize $crate::process::wrapper_main($invocation, $adapt))
      };
      (@initialize $main:expr) => {{
          #[used]
          #[unsafe(link_section = ".init_array")]
          static SAVE_INVOCATION: extern "C" fn() = $crate::process::save_invocation;
          $main
      }};
  }
  WRAP_TOOL
  grep -Fxq '    io::Error::other("invalid installed wrapper name")' "$source"
  grep -Fxq 'pub type InputFiles = staged::Owners<Arc<File>>;' ${../src/files.rs}
  grep -Fxq '        Self(Vec::new())' ${../src/files/staged.rs}
  emit() {
    {
      echo 'verus_exec_expr!({'
      awk -v start="$1" 'index($0, start) == 1 {take = 1} take {print} take && /^    }$/ {exit}' "$source" |
        sed '1,/'"$2"'/d;$d'
      echo '})'
    } > "$out/$3.rs"
  }
  emit '    fn new(' 'io::Result<Self> {' tool
  # For single-line signatures, remove just the signature.
  emit_line() {
    {
      echo 'verus_exec_expr!({'
      awk -v start="$1" 'index($0, start) == 1 {take = 1; next} take && /^    }$/ {exit} take {print}' "$source"
      echo '})'
    } > "$out/$2.rs"
  }
  emit_line '    fn has_name(path:' has-name
  emit_line '    fn directory(&self)' directory
  emit_line '    fn basename(&self)' basename
  sed -i 's/Path::new(OsStr::from_bytes(path)).file_name()/file_name(path)/' "$out/has-name.rs"
  sed -i 's/self.as_ref().file_name().map(OsStrExt::as_bytes)/file_name(self.as_slice())/' "$out/basename.rs"
  # Inline the pinned Option cases, retaining the executable fallback.
  option=${rustLibSrc}/core/src/option.rs
  sed -n '1541,1544p' "$option" | sed 's/match self/let parent = match name/;
    s/Some(x) => f(x)/Some(_) => parent(executable)/; $s/}/};/' > and_then
  sed -n '1040,1043p' "$option" | sed 's/match self/match parent/' > unwrap_or
  sed -i 's/self.as_ref()/self.as_slice()/; /^        executable$/d;
    s/^            \.file_name()$/        let name = file_name(executable);/;
    /^            \.and_then(|_| executable.parent())$/ {
      r and_then
      d
    }
    /\.unwrap_or(/ {
      s/\.unwrap_or(\(.*\))/let default = \1;/
      r unwrap_or
    }
    /^            \.as_os_str()$/d; /^            \.as_bytes()$/d' "$out/directory.rs"
  emit_line '    fn name(self)' name
  emit_line '    fn resolve(' resolve
  emit_line '    fn prepare(' prepare
  emit_line '    fn invoke(' invoke
  emit_line '    fn report(&mut self, error: io::Error)' report
  {
    echo 'verus_exec_expr!({'
    awk '/^pub fn wrapper_main\(/ {take = 1} take && /^\) -> ExitCode \{/ {body = 1; next}
         take && /^}$/ {exit} body {print}' "$source"
    echo '})'
  } > "$out/wrapper.rs"
  {
    echo 'verus_exec_expr!({'
    awk '/^fn read_launcher\(/ {take = 1; next} take && /^}$/ {exit} take {print}' "$source"
    echo '})'
  } > "$out/launcher.rs"

  sed -i 's/tool_names(\&executable,/tool_names(executable,/; s/name.map(str::as_bytes)/name/; s/OsStr::from_bytes(names.name).to_owned()/crate::exec_runtime::copy_word(names.name)/;
    s/OsString::from_vec(names.argv0)/names.argv0/;
    s/PathBuf::from(OsString::from_vec(names.installed))/names.installed/;
    s/PathBuf::from(OsString::from_vec(names.vendor))/names.vendor/;
    s/inputs: InputFiles::default()/inputs: crate::staged::Owners(Vec::new())/' "$out/tool.rs"
  sed -i 's/original_arguments()/original.into_iter()/; s/executable()/executable::<_,E>(self.io.reader(),log)/;
    /let (argv0, args) =/a\
    proof {\
        let words = original@;\
        assert(args@ =~= if words.len() == 0 { words } else { words.skip(1) });\
    }' "$out/resolve.rs"
  sed -i 's/command_words::launcher::<PathBuf>/command_words::launcher::<Vec<u8>>/;
    s/PathBuf::from(OsString::from_vec(parts.path))/parts.path/;
    s/||io::Error::other("expected an absolute launcher path")/bad_launcher/;
    s/|| io::Error::other("expected an absolute launcher path")/bad_launcher/' "$out/launcher.rs"
  sed -i 's/path.file_name()/path.basename()/;
    s/OsStr::new(name)/name/; s/OsStr::new("tool")/b"tool"/;
    s/report_startup(label, \&error);/report_line(self.io.at_lock(),label,error)/;
    /report_line/i\
    proof { assert(label@ == diagnostic_label(self.invocation,self.launcher)); }' "$out/report.rs"
  sed -i 's/launcher: None,/launcher: None, io,/;
    s/ExitCode::from(super::entry::run(\&mut startup, wrapper))/checked_run(startup, wrapper, native_arguments::copy(saved,memory))/' "$out/wrapper.rs"
''
