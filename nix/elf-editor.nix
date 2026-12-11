{ runCommand }:
runCommand "native-elf-editor" { } ''
  mkdir -p "$out"
  artifact=${../src/artifact.rs}
  reader=${../src/artifact/object_elf.rs}
  ranges=${../src/file_bytes.rs}

  # Cut out source methods and substitute only model receivers, ghost
  # state, and representation conversions at the checked boundaries.
  body() {
    awk -v start="$2" -v indent="$3" '
      index($0,start)==1 { active=1 }
      active && $0 ~ ("^" indent "}") { exit }
      active { print }
      END { if (!active) exit 1 }
    ' "$1"
  }
  wrap() { { echo '{'; cat; echo '}'; } > "$out/$1.rs"; }
  section_editor() {
    awk '/^impl<F: FnMut.*sections::Edits /,/^}/' "$artifact" > "$TMPDIR/payload"
    body "$TMPDIR/payload" "    fn $1(" '    ' | sed '1d' | sed "$2" | wrap "payload_$1"
  }
  section_editor read 's/self.output.read(/self.read_owned(/'
  section_editor update 's/(self.update)(/self.update.call(/'
  section_editor write 's/self.output.write(\(.*\))/self.output.as_mut().unwrap().write(\1).map_err(native_error)/'

  awk '/^impl<F> elf::Source /,/^}/' "$artifact" > "$TMPDIR/planner"
  body "$TMPDIR/planner" '    fn size(' '    ' | sed '1d;s/self.output.size()/output.size()/' | wrap plan_size
  body "$TMPDIR/planner" '    fn error(' '    ' | sed '1d;s/elf::Fault::/Fault::/g; s/malformed_elf()/Error::Malformed/;
    /Fault::Compressed/,+3c\            Fault::Compressed => Error::CompressedSection,' | wrap plan_error
  body "$TMPDIR/planner" '    fn reserve<' '    ' | sed '1d; /^        items$/d;
    s/\.try_reserve(\(.*\))/self.allocation.try_reserve(items, \1)/; s/|_| io::ErrorKind::OutOfMemory.into()/allocation_error/' | wrap reserve

  body "$reader" '    fn file_bytes_at(' '    ' | sed -n '/metadata_cache::bytes_at(/,/\.map(metadata_cache::Slice::bytes)/p' |
    sed '$d; s/metadata_cache::bytes_at/cache::bytes_at/; s/self.file.size()/self.length()/;
      s/\boffset\b/at/g; s/\bcount\b/n/g;
      s/\&self.cache.blocks/self.slots/; s/^                error,/                \&mut pending,/;
      s/\&mut self.file/\&mut state.io/; s/|file, at, len| file.read(at, len),/load, \&mut state.cache,/' | wrap cache_load
  body "$ranges" 'pub(crate) fn within(' "" | sed -n '/    let range =/,/    Some(bytes)/p' |
    sed '/    proof_decl!/d; /    proof! {/,/^    }/d;
      s/let bytes = \&region\[range\];/let bytes = V::subslice(region,range);/' | wrap memory_window
  body "$reader" '    fn read_bytes_at(' '    ' |
    sed -n 's/ *Artifact::Bytes(bytes) => \(.*\),$/\1/p' |
    sed 's/within(/memory_window::<V>(/; s/offset, count/at, n/; s/ok_or(())/ok_or(Error::Malformed)/' |
    wrap memory_window_call
  body "$reader" '    fn from_header(' '    ' | sed '1d
    s/Self {/ElfHeaderVersion {/
    s/header.e_type(LittleEndian).0/read_value!(bytes, 16, u16)/
    s/header.e_machine(LittleEndian).0/read_value!(bytes, 18, u16)/
    s/header.e_ident().os_abi.0/read_value!(bytes, 7, u8)/
    s/header.e_ident().abi_version/read_value!(bytes, 8, u8)/
    s/header.e_version(LittleEndian)/read_value!(bytes, 20, u32)/
  ' | wrap version_fields
  body "$reader" '    fn allows(' '    ' | sed '1d; s/(self.policy)(/self.policy.call(/' | wrap version_call
  body "$reader" 'pub(super) fn tables<' "" | sed -n '/    table_driver::admit(/,$p' |
    sed '/data: Metadata { file, cache }/c\        data,
         /policy: accept_additional_version,/d
         s/})/},state,visit)/' | wrap admit

  body "$artifact" 'pub fn edit_elf_sections_with_versions(' "" > "$TMPDIR/public"
  sed -n '/let plan = {/,/    };/p' "$TMPDIR/public" | sed -n '/elf::prepare/p' |
    sed 's/elf::prepare(\&editor/editor::prepare(\&*io/' | wrap prepare
  sed -n '/) -> io::Result<bool> {$/,$p' "$TMPDIR/public" | sed '1d
    s/let mut editor = SectionEditor { output, update };/let editor = output;/
    s/let cache = object_elf::Cache::default();/let (slots, cache) = cache::once::empty::<C>(verus_exec_expr!(Ghost(editor.image())));/
    s/let tables = object_elf::tables(editor.output, \&cache, accept_additional_version);/prepare_artifact::<cache::once::Indexed<C>,V,K,A,F,B,P>(editor, name, accept_additional_version, \&slots, cache)/
    /elf::prepare/d
    s/sections::edit(\&mut editor/sections::edit(editor/
  ' | wrap public

  body "$artifact" 'pub fn edit_elf_sections(' "" | sed -n '/    edit_elf_sections_with_versions(/p' > "$TMPDIR/default"
  sed -n 's/.*|_[^|]*| \(.*\), update).*/\1/p' "$TMPDIR/default" | wrap default_policy
  sed 's/edit_elf_sections_with_versions(/edit_elf_sections_with_versions::<C,V,K,A,F,B,RejectVersions>(/;
       s/|_[^|]*| .*, update/RejectVersions/' "$TMPDIR/default" | wrap default_entry

  # The native cache delegates directly to the shared first-error
  # projection. Pinned Verus ReadRef carries that error at the failed call.
  grep -Fx '        metadata_cache::finish(self.read_error.take(), parsed, format_error)' "$reader"
  grep -Fx '            Artifact::File(_) => self.file_bytes_at(offset, count),' "$reader"
''
