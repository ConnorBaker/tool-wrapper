{
  runCommand,
  rustPlatform,
  staticRustLibSrc,
}:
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
  slice_index=${rustPlatform.rustLibSrc}/core/src/slice/index.rs
  sha256sum --check <<EOF
  8c2d4f2dd29808136d4a45878010f2edb7c64c3c197d564f86d034b33df4e8ec  $slice_index
  EOF
  cmp "$slice_index" ${staticRustLibSrc}/core/src/slice/index.rs
  test "$(body "$slice_index" '    fn index(&self, index: I)' '    ' | sed '1d')" = \
    '        index.index(self)'
  body "$slice_index" 'const unsafe fn get_offset_len_noubcheck<T>(' "" |
    sed -n '/    let ptr =/p; /    crate::intrinsics::aggregate_raw_ptr/p' |
    sed 's/ptr as \*const T/V::thin(slice)/;
      s/unsafe { crate::intrinsics::offset(ptr, offset) }/V::advance(slice, ptr, offset)/;
      s/crate::intrinsics::aggregate_raw_ptr(ptr, len)/(ptr, len)/' | wrap rust_offset_len
  sed -n '/^const unsafe impl<T> SliceIndex<\[T\]> for ops::Range<usize> {$/,/^}$/p' \
    "$slice_index" > "$TMPDIR/range"
  body "$TMPDIR/range" '    fn index(self, slice: &[T]) -> &[T] {' '    ' |
    sed -z 's/if let Some(new_len) = \(.*\)\n *\&\& \(.*\)\n *{\n/match \1 {\n Some(new_len) if \2 => {\n/' |
    sed '1d; /^ *\/\//d; s/self\./range./g; s/} else {/}, _ => {/;
      s/unsafe { \&\*get_offset_len_noubcheck(\(.*\)) }/let (ptr,len) = offset_len::<V>(\1); Some(V::shared(slice,ptr,len))/;' |
    { cat; echo '}'; } | wrap rust_slice_index
  unsupported() {
    sed -z 's/io::Error::new(\n *io::ErrorKind::Unsupported,\n *"\([^"]*\)",\n *)/diagnostic(Error::'"$1"', b"\1")/g'
  }
  section_editor() {
    awk '/^impl<F: FnMut.*sections::Edits /,/^}/' "$artifact" > "$TMPDIR/payload"
    body "$TMPDIR/payload" "    fn $1(" '    ' | sed '1d' | sed "$2" | wrap "payload_$1"
  }
  section_editor read 's/self.output.read(/self.read_owned(/'
  section_editor update 's/(self.update)(/self.update.call(/'
  section_editor write 's/self.output.write(\(.*\))/self.output.as_mut().unwrap().write(\1).map_err(native_error)/'

  awk '/^impl<F> elf::Source /,/^}/' "$artifact" > "$TMPDIR/planner"
  body "$TMPDIR/planner" '    fn size(' '    ' | sed '1d;s/self.output.size()/output.size()/' | wrap plan_size
  body "$TMPDIR/planner" '    fn error(' '    ' | sed '1d;s/elf::Fault::/Fault::/g' |
    unsupported CompressedSection | wrap plan_error
  body "$TMPDIR/planner" '    fn reserve<' '    ' | sed '1d; /^        items$/d;
    s/\.try_reserve(\(.*\))/self.allocation.try_reserve(items, \1)/; s/|_| io::ErrorKind::OutOfMemory.into()/allocation_error/' | wrap reserve

  body "$reader" '    fn with_pending<' '    ' | sed '1d;
    s/self.read_error.take()/read_error.take()/;
    s/read(\&mut pending)/native!("cache_load")/;
    s/self.read_error.set(\(.*\));/read_error = \1;/' | wrap with_pending
  body "$reader" '    fn file_bytes_at(' '    ' > "$TMPDIR/file-read"
  test "$(sed -n '2p' "$TMPDIR/file-read")" = '        self.cache.with_pending(|error| {'
  test "$(tail -2 "$TMPDIR/file-read")" = "$(printf '%s\n%s' \
    '            .map(metadata_cache::Slice::bytes)' '        })')"
  sed -n '/metadata_cache::bytes_at(/,/\.map(metadata_cache::Slice::bytes)/p' "$TMPDIR/file-read" |
    sed '$d; s/metadata_cache::bytes_at/cache::bytes_at/; s/self.file.size()/self.length()/;
      s/\boffset\b/at/g; s/\bcount\b/n/g;
      s/\&self.cache.blocks/self.slots/; s/^                error,/                \&mut pending,/;
      s/\&mut self.file/\&mut state.io/; s/|file, at, len| file.read(at, len),/load, \&mut state.cache,/' | wrap cache_load
  body "$ranges" 'pub(crate) fn within(' "" | sed -n '/    let range =/,/    Some(bytes)/p' |
    sed '/    proof_decl!/d; /    proof! {/,/^    }/d;
      s/let bytes = \&region\[range\];/let bytes = slice_index::<V>(region,range)?;/' | wrap memory_window
  body "$reader" '    fn read_bytes_at(' '    ' | sed '1d' > "$TMPDIR/bytes"
  test "$(sed '/^            Artifact::Bytes(bytes) => /d' "$TMPDIR/bytes")" = "$(printf '%s\n' \
    '        match self.file {' \
    '            Artifact::File(_) => self.file_bytes_at(offset, count),' \
    '        }')"
  sed -n 's/ *Artifact::Bytes(bytes) => \(.*\),$/\1/p' "$TMPDIR/bytes" |
    sed 's/within(/memory_window::<V>(/; s/offset, count/at, n/; s/ok_or(())/ok_or(Error::Malformed)/' |
    wrap memory_window_call
  body "$reader" '    fn from_header(' '    ' | sed '1d
    s/Self {/ElfHeaderVersion {/
    s@header.e_type(LittleEndian).0@include!(concat!(env!("OBJECT_ELF_FIELDS"), "/e_type.rs"))@
    s@header.e_machine(LittleEndian).0@include!(concat!(env!("OBJECT_ELF_FIELDS"), "/e_machine.rs"))@
    s/header.e_ident().os_abi.0/read_value!(bytes, layout::e_ident + layout::os_abi, u8)/
    s/header.e_ident().abi_version/read_value!(bytes, layout::e_ident + layout::abi_version, u8)/
    s@header.e_version(LittleEndian)@include!(concat!(env!("OBJECT_ELF_FIELDS"), "/e_version.rs"))@
  ' | wrap version_fields
  body "$reader" '    fn header(' '    ' | sed '1d' |
    sed -z 's/self\n            \.data\n            \.cache\n            \.finish(Header::parse(self.data), unsupported)/finish_header(parse(self, state), unsupported)/' |
    sed 's/|| io::Error::other("\(.*\)")/verus_exec_expr!(|| -> (r:Error) ensures r == Error::Identification, { diagnostic(Error::Identification, b"\1") })/;
      s/let endian = header.endian()/let _endian = header.ident.endian()/;
      s/\.map_err(|_| unsupported())/.map_err(verus_exec_expr!(|_:Error| -> (r:Error) ensures r == Error::Identification, { unsupported() }))/;
      s/Decoded {/WireTables {/; s/^                header,$/                header: header.header,/;
      s/u64::from(header.e_ehsize(endian))/header.header_size as u64/;
      s/header.e_shoff(endian)/header.header.e_shoff/;
      s/header.e_shnum(endian)/header.header.e_shnum/;
      s/header.e_phoff(endian)/header.header.e_phoff/;
      s/ElfHeaderVersion::from_header(header)/header.version/;' | wrap identify
  table_body() {
    body "$reader" "    fn $1(" '    ' | sed '1d' |
      sed -z 's/self\.data\n            \.cache\n            \.result/self.data.cache.result/g'
  }
  table_body sections | sed \
    's/self.data.cache.result(self.header.section_headers(LittleEndian, self.data))/section_slice!(R, self.header.section_headers(LittleEndian, \&self.data, state))/' | wrap sections
  table_body name_index | sed \
    -e 's/self.data.cache.result(self.header.section_strings_index(LittleEndian, self.data))/self.header.section_strings_index(LittleEndian, \&self.data, state)/' \
    -e 's/\.map(|index| \(.*\))/.map(verus_exec_expr!(|index:SectionIndex| -> (r:usize) ensures r == index.0, { \1 }))/' | wrap name_index
  table_body kind | sed \
    -e 's/table_driver::RowKind/RowKind/; s/row.sh_type(LittleEndian).0/row.sh_type(elf_wire_rows::LittleEndian)/' \
    -e 's/row.sh_flags(LittleEndian).contains(abi::SHF_COMPRESSED)/row.sh_flags(elf_wire_rows::LittleEndian) \& 0x800 != 0/' | wrap kind
  table_body strings | sed \
    's/self.data.cache.result(row.data(LittleEndian, self.data))/row.data(elf_wire_rows::LittleEndian, \&self.data, state)/' | wrap strings
  awk '/^impl.*ReadRef.*for NameBytes/,/^}/' "$reader" > "$TMPDIR/names"
  body "$TMPDIR/names" '    fn read_bytes_at_until(' '    ' |
    sed '1d; s/\bread_until(/checked_name(/' | wrap name_bytes
  awk '/^impl elf::ObjectRow for SectionHeader64/,/^}/' "$reader" > "$TMPDIR/row"
  body "$TMPDIR/row" "    fn read<" '    ' | sed '1d' | wrap read_row
  body "$reader" '    fn program_count(' '    ' | sed '1d' |
    sed -z 's/data\n                \.cache\n                \.result(header.program_headers(LittleEndian, data))/header.program_headers(LittleEndian, \&data, state)/' |
    sed 's/header.e_phoff(LittleEndian)/header.e_phoff/;
      s/data.cache.result(header.phnum(LittleEndian, data))/header.phnum(LittleEndian, \&data, state)/;
      s/rows.len()/program_table_len(rows)/' | wrap program_count
  body "$artifact" 'fn malformed_elf(' "" | sed '1d;
    s/io::Error::other("\(.*\)")/diagnostic(Error::Malformed, b"\1")/' | wrap malformed_elf
  body "$reader" '    fn length(' '    ' | sed '1d;s/self.data.file.size()/self.data.length()/' | wrap artifact_length
  body "$reader" '    fn reject(' '    ' | sed '1d' | unsupported UnsupportedVersion | wrap reject
  body "$reader" '    fn malformed(' '    ' | sed '1d' | wrap malformed
  body "$reader" '    fn compressed_names(' '    ' | sed '1d' | unsupported CompressedNames | wrap compressed_names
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
  test "$(body "$reader" '    fn result<' '    ' | sed '1d')" = \
    '        self.finish(parsed, malformed_elf)'
  test "$(body "$reader" '    fn finish<' '    ' | sed -n '/) -> io::Result<T> {/,$p' | sed '1d')" = \
    '        metadata_cache::finish(self.read_error.take(), parsed, format_error)'
''
