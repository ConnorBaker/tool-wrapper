{
  runCommand,
  rustLibSrc,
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
  expect_body() {
    body "$1" "$2" "$3" > "$TMPDIR/adapter"
    cmp -s "$TMPDIR/adapter" - || { echo "unexpected ELF adapter: $2" >&2; exit 1; }
  }
  # Both Vec borrows expose the same storage and length. Vec indexing
  # forwards through Deref to the range implementation below.
  vec=${rustLibSrc}/alloc/src/vec/mod.rs
  test "$(body "$vec" '    fn index(&self, index: I)' '    ' | sed '1d')" = '        Index::index(&**self, index)'
  test "$(body "$vec" '    fn deref(&self)' '    ' | sed '1d')" = '        self.as_slice()'
  for method in as_ptr as_mut_ptr; do
    test "$(body "$vec" "    pub const fn $method(" '    ' | tail -1)" = '        self.buf.ptr()'
  done
  body "$vec" '    pub const fn as_slice(&self)' '    ' |
    grep -Fxq '            &*core::intrinsics::aggregate_raw_ptr::<*const [T], _, _>(self.as_ptr(), self.len)'
  body "$vec" '    pub const fn as_mut_slice(&mut self)' '    ' |
    grep -Fxq '            &mut *core::intrinsics::aggregate_raw_ptr::<*mut [T], _, _>(self.as_mut_ptr(), self.len)'
  cache=${../src/artifact/metadata_cache.rs}
  # The verified cache begins with fresh slots and no pending I/O error.
  sed -n '/^impl Cache {$/,/^}$/p' "$reader" > "$TMPDIR/cache"
  expect_body "$TMPDIR/cache" '    pub(super) const fn new() -> Self {' '    ' <<'RS'
      pub(super) const fn new() -> Self {
          Self {
              blocks: [const { OnceCell::new() }; metadata_cache::SLOTS],
              read_error: Cell::new(None),
          }
  RS
  sed -n '/^impl Slot for std::cell::OnceCell</,/^}$/p' "$cache" > "$TMPDIR/slot"
  # OnceCell permissions model these exact calls on the selected slot.
  expect_body "$TMPDIR/slot" '    fn block(' '    ' <<'RS'
      fn block(&self) -> Option<&(u64, Vec<u8>)> {
          self.get()
  RS
  expect_body "$TMPDIR/slot" '    fn store(' '    ' <<'RS'
      fn store(&self, block: (u64, Vec<u8>)) -> &(u64, Vec<u8>) {
          self.get_or_init(|| block)
  RS
  # Observing a borrowed slice in the proof preserves the native borrow.
  expect_body "$cache" '        pub(super) fn native(' '        ' <<'RS'
          pub(super) fn native(bytes: &'a [u8]) -> Self {
              Self { bytes }
  RS
  body "$TMPDIR/slot" "    fn empty<'a>()" '    ' | sed '1d;s/Slice::native(/C::observe(/' | wrap cache_empty
  body "$TMPDIR/slot" '    fn slice(block:' '    ' |
    sed '1d;s/Slice::native(\&block.1\[range\])/slice_index::<C>(C::shared_vec(\&block.1),range).unwrap()/' | wrap cache_slice

  slice_index=${rustLibSrc}/core/src/slice/index.rs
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
  section_editor update ""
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
  sed '1,2d;$d' "$TMPDIR/file-read" |
    sed '$d; s/metadata_cache::bytes_at/cache::bytes_at/; s/self.file.size()/self.length()/;
      s/\boffset\b/at/g; s/\bcount\b/n/g;
      s/\&self.cache.blocks/self.slots/; s/^                error,/                \&mut pending,/;
      s/\&mut self.file/\&mut state.io/; s/|file, at, len| file.read(at, len),/load, \&mut state.cache,/' | wrap cache_load
  body "$ranges" 'pub(crate) fn within(' "" | sed '1d' |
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
      s/header.e_phentsize(endian)/header.header.e_phentsize/;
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
  awk '/^impl elf::ObjectRow for SectionHeader64/,/^}/' "$reader" > "$TMPDIR/row"
  body "$TMPDIR/row" "    fn read<" '    ' | sed '1d' | wrap read_row
  table_body program_count | sed \
    's/self.data.cache.result(self.header.phnum(LittleEndian, self.data))/self.header.phnum(LittleEndian, \&self.data, state)/' | wrap program_count
  body "$artifact" 'fn malformed_elf(' "" | sed '1d;
    s/io::Error::other("\(.*\)")/diagnostic(Error::Malformed, b"\1")/' | wrap malformed_elf
  body "$reader" '    fn length(' '    ' | sed '1d;s/self.data.file.size()/self.data.length()/' | wrap artifact_length
  body "$reader" '    fn reject(' '    ' | sed '1d' | unsupported UnsupportedVersion | wrap reject
  body "$reader" '    fn malformed(' '    ' | sed '1d' | wrap malformed
  body "$reader" '    fn compressed_names(' '    ' | sed '1d' | unsupported CompressedNames | wrap compressed_names
  body "$reader" '    fn allows(' '    ' | sed '1d; s/(self.policy)(/self.policy.call(/' | wrap version_call
  # The model carries policy inside data. Only fold this exact constructor,
  # including the bindings of the inputs and the absence of other effects.
  body "$reader" 'pub(super) fn tables<' "" | sed '1,/^) -> io::Result</d' |
    sed -zn 's/^    table_driver::admit(Initial {\n        data: Metadata { file, cache },\n        policy: accept_additional_version,\n    })\n$/    table_driver::admit(Initial { data },state,visit)\n/p' > "$TMPDIR/admit"
  test -s "$TMPDIR/admit"
  wrap admit < "$TMPDIR/admit"

  body "$artifact" 'pub fn edit_elf_sections_with_versions(' "" > "$TMPDIR/public"
  sed -n '/let plan = {/,/    };/p' "$TMPDIR/public" | sed -n '/elf::prepare/p' |
    sed 's/elf::prepare(\&editor/editor::prepare(\&*io/' | wrap prepare
  sed -n '/) -> io::Result<bool> {$/,$p' "$TMPDIR/public" | sed '1d
    s/let mut editor = SectionEditor { output, update };/let editor = output;/
    s/let cache = object_elf::Cache::new();/let (slots, cache) = cache::once::empty::<A::Placement>(verus_exec_expr!(Ghost(editor.image())));/
    s/let tables = object_elf::tables(editor.output, \&cache, accept_additional_version);/prepare_artifact::<cache::once::Indexed<A::Placement>,V,K,A,F,B,P>(editor, name, accept_additional_version, \&slots, cache)/
    /elf::prepare/d
    s/sections::edit(\&mut editor/sections::edit(editor/
  ' | wrap public

  body "$artifact" 'pub fn edit_elf_sections(' "" | sed '1,/) -> io::Result<bool> {$/d' > "$TMPDIR/default"
  sed -n 's/.*|_[^|]*| \(.*\), update).*/\1/p' "$TMPDIR/default" | wrap default_policy
  sed 's/edit_elf_sections_with_versions(/edit_elf_sections_with_versions::<V,K,A,F,B,RejectVersions>(/;
       s/|_[^|]*| .*, update/RejectVersions/' "$TMPDIR/default" | wrap default_entry

  # The native cache delegates directly to the shared first-error
  # projection. Pinned Verus ReadRef carries that error at the failed call.
  test "$(body "$reader" '    fn result<' '    ' | sed '1d')" = \
    '        self.finish(parsed, malformed_elf)'
  test "$(body "$reader" '    fn finish<' '    ' | sed -n '/) -> io::Result<T> {/,$p' | sed '1d')" = \
    '        metadata_cache::finish(self.read_error.take(), parsed, format_error)'
''
