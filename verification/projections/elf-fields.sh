cd ${VENDOR}/object-0.41.0/src
sha256sum --check --strict <<'EOF'
824c596f33ba4c19c2bba92d5de48a72748e32143e22e963a831541a7a4c6e42  pod.rs
b66d30772f2fc1959d99356e013bc334435bef91a6157f782244ca6e411975cd  read/elf/file.rs
42eec2c733405b8e50fb48141591ad76c9667173581e6e67e2b0a5348d48ada5  read/elf/section.rs
9ad01048a772ab526f6d4d27436b9ddeb4ce07ea541bf5f327619d4d076bb92b  read/util.rs
a184ec6e27b724e4ad7f93ca8a174efce2057f6878c9f664f19882a2c458ed02  read/read_ref.rs
11aa14d819cdffea5620e639453276ba826f285018cfce8b079ea0d149d68bc1  elf.rs
e0f3ae7d66cefccace217bc7e4de02ffd3697c5d66be118f108f283a3fabe6cc  endian.rs
6ae9620401e973778ade017bc00edfbdd41659bf550d7a6587212c085d0da6af  constants.rs
EOF
mkdir -p "$out"
block() { { echo '{'; sed -n "$1" "$reader"; echo '}'; } > "$out/$2.rs"; }
reader=read/read_ref.rs
{ echo '{'; sed -n '143,152p' "$reader" | sed 's/self\.get/data.get/'; echo '}'; } > "$out/slice_read_until.rs"
reader=read/elf/file.rs
# Replace generic POD dispatch by its exact ELF64 positioned-read contract.
{ echo '{'; sed -n '595,602p' "$reader" | sed 's/\.read_at::<Self>(0)/.read_header_at(0, state)/'; echo '}'; } > "$out/header_parse.rs"
block '609,615p' header_supported
{ echo '{'; sed -n '635p' "$reader" | sed 's/Self::Endian/LittleEndian/'; echo '}'; } > "$out/header_endian.rs"
block '619p' is_class_32
block '623p' is_class_64
block '627p' is_little_endian
block '631p' is_big_endian
block '943p' is_type_64
{ echo '{'; sed -n '956p' "$reader" | sed 's/\&self.e_ident/self/'; echo '}'; } > "$out/e_ident.rs"
# The native Rust compiler checks these offsets against the actual POD fields.
{
  echo 'verus! { #[allow(non_upper_case_globals)] pub(super) mod layout {'
  sed -nE '/^    field_layout!/,/^    \);$/{
    /field_layout!|\);/d; s/[[:space:]]+//g; s/,/\n/g;
    s/([a-z_]+):([0-9]+)/pub const \1: usize = \2;/g; p;
  }' ${SOURCE}/src/artifact/object_elf.rs
  sed -nE 's/^    (ELFCLASS32|ELFCLASS64|ELFDATA2LSB|ELFDATA2MSB|EV_CURRENT) = ([0-9]+),/pub const \1: u8 = \2;/p' elf.rs
  test "$(sed -n '/^pub const ELFMAG:/p' elf.rs)" = "pub const ELFMAG: [u8; 4] = [0x7f, b'E', b'L', b'F'];"
  echo '} }'
} > "$out/layout.rs"
getter() {
  awk -v method="    fn $1(" '
    index($0, method) == 1 { active=1; next }
    active && /^    }/ { exit }
    active { print }
    END { if (!active) exit 1 }
  ' "$2"
}
raw_getter() {
  getter "$1" "$2" |
    sed -E 's/self\.([a-z_]+)\.get\(endian\)/read_value!('"$3"', layout::\1, '"$4"')/'
}
sed -n '931,$p' read/elf/file.rs > "$TMPDIR/header_fields"
sed -n '1262,$p' read/elf/section.rs > "$TMPDIR/row_fields"
decoded_getters() {
  local receiver="$1" source="$2"
  shift 2
  echo "impl $receiver {"
  for pair; do
    local field="${pair%:*}" type="${pair#*:}"
    echo "fn $field(&self, _: LittleEndian) -> (r: $type) ensures r == self.$field, {"
    getter "$field" "$source" | sed 's/\.get(endian)//'
    echo '}'
  done
  echo '}'
}
{
  echo 'verus! {'
  decoded_getters Header "$TMPDIR/header_fields" e_shoff:u64 e_phoff:u64 e_shentsize:u16 \
    e_phentsize:u16 e_shnum:u16 e_phnum:u16 e_shstrndx:u16
  decoded_getters Zero "$TMPDIR/row_fields" sh_size:u64 sh_link:u32 sh_info:u32
  echo '}'
} > "$out/table_fields.rs"
for pair in e_type:u16 e_machine:u16 e_version:u32 e_ehsize:u16; do
  field=${pair%:*}
  { echo '{'; raw_getter "$field" "$TMPDIR/header_fields" 'bytes' "${pair#*:}"; echo '}'; } > "$out/$field.rs"
done
{
  echo 'verus! { impl WireRow {'
  for pair in sh_name:32 sh_type:32 sh_flags:64 sh_offset:64 sh_size:64; do
    field=${pair%:*}
    width=${pair#*:}
    echo "pub(crate) fn $field(&self, _: LittleEndian) -> (r: u$width)"
    echo "ensures r == vstd::bytes::spec_u${width}_from_le_bytes(self.0@.subrange(layout::$field as int, layout::$field + $((width / 8)))), {"
    raw_getter "$field" "$TMPDIR/row_fields" '\&self.0' "u$width"
    echo '}'
  done
  echo '} }'
} > "$out/row_fields.rs"
# Pass the same verification state through positioned reads, including
# calls from one locked dependency method into another.
state() {
  sed -e 's/(endian, data)/(endian, data, state)/g' \
    -e 's/\.read_at(shoff)/.read_at(shoff, state)/' \
    -e 's/\.read_slice_at(\([^)]*\))/.read_slice_at(\1, state)/' \
    -e 's/\.read_bytes_at(offset, size)/.read_bytes_at(offset, size, state)/'
}
body() {
  {
    echo '{'
    sed -n "$1" "$reader" | sed \
      -e 's/mem::size_of::<Self::SectionHeader>()/SECTION_WIDTH/g' \
      -e 's/Ok(\&\[\])/Ok(None)/g; s/\.map(Some)/.map(some)/; /^[[:space:]]*\.into()$/d' \
      -e 's/self\.0/self/g; s/SHN_HIRESERVE, !0/SHN_HIRESERVE, u16::MAX/'
    echo '}'
  } > "$out/$2.rs"
}
body '647,659p' section_zero
block '666,674p' program_count
body '681,694p' section_count
block '705,719p' name_index
# The proof uses the exact byte borrow behind the typed slice. A
# successful empty slice requests no file bytes in these object methods.
body '759,775p' section_table
{ echo '{'; sed -n '786,787p' "$reader" |
  sed 's/|index| SectionIndex(index as usize)/to_section_index/'; echo '}'; } > "$out/section_strings_index.rs"
reader=elf.rs
body '974,978p' direct_index
body '983p' special_index
body '988,989p' reserved_index
reader=read/elf/section.rs
block '722,724p' row_name
block '751,755p' row_file_range
block '767,772p' row_data
sed -i 's/\.read_error("Invalid ELF section size or offset")/.map(Slice::bytes).read_error("Invalid ELF section size or offset")/' "$out/row_data.rs"
for fragment in section_zero program_count section_count name_index section_table section_strings_index row_data; do
  state < "$out/$fragment.rs" > "$out/$fragment.tmp"
  mv "$out/$fragment.tmp" "$out/$fragment.rs"
done
reader=read/util.rs
{ echo '{'; sed -n '311,317p' "$reader" |
    sed '/data: StringTableData::Lazy {/d; /^            },$/d; s/SkipDebugList(\(.*\))/\1/'; echo '}'; } > "$out/string_table_lazy.rs"
{ echo '{'; sed -n '325,326p' "$reader" | sed 's/data\.read_bytes_at_until(/read_slice_until(data, /'; echo '}'; } > "$out/lazy_name.rs"
reader=read/read_ref.rs
{ echo '{'; sed -n '70,72p' "$reader" | sed 's/self\.read_bytes_at(\*offset, size)/self.0.read_bytes_at(*offset, size, state)/'; echo '}'; } > "$out/typed_read_bytes.rs"
{ echo '{'; sed -n '98p' "$reader" | sed 's/\.read(\&mut offset)/.read(\&mut offset, state)/'; echo '}'; } > "$out/typed_read_at.rs"
{ echo '{'; sed -n '123p' "$reader" | sed 's/\.read_slice(\&mut offset, count)/.read_slice(\&mut offset, count, state)/'; echo '}'; } > "$out/typed_read_slice_at.rs"
# Specialize the ReadRef wire widths and delegate to the POD guards below.
typed() {
  {
    echo '{'
    sed -n "$1" "$reader" | sed \
      -e 's/mem::size_of::<T>()/WIDTH/g' \
      -e 's/\.ok_or(())/.ok_or(Error::Malformed)/;s/map_err(|_| ())/map_err(|_| Error::Malformed)/' \
      -e 's/\.read_bytes(offset, size)/.read_bytes(offset, size, state)/' \
      -e 's/from_bytes(bytes)/Self::cast_one(bytes)/; s/slice_from_bytes(bytes, count)/Self::cast_slice(bytes, count)/'
    echo '}'
  } > "$out/$2.rs"
}
typed '86,89p' typed_read
typed '107,114p' typed_read_slice
reader=pod.rs
# Keep the size, checked multiplication, tail lookup and alignment guards.
# The source slice supplies the raw base. Interpret &* and from_raw_parts
# with the same typed prefix constructor and a modeled thin-pointer cast.
pod() {
  {
    echo '{'
    echo 'let data = source.bytes();'
    sed -n "$1" "$reader" | sed \
      -e 's/mem::size_of::<T>()/WIDTH/g; s/mem::align_of::<T>()/ALIGN/g' \
      -e 's/let ptr = data.as_ptr();/let ptr = V::thin(source);/' \
      -e 's/unsafe { \&\*ptr.cast() }/borrow_prefix::<V,WIDTH,ALIGN>(source, ptr as *const [u8; WIDTH], 1)/' \
      -e 's/unsafe { slice::from_raw_parts(ptr.cast(), count) }/borrow_prefix::<V,WIDTH,ALIGN>(source, ptr as *const [u8; WIDTH], count)/'
    echo '}'
  } > "$out/$2.rs"
}
pod '34,44p' pod_single
pod '77,87p' pod_slice
reader=endian.rs
block '218p' little_endian
block '223p' little_endian_is_big
# Each Wrap specialization preserves the inner scalar on projection.
test "$(sed -n '35p;46p' constants.rs | tr -d '[:space:]')" = 'Self(inner)inner'
{
  echo 'verus! { impl LittleEndian {'
  for pair in 16:41,45p 32:51,55p 64:61,65p; do
    width=${pair%:*}
    params="(self, n: [u8; $((width / 8))]) -> (r: u$width)"
    law="ensures r == vstd::bytes::spec_u${width}_from_le_bytes(n@), {"
    echo "fn read_u$width$params $law"
    # The unselected primitive must remain unreachable on LittleEndian.
    sed -n "${pair#*:}" "$reader" |
      sed 's/u'"$width"'::from_be_bytes(n)/{ proof { assert(false); } 0 }/'
    echo '}'
    echo "pub(super) fn get_u$width$params $law"
    sed -n '/pub fn get(self, e: E) -> T {/{ n; /e\.read_u'"$width"'(/p; }' "$reader" |
      sed 's/T::from_inner(\(.*\))/\1/; s/e\./self./; s/self\.0/n/'
    echo '}'
  done
  echo '} }'
} > "$out/scalars.rs"
