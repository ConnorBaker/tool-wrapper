reader=${VENDOR}/object-0.41.0/src/read/archive.rs
echo "08d1a86570bc6a8a3c18b578ce39c096b6e5a2e1116911814aa4e4014aa9584a  $reader" | sha256sum --check --strict
mkdir -p "$out"
block() { { echo '{'; sed -n "$1" "$reader"; echo '}'; } > "$out/$2.rs"; }
(cd "$VENDOR/object-0.41.0/src" && sha256sum --check --strict) <<'EOF'
3b54fde7851f3bc39a17866d3ef7230bb7591d465cdf1c2d63019ece8e8ca983  archive.rs
051704ef1f34f6dd31616289053f936e454a2ca7a4322a0e82b870bafb8efcdf  ebcdic.rs
EOF
{
  echo '{'
  sed -n '87,105p' "$reader" | sed 's/archive:://g;s/Self::parse_aixbig(data)/outside_thin()/;s/Self::parse_zos(data)/outside_thin()/'
  echo 'Ok((len,tail,thin)) }'
} > "$out/prefix.rs"
block '123,127p' probe
block '145,213p' admission
block '352,356p' lookup
block '492,495p' inline
block '498,522p' member_storage
{
  echo '{'
  sed -n '465,467p' "$reader" |
    sed 's/let header = data/data/;s/read::<archive::Header>(offset)/read_header(at)/;s/read_error("Invalid archive member header")?;/read_error("Invalid archive member header")/'
  echo '}'
} > "$out/header_member.rs"
block '739,743p' data
sed -n '998,1014p' "$reader" > "$out/decimal.rs"
# Specialize Option::or_else at the two original searches. Both
# branches still use the checked memchr implementation.
slash=$(sed -n '492s/^ *let name_len = //p' "$reader")
space=$(sed -n '493s/^ *.or_else(|| \(.*\))$/\1/p' "$reader")
{
  echo '{'
  sed -n '468,491p' "$reader"
  sed -n '1650,1653p' ${RUST_SOURCE}/core/src/option.rs |
    awk -v s="$slash" -v f="$space" '
      /match self/ { print "let name_len = match " s " {"; next }
      /None =>/ { print "None => " f ","; next }
      { print }'
  sed -n '494,496p' "$reader"
  echo 'Ok(Decoded {name,header_file_size,file_offset,file_size}) }'
} > "$out/fields.rs"
# Supply Rust's digit conversion and the invariant of the object loop.
{
  echo '{'
  sed -n '407,427p' ${RUST_SOURCE}/core/src/char/methods.rs |
    sed 's/\bself\b/c/g;s/const TO_UPPERCASE_MASK/let upper_mask/;s/TO_UPPERCASE_MASK/upper_mask/g'
  echo '}'
} > "$out/to_digit.rs"
{
  echo '{'
  sed -n '999,1013p' "$reader" | sed \
    -e "s/if let \[b' ', \.\.\] = digits/if !digits.is_empty() \&\& digits[0] == b' '/" \
    -e 's/(c as char).to_digit(radix)/to_digit(c as char,radix)/' \
    -e '/^    for /i\    #[verus_spec(iter => invariant prefix(digits@,iter.index(),result),)]' \
    -e '/let x = to_digit/i\    proof! { decimal::prefix_value(digits@,iter.index()+1,bytes::position(digits@,32)); }'
  echo '}'
} > "$out/digits.rs"
block '1052,1064p' sysv_full
block '1076,1083p' bsd_name
sed -n '1051,1065p' "$reader" > "$out/extended_name.rs"
reader=${VENDOR}/object-0.41.0/src/read/read_ref.rs
echo "a184ec6e27b724e4ad7f93ca8a174efce2057f6878c9f664f19882a2c458ed02  $reader" | sha256sum --check --strict
block '70,72p' advance
{
  echo '{'
  sed -n '86,89p' "$reader" |
    sed 's/mem::size_of::<T>()/crate::header::LENGTH/;s/from_bytes(bytes)/header_from_bytes(bytes, 0)/'
  echo '}'
} > "$out/header_read_ref.rs"
reader=${VENDOR}/object-0.41.0/src/pod.rs
echo "824c596f33ba4c19c2bba92d5de48a72748e32143e22e963a831541a7a4c6e42  $reader" | sha256sum --check --strict
{
  echo '{'
  sed -n '34,44p' "$reader" |
    sed 's/mem::size_of::<T>()/crate::header::LENGTH/;s/data.as_ptr()/address/;s/mem::align_of::<T>()/1/;s/let val = unsafe { \&\*ptr.cast() };/let val = data.get(..size).ok_or(())?;/'
  echo '}'
} > "$out/header_pod.rs"
