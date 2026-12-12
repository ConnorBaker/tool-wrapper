{
  runCommand,
  rustPlatform,
  vendor,
}:
runCommand "tool-wrapper-archive-metadata-source" { } ''
  src=${../src/artifact.rs}
  object=${vendor}/object-0.41.0/src/archive.rs
  rust=${rustPlatform.rustLibSrc}
  # The Unix errno decoder has no InvalidData case. The artifact read
  # extractor checks the local range error, which uses ErrorKind::Other.
  echo "4ac04298541758028422e9460960618d460d7ea1b9d627a34d7e224809ed452d  $rust/std/src/sys/io/error/unix.rs" | sha256sum --check --strict
  grep -Fxq '            ErrorData::Os(code) => decode_error_kind(code),' "$rust/core/src/io/error.rs"
  echo "3b54fde7851f3bc39a17866d3ef7230bb7591d465cdf1c2d63019ece8e8ca983  $object" | sha256sum --check --strict
  mkdir -p "$out"
  sed -n '10p;18p' "$object" |
    awk '
      {
        if ($0 !~ / = \*b"[!<>a-z]+\\n";$/) exit 1
        split($0, fields, sprintf("%c", 34))
        sub(/\*b$/, "", fields[1])
        printf "%s[", fields[1]
        for (i = 1; i <= length(fields[2])-2; i++)
          printf "b%c%s%c,", 39, substr(fields[2], i, 1), 39
        print "10];"
      }' > "$out/constants.rs"
  body() {
    awk -v symbol="$1" -v indent="$2" '
      index($0, symbol) == 1 { print "{"; found = 1; next }
      found { print; if ($0 == indent "}") { closed = 1; exit } }
      END { if (!closed) exit 1 }
    ' "$src"
  }
  # The outer declaration is at column zero. Keep the actual mode check and
  # normalize call. The offset-width const assertion is a compile-time check.
  body 'pub fn normalize_archive_metadata(' "" |
    sed -z 's/\n    const {\n        assert!(header::DATE + METADATA\.len() == header::MODE);\n    };\n/\n/; t; q 1' |
    sed 's/object::archive:://g' |
    awk '
      /const METADATA:/ {
        if ($0 !~ / = b"[[:alnum:] ]+";$/) exit 1
        split($0, fields, sprintf("%c", 34))
        sub(/b$/, "", fields[1])
        printf "%s&[", fields[1]
        for (i = 1; i <= length(fields[2]); i++)
          printf "b%c%s%c,", 39, substr(fields[2], i, 1), 39
        print "];"
        print "    proof! { assert_seqs_equal!(METADATA@ == zeros()); }"
        next
      }
      { print }
    ' > "$out/public.rs"

  body '    fn magic(' '    ' > "$out/magic.rs"
  body '    fn read_header(&mut self, offset: u64)' '    ' |
    sed -e 's/error.kind() == io::ErrorKind::InvalidData/self.invalid_data(\&error)/' \
      -e 's/map_err(|error| {/map_err(verus_exec_expr!(|error:ArchiveError<A>| -> (r:ArchiveError<A>) ensures r == error, {/' \
      -e 's/^        })?;/        }))?;/' > "$out/header.rs"
  body '    fn reserve(&mut self, offsets: &mut Vec<u64>)' '    ' |
    sed -e 's/offsets.try_reserve(/self.allocation.try_reserve(offsets, /' \
      -e 's/map_err(io::Error::other)/map_err(reservation_error)/' > "$out/reserve.rs"
  body '    fn write(&mut self, offset: u64, value: &[u8])' '    ' |
    sed -e 's/Artifact::write(self, /self.output.write(/' \
      -e 's/\(self.output.write(.*)\)$/\1.map_err(native_error)/' > "$out/write.rs"
  body '    fn malformed(&self)' '    ' |
    sed 's/io::Error::other("the output is a malformed ar archive")/Error::Malformed/' > "$out/malformed.rs"
''
