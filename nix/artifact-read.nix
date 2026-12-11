{ runCommand, vendor }:
runCommand "native-artifact-read" { } ''
    mkdir -p "$out"
    source=${../src/artifact.rs}
    emit() {
      {
        echo '{'
        awk -v start="$1" -v end="$2" 'index($0, start) == 1 { active = 1; next }
          active && index($0, end) == 1 { exit } active { print }' "$source" | sed "$3"
        echo '}'
      } > "$out/$4.rs"
    }
    emit '    pub const fn size(' '    }' "" size
    emit '    pub fn read(' '    }' \
      's/reserve_bytes(selected.len())/exact::reserve_bytes(allocator, selected.len()).map_err(transfer)/;s/read_file(open.file, offset, count)/exact::read_file(\&mut open.file, allocator, offset, count).map_err(transfer)/' read
    emit '    fn read_exact_at(' '    }' \
      's/open.file.read_exact_at(into, offset)/exact::exact(\&mut open.file, into, offset).map_err(transfer)/' exact
    emit 'pub fn is_elf(' '}' 's/object::elf::ELFMAG/ELFMAG/g' magic

    awk '/^fn outside\(/,/^}/' "$source" > outside
    cmp outside - <<'CHECKED'
  fn outside() -> io::Error {
      io::Error::other("byte range exceeds the artifact")
  }
  CHECKED
    grep '^pub const ELFMAG: ' "${vendor}/object-0.41.0/src/elf.rs" > "$out/constant.rs"
''
