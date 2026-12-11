set -euo pipefail

gnu=$1
musl=$2
rust_libc=$3
out=$4

# Check the Linux LP64 declaration widths before laying out the fields.
for arch in aarch64 x86_64; do
  grep -Fxq '#define _Int64 long' "$musl/arch/$arch/bits/alltypes.h.in"
done
grep -Fxq 'TYPEDEF _Int64 off_t;' "$musl/include/alltypes.h.in"
grep -Fxq 'TYPEDEF unsigned _Int64 ino_t;' "$musl/include/alltypes.h.in"
grep -Fxq 'pub type ino64_t = u64;' "$rust_libc/linux/mod.rs"
grep -Fxq 'pub type off64_t = i64;' "$rust_libc/linux/mod.rs"
grep -Fxq 'pub type ino_t = u64;' "$rust_libc/linux/musl/mod.rs"
grep -Fxq 'pub type off_t = i64;' "$rust_libc/linux/musl/mod.rs"

layout() {
  awk '
    /d_(ino|off|reclen|type|name)/ {
      field = $0
      sub(/^[[:space:]]*/, "", field)
      if (field ~ /^(__ino64_t |__off64_t |ino_t |off_t |pub d_ino: crate::ino64_t,|pub d_off: crate::off64_t,)/) n = 8
      else if (field ~ /^(unsigned short |pub d_reclen: c_ushort,)/) n = 2
      else if (field ~ /^(unsigned char |pub d_type: c_uchar,|char d_name\[256\]|pub d_name: \[c_char; 256\],)/) n = 1
      else exit 1
      match(field, /d_(ino|off|reclen|type|name)/)
      name = substr(field, RSTART, RLENGTH)
      if (name in fields) exit 1
      offset += (n - offset % n) % n
      fields[name] = offset
      offset += n
    }
    END {
      if (length(fields) != 5) exit 1
      printf "(%d,%d,%d,%d,%d)\n", fields["d_ino"], fields["d_off"], fields["d_reclen"], fields["d_type"], fields["d_name"]
    }
  '
}

sed -n '/^struct dirent64$/,/^  };/p' "$gnu" | layout > "$out/readdir-gnu-layout.rs"
sed -n '/^struct dirent {$/,/^};/p' "$musl/arch/generic/bits/dirent.h" | layout > "$out/readdir-musl-layout.rs"
sed -n '/pub struct dirent64 {$/,/^    }$/p' "$rust_libc/linux_l4re_shared.rs" | layout > "$out/readdir-rust-layout.rs"
cmp "$out/readdir-gnu-layout.rs" "$out/readdir-rust-layout.rs"
cmp "$out/readdir-musl-layout.rs" "$out/readdir-rust-layout.rs"
