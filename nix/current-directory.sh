# Pin the nonnull, positive-capacity getcwd paths used by Rust.
set -euo pipefail
gnu=$1
musl=$2
vendor=$3
xz=$4
out=$5
cd "$TMPDIR"
tar --use-compress-program="$xz" -xf "$gnu" --strip-components=1 \
  glibc-2.44/sysdeps/unix/sysv/linux/getcwd.c glibc-2.44/sysdeps/posix/getcwd.c \
  glibc-2.44/sysdeps/unix/sysv/linux/sysdep.h
sha256sum --check --strict <<'HASHES'
481edea69f34d3b4551ae42cb11a19a138d3184e45c56a5dfd9a53cfb7c4bb7e  sysdeps/posix/getcwd.c
f9c80606cd9fabbec3ab29ebb872c5a0aa5717d4dcdd482aa64dbd1f067e075c  sysdeps/unix/sysv/linux/getcwd.c
8f16f3485c532be1030c90a86770d19dcf74674d4480e2348b274b1ef3174c83  sysdeps/unix/sysv/linux/sysdep.h
HASHES
reader=sysdeps/unix/sysv/linux/getcwd.c
grep -Fxq '  retval = INLINE_SYSCALL (getcwd, 2, path, alloc_size);' "$reader"
{
  echo '{'
  sed -n '81p;94,95p;100,101p;117,118p;130p' "$reader" | sed \
    -e "s/if (retval > 0 \&\& path\[0\] == '\/')/if retval > 0 \&\& path[0] == b'\/' {/" \
    -e 's/return buf;/(Ok(remove_nul(path)),no_fallback)/' \
    -e 's/if (retval >= 0 || errno == ENAMETOOLONG)/else if retval >= 0 || error == 36/' \
    -e 's/return result;/fall_back(io,capacity)/' \
    -e 's/return NULL;/else { (Err(error),no_fallback) }/'
  echo '}'
} > "$out/cwd-gnu.rs"

# The generic walk constructs its suffix backwards within this caller
# buffer. Only that suffix is initialized before the exact final move.
bash "$6" "$gnu" "$xz" "$out"
reader=sysdeps/posix/getcwd.c
sed -n '464s/used = dir + allocated - dirp;/capacity - (capacity - suffix.len())/p' \
  "$reader" > "$out/cwd-walk-used.rs"
sed -n '465s/memmove (dir, dirp, used);/buffer.extend_from_slice(slice_subrange(\&suffix,0,used))/p' \
  "$reader" > "$out/cwd-walk-move.rs"

reader="$musl/src/unistd/getcwd.c"
printf '%s  %s\n' 7101e9ce4e6f16a313deab6196ce8f04ca70a0a060d40a7c5b79733e03c2bf23 "$reader" | sha256sum --check --strict
grep -Fq 'long ret = syscall(SYS_getcwd, buf, size);' "$reader"
{
  echo '{'
  sed -n '18,24p' "$reader" | sed \
    -e 's/if (ret < 0)/if retval < 0 {/' \
    -e '/if retval < 0 {/{n;s/return 0;/Err(error) }/;}' \
    -e "s/if (ret == 0 || buf\[0\] != '\/') {/else if retval == 0 || path[0] != b'\/' {/" \
    -e '/errno = ENOENT;/d; s/return 0;/Err(2)/' \
    -e 's/return buf == tmp ? strdup(buf) : buf;/else { Ok(remove_nul(path)) }/'
  echo '}'
} > "$out/cwd-musl.rs"
rawsys="$vendor/linux-raw-sys-0.12.1/src"
sed -n 's/^pub const __NR_getcwd: u32 = \([0-9]*\);$/\1u32/p' \
  "$rawsys/aarch64/general.rs" > "$out/cwd-arm-number.rs"
sed -n 's/^pub const __NR_getcwd: u32 = \([0-9]*\);$/\1u32/p' \
  "$rawsys/x86_64/general.rs" > "$out/cwd-x86-number.rs"
