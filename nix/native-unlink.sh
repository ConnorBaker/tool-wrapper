# Source selection for the returning Linux Unix-stdlib unlink operations.
set -euo pipefail
gnu=$1
musl=$2
rust=$3
vendor=$4
out=$5
cd "$TMPDIR"
tar -xf "$gnu" --strip-components=1 \
  glibc-2.44/sysdeps/unix/sysv/linux/{unlink.c,syscalls.list,x86_64/sysdep.h,aarch64/sysdep.h} \
  glibc-2.44/sysdeps/unix/{make-syscalls.sh,syscall-template.S}
sha256sum --check --strict <<'HASHES'
3680932674a246664df9cdcba7ee5d814bcee441c0299f0cadf0c7b00a5929fb  sysdeps/unix/sysv/linux/unlink.c
03f686b820b2bff6b4e19ca0463267148ab2e49386ea58abca6dc7fcd0725660  sysdeps/unix/sysv/linux/syscalls.list
5bf8c9eb6fcccad5ffa16409b95689d613b954c3beecb271392bb62c6a3a9250  sysdeps/unix/make-syscalls.sh
93d2c8438888861ecbf31a8038fc6ef475f91ceec505ec038a15702d15f9e85c  sysdeps/unix/syscall-template.S
aaef8552a67a3ddec15707ec70cb74197c6b25bb34f319756b74e9a090d64d79  sysdeps/unix/sysv/linux/x86_64/sysdep.h
707c3d64c74fd30c0d74c6c7e9109a683b46573241ccd3999cd0423b0f24577b  sysdeps/unix/sysv/linux/aarch64/sysdep.h
HASHES
(cd "$musl" && sha256sum --check --strict) <<'HASHES'
0b8cee9833681811c2be980624f2a9e5bd8be6ee7884853acf36771b63ca6927  src/unistd/unlink.c
51b70eebf9a719208ad9a45523bf02969df9dafdecf49fbe2f7987a337821464  src/unistd/unlinkat.c
HASHES
(cd "$rust" && sha256sum --check --strict) <<'HASHES'
9d6d8134748d4fa301339478ed6fdeb5fa6f555d4c39a83d66aefbdf744f4054  fs.rs
beea876a1583b502268458d5ed9f967d6380f38845c4b316f38cbd07c53bfe0d  sys/fs/mod.rs
61f4ef3a4b679a38182e76634f96e551ef0b21b06c5695f36187f557d1efc232  sys/fs/unix.rs
6c706c9a79d6a6ca3870a605800d7a74ba98cf41764c12cd4538a37812bba6aa  sys/pal/unix/mod.rs
6f8b59e7841fcd20e24809e2f182b7120e4c2edff2917877e6de2a5cf5436a73  sys/helpers/small_c_string.rs
HASHES

abi="$vendor/linux-raw-sys-0.12.1/src"
number() {
  sed -n -E "s/^pub const $1: u32 = ([0-9]+);$/\1u32/p" "$abi/$2/general.rs"
}
number __NR_unlinkat aarch64 > "$out/arm-unlinkat.rs"
number __NR_unlinkat x86_64 > "$out/x86-unlinkat.rs"
x86_unlink=$(number __NR_unlink x86_64)
test -n "$x86_unlink"
test -z "$(number __NR_unlink aarch64)"
arm_unlinkat=$(cat "$out/arm-unlinkat.rs")
cwd=$(sed -n 's/^pub const AT_FDCWD: i32 = \(-[0-9]*\);$/\1/p' "$abi/aarch64/general.rs")
test -n "$cwd"

gnu_unlink=sysdeps/unix/sysv/linux/unlink.c
grep -Fxq '#ifdef __NR_unlink' "$gnu_unlink"
grep -Fxq '#ifdef SYS_unlink' "$musl/src/unistd/unlink.c"
sed -n "28s/return INLINE_SYSCALL_CALL (unlink, name);/io.unlink_syscall($x86_unlink,path,None)/p" \
  "$gnu_unlink" > "$out/gnu-unlink-x86.rs"
sed -nE "30s/return INLINE_SYSCALL_CALL \(unlinkat, AT_FDCWD, name, ([0-9]+)\);/io.unlink_syscall($arm_unlinkat,path,Some(($cwd,\1)))/p" \
  "$gnu_unlink" > "$out/gnu-unlink-arm.rs"
sed -n "8s/return syscall(SYS_unlink, path);/io.unlink_syscall($x86_unlink,path,None)/p" \
  "$musl/src/unistd/unlink.c" > "$out/musl-unlink-x86.rs"
sed -nE "10s/return syscall\(SYS_unlinkat, AT_FDCWD, path, ([0-9]+)\);/io.unlink_syscall($arm_unlinkat,path,Some(($cwd,\1)))/p" \
  "$musl/src/unistd/unlink.c" > "$out/musl-unlink-arm.rs"
# GNU's Linux syscalls list generates a normal errno-setting three-argument
# stub on both ABIs. Its arguments remain in their incoming ABI positions.
awk '($1=="unlinkat" && $3=="unlinkat" && $4=="i:isi" && $5=="unlinkat"){ print "io.unlink_syscall(number,path,Some((base,flags)))" }' \
  sysdeps/unix/sysv/linux/syscalls.list > "$out/gnu-unlinkat.rs"
sed -n '6s/return syscall(SYS_unlinkat, fd, path, flag);/io.unlink_syscall(number,path,Some((base,flags)))/p' \
  "$musl/src/unistd/unlinkat.c" > "$out/musl-unlinkat.rs"

# The directory walker and public remove_file select the same primitive.
test "$(sed -n '2764p' "$rust/fs.rs")" = '    fs_imp::remove_file(path.as_ref())'
grep -Fq 'run_path_with_cstr as with_native_path' "$rust/sys/fs/mod.rs"
grep -Fq 'run_with_cstr(path.as_os_str().as_encoded_bytes(), f)' "$rust/sys/helpers/small_c_string.rs"
grep -Fq 'buf_ptr.add(bytes.len()).write(0);' "$rust/sys/helpers/small_c_string.rs"
grep -Fq 'match CString::new(bytes)' "$rust/sys/helpers/small_c_string.rs"
grep -Fxq '    cvt(unsafe { libc::unlink(p.as_ptr()) }).map(|_| ())' "$rust/sys/fs/unix.rs"
grep -Fq 'super::unlink(p)' "$rust/sys/fs/unix.rs"
grep -Fq 'cvt(unsafe { unlinkat(parent_fd, path.as_ptr(), 0) }).map(drop)' "$rust/sys/fs/unix.rs"
grep -Fq 'cvt(unsafe { unlinkat(fd, child.name.as_ptr(), 0) })?' "$rust/sys/fs/unix.rs"
grep -Fq 'unlinkat(parent_fd.unwrap_or(libc::AT_FDCWD), path.as_ptr(), libc::AT_REMOVEDIR)' "$rust/sys/fs/unix.rs"
sed -n '72s/with_native_path(path, \&imp::unlink)/native_path(io,target,path)/p' \
  "$rust/sys/fs/mod.rs" > "$out/std-remove-file.rs"
sed -n '240s/t.is_minus_one()/value == -1/;240s/io::Error::last_os_error()/errno/;240s/Ok(t)/Ok(())/;240p' \
  "$rust/sys/pal/unix/mod.rs" > "$out/std-cvt.rs"
for file in "$out"/*.rs; do test -s "$file"; done
