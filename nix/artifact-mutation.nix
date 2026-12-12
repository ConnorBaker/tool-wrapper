{
  runCommand,
  rustPlatform,
  vendor,
}:
runCommand "native-artifact-mutation" { } ''
    mkdir -p "$out"
    source=${../src/artifact.rs}
    std=${rustPlatform.rustLibSrc}/std/src
    rustix=${vendor}/rustix-1.1.6/src

    # The two supported Linux targets take the LP64 status and flag paths.
    grep -Fxq '    backend::fs::syscalls::fstat(fd.as_fd())' "$rustix/fs/fd.rs"
    grep -Fxq '    backend::fs::syscalls::fcntl_getfl(fd.as_fd())' "$rustix/fs/fcntl.rs"
    grep -Fq 'ret(syscall!(__NR_fstat, fd, &mut result))?' "$rustix/backend/linux_raw/fs/syscalls.rs"
    grep -Fq 'ret(c::fstat(borrowed_fd(fd), stat.as_mut_ptr().cast()))?' "$rustix/backend/libc/fs/syscalls.rs"
    grep -Fq 'ret_c_uint(syscall_readonly!(__NR_fcntl, fd, c_uint(F_GETFL))).map(OFlags::from_bits_retain)' \
      "$rustix/backend/linux_raw/fs/syscalls.rs"
    grep -Fq 'ret_c_int(c::fcntl(borrowed_fd(fd), c::F_GETFL))?' "$rustix/backend/libc/fs/syscalls.rs"

    grep -Fq 'Self::from_raw_os_error(err.raw_os_error() as _)' "$rustix/io/errno.rs"
    grep -Fq 'const APPEND = linux_raw_sys::general::O_APPEND;' "$rustix/backend/linux_raw/fs/types.rs"
    grep -Fq 'const APPEND = bitcast!(c::O_APPEND);' "$rustix/backend/libc/fs/types.rs"
    for arch in aarch64 x86_64; do
      abi=${vendor}/linux-raw-sys-0.12.1/src/"$arch"/general.rs
      grep -Fxq 'pub const F_GETFL: u32 = 3;' "$abi"
      grep -Fxq 'pub const O_APPEND: u32 = 1024;' "$abi"
      grep -Fxq 'pub const S_IFMT: u32 = 61440;' "$abi"
      grep -Fxq 'pub const S_IFREG: u32 = 32768;' "$abi"
    done
    {
      echo '{'
      sed -n '363p' "$rustix/backend/linux_raw/fs/types.rs" | sed 's/linux_raw_sys::general::S_IFMT/KIND/'
      sed -n '364p' "$rustix/backend/linux_raw/fs/types.rs" | sed 's/linux_raw_sys::general::S_IFREG/REGULAR/'
      echo '_ => Self::Other } }'
    } > "$out/file_type.rs"
    grep -Fq 'match (st_mode as c::mode_t) & c::S_IFMT {' "$rustix/backend/libc/fs/types.rs"
    grep -Fq 'c::S_IFREG => Self::RegularFile,' "$rustix/backend/libc/fs/types.rs"

    fragment() {
      awk -v start="$1" -v indent="$([[ $1 == '    '* ]] && echo 1 || echo 0)" 'index($0,start)==1 { found=1 } found { print } found && (indent ? /^    }/ : /^}/) { exit }' "$source"
    }
    emit() {
      { echo '{'; fragment "$1" | sed '1d;$d' | sed "$2"; echo '}'; } > "$out/$3.rs"
    }
    emit '    pub fn file(file:' 's/admission::admit(\&mut FileInspection/inspect(inspection/;s/FileArtifact { file, size }/FileArtifact { file: Backing { kernel: inspection.native, allocator, operations: Ghost(Seq::empty()) }, size }/' file
    sed -i '1s/{/verus_exec_expr!({/; $s/}/})/' "$out/file.rs"
    emit '    fn metadata(&mut self, file:' 's/fstat(file)?/stat?/;s/metadata.st_size as u64/#[verifier::truncate] (metadata.st_size as u64)/' metadata
    emit 'fn appends(file:' 's/fcntl_getfl(file)/kernel.fcntl_getfl(fd, F_GETFL)/;s/flags.contains/OFlags(flags).contains/;s/error.into()/error/' appends
    emit 'fn positioned(file:' 's/Ok(file)/Ok(())/' positioned
    emit '    fn check_edit_mode(' 's/positioned(open.file)/positioned(\&mut open.file.kernel)/' check_edit_mode
    {
      echo '{'
      echo 'let Self::File(open) = self else { return Err(outside()) };'
      fragment '    pub fn read(' | sed -n '/Self::File(open) => {/,/^            }/p' |
        sed '1d;$d; s/read_file(open.file, \(.*\))/open.file.read_file(\1)/'
      echo '}'
    } > "$out/read_file_arm.rs"
    emit '    fn read_exact_at(' 's/open.file.read_exact_at(into, offset)/open.file.read_into(into, offset)/' read_exact
    emit '    pub fn write(' 's/positioned(open.file)?.write_all_at(bytes, \(.*\))/open.file.write_positioned(\1, bytes)/' write

    # Whole-artifact dispatch and Backing methods, keeping only the modeled
    # type and receiver changes.
    {
      echo '{'
      awk '/^    pub fn rewrite\(/,/^    }/' "$source" | sed '1,4d;$d' | sed \
        's/Self::File(open) => rewrite::file(\&mut open.file, \&mut open.size, edit)/Self::File(open) => { open.file.operations = Ghost(Seq::empty()); rewrite::file(\&mut open.file, \&mut open.size, edit) }/'
      echo '}'
    } > "$out/rewrite.rs"
    sed -i '1s/{/verus_exec_expr!({/; $s/}/})/' "$out/rewrite.rs"
    awk '/^impl rewrite::Backing for &File \{/,/^}/' "$source" > "$TMPDIR/backing"
    body() {
      { echo '{'; sed -n "$1" "$TMPDIR/backing" | sed "$2"; echo '}'; } > "$out/$3.rs"
    }
    body '5p' 's/read_file(self, 0, size)/self.read_file(0, size)/' backup_read
    body '9p' 's/positioned(self)?.set_len(\(.*\))/{ positioned(\&mut self.kernel)?; self.set_len(\1) }/' backup_resize
    body '13p' 's/positioned(self)?.write_all_at(bytes, \(.*\))/self.write_positioned(\1, bytes)/' backup_write

    # Keep the libc off64_t conversion before the EINTR loop. The leaf
    # function models the ftruncate return and its errno at this descriptor.
    grep -Fxq '        self.inner.truncate(size)' "$std/fs.rs"
    sha256sum --check --strict <<SUMS
    61f4ef3a4b679a38182e76634f96e551ef0b21b06c5695f36187f557d1efc232  $std/sys/fs/unix.rs
    6c706c9a79d6a6ca3870a605800d7a74ba98cf41764c12cd4538a37812bba6aa  $std/sys/pal/unix/mod.rs
  SUMS
    sed -n '1465p' "$std/sys/fs/unix.rs" | sed \
      -e 's/|e| io::Error::new(io::ErrorKind::InvalidInput, e)/size_error/' -e 's/;$//' > "$out/size.rs"
    {
      echo '{'
      sed -n '250,253p' "$std/sys/pal/unix/mod.rs" | sed \
        -e 's/cvt(f())/kernel.ftruncate64(fd, size)/' -e 's/e.is_interrupted()/interrupted(e)/' \
        -e 's/other => return other/other => return other/'
      echo '}'
    } > "$out/truncate_step.rs"
    grep -Fxq '        cvt_r(|| unsafe { ftruncate64(self.as_raw_fd(), size) }).map(drop)' "$std/sys/fs/unix.rs"

    # These adapter leaves project the exact standard error or the callback.
    cd "$TMPDIR"
    fragment 'fn admission_error(' > admission-error
    fragment '    fn edit(self, snapshot:' > editor-call
    fragment '    fn wrong_length()' > length-error
    sha256sum --check --strict <<'CHECKED'
  0f8646342276962d1e29e557a5f1bba0ce080bcf1c88e93811b25a03e09a0f27  admission-error
  ae74cb6504d3e8cc3a573d88aecc3f6025c93bcd1547c71fdf9627ec8956efce  editor-call
  7b6fd537a04551b1dcfc9dc312a0e8107d33724726182645f0f5f1b0358043a8  length-error
  CHECKED
''
