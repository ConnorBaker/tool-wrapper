{
  runCommand,
  rustLibSrc,
  vendor,
}:
runCommand "native-artifact-mutation" { } ''
    mkdir -p "$out"
    source=${../src/artifact.rs}
    std=${rustLibSrc}/std/src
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
      awk -v start="$1" -v indent="$([[ $1 == '    '* ]] && echo 1 || echo 0)" 'index($0,start)==1 { found=1 } found { print } found && (indent ? /^    }/ : /^}/) { closed=1; exit } END { if (!closed) exit 1 }' "''${2:-$source}"
    }
    emit() {
      { echo '{'; fragment "$1" "''${4:-$source}" | sed '1d;$d' | sed "$2"; echo '}'; } > "$out/$3.rs"
    }
    # Admission and publication substitute these dispatch calls with the
    # modeled flag read and callback. Keep the original operands and return.
    check_adapter() {
      fragment "    fn $2(" "$TMPDIR/$1" | sed '/^ *\/\//d' > "$TMPDIR/adapter"
      cmp -s "$TMPDIR/adapter" - || { echo "unexpected artifact adapter: $2" >&2; exit 1; }
    }
    fragment 'impl admission::Inspection<File, io::Error> for FileInspection {' > "$TMPDIR/inspection"
    check_adapter inspection appends <<'RS'
      fn appends(&mut self, file: &File) -> io::Result<bool> {
          appends(file)
      }
  RS
    fragment 'impl<C: FnOnce(&File, u64) -> R, R> admission::Editing<File, io::Error, C, R> for FileInspection {' > "$TMPDIR/editing"
    check_adapter editing invoke <<'RS'
      fn invoke(&mut self, file: &File, size: u64, editor: C) -> R {
          editor(file, size)
      }
  RS

    emit '    pub fn file(file:' 's/admission::admit(\&mut FileInspection/inspect(inspection/;s/FileArtifact { file, size }/FileArtifact { file: Backing { kernel: inspection.native, allocator: allocator.take().unwrap(), operations: Ghost(Seq::empty()) }, size }/' file
    sed -i '1s/{/verus_exec_expr!({/; $s/}/})/' "$out/file.rs"
    emit '    fn metadata(&mut self, file:' 's/fstat(file)?/stat?/;s/metadata.st_size as u64/#[verifier::truncate] (metadata.st_size as u64)/' metadata "$TMPDIR/inspection"
    emit 'fn appends(file:' 's/fcntl_getfl(file)/kernel.fcntl_getfl(fd, F_GETFL)/;s/flags.contains/OFlags(flags).contains/;s/error.into()/error/' appends
    emit 'fn positioned(file:' 's/Ok(file)/Ok(())/' positioned
    emit '    fn check_edit_mode(' 's/positioned(open.file)/positioned(\&mut open.file.kernel)/' check_edit_mode
    emit '    fn read_exact_at(' 's/open.file.read_exact_at(into, offset)/open.file.read_into(into, offset)/' read_exact
    emit '    pub fn write(' 's/positioned(open.file)?.write_all_at(bytes, \(.*\))/open.file.write_positioned(\1, bytes)/' write

    # Whole-artifact dispatch and Backing methods, keeping only the modeled
    # receiver changes and passing the erased callback receipt.
    {
      echo '{'
      fragment '    pub fn rewrite(' | awk 'inside {print} /[{]$/ {inside=1}' | \
        sed '$d; /rewrite::/s/, edit)/, edit, actual)/'
      echo '}'
    } > "$out/rewrite.rs"
    sed -i '1s/{/verus_exec_expr!({/; $s/}/})/' "$out/rewrite.rs"
    awk '/^impl rewrite::Backing for &File \{/,/^}/' "$source" > "$TMPDIR/backing"
    emit '    fn snapshot(' 's/read_file(self, 0, size)/self.read_file(0, size)/' backup_read "$TMPDIR/backing"
    emit '    fn resize(' 's/positioned(self)?.set_len(\(.*\))/{ positioned(\&mut self.kernel)?; self.set_len(\1) }/' backup_resize "$TMPDIR/backing"
    emit '    fn write(' 's/positioned(self)?.write_all_at(bytes, \(.*\))/self.write_positioned(\1, bytes)/' backup_write "$TMPDIR/backing"

    # Keep the libc off64_t conversion before the EINTR loop. The leaf
    # function models the ftruncate return and its errno at this descriptor.
    grep -Fxq '        self.inner.truncate(size)' "$std/fs.rs"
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

    # These adapter leaves project the exact standard errors.
    cd "$TMPDIR"
    fragment 'fn admission_error(' > admission-error
    fragment '    fn wrong_length()' > length-error
    sha256sum --check --strict <<'CHECKED'
  0f8646342276962d1e29e557a5f1bba0ce080bcf1c88e93811b25a03e09a0f27  admission-error
  7b6fd537a04551b1dcfc9dc312a0e8107d33724726182645f0f5f1b0358043a8  length-error
  CHECKED
''
