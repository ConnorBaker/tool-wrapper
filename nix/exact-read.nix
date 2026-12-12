{ runCommand, rustPlatform }:
runCommand "rust-unix-exact-read" { } ''
  std=${rustPlatform.rustLibSrc}/std/src
  cd "$std"
  sha256sum --check --strict <<'EOF'
  038fb0ad99eb2d21744410aa3fc9a6b99a4251fe0b978433f05dc0cd7cdde055  os/unix/fs.rs
  4ac04298541758028422e9460960618d460d7ea1b9d627a34d7e224809ed452d  sys/io/error/unix.rs
  9d6d8134748d4fa301339478ed6fdeb5fa6f555d4c39a83d66aefbdf744f4054  fs.rs
  baea17171eb861778e6b00c6998a16682449c9122f403401a39e1a6d1f6cfedc  os/fd/owned.rs
  61f4ef3a4b679a38182e76634f96e551ef0b21b06c5695f36187f557d1efc232  sys/fs/unix.rs
  ec6ce2e6327e05c7d9f202ad5a333cabec2d7b3afc37611ecdb988869d0955a0  ../../core/src/io/seek.rs
  32d505184d6d5bb1475d327c10dbda2d810c0aba626c3edf9110d2783a290206  ../../core/src/io/borrowed_buf.rs
  f61c893fce373f4234a7a304ec1314984857189040431ff9a415b6a55b9fe8dc  ../../core/src/io/error.rs
  6c706c9a79d6a6ca3870a605800d7a74ba98cf41764c12cd4538a37812bba6aa  sys/pal/unix/mod.rs
  7ae90a0b33ebe207a7025ea0637ea4b9be1ac15631079bb2ef1079a9c3d0142d  sys/fd/unix.rs
  e0c798ff16cf1770ef3266d28440d93dd65402b3afe1df4e184f15af17fb1e3e  ../../alloc/src/vec/mod.rs
  cda0e96514e65a55b8ed559b02b7bc5f2dcb7854695a501ac0b03b0eeab0361c  ../../alloc/src/raw_vec/mod.rs
  907299e0830aa6b5912100ae82c02bb9deaa9dea39f6121a73342fd4b2dbd597  ../../alloc/src/vec/set_len_on_drop.rs
  f6011e23c99a46ebf8bfed5142b1d2185284889e13ac5188b9772319b8c02c3c  ../../core/src/alloc/layout.rs
  EOF
  mkdir -p "$out"
  vec=../../alloc/src/vec/mod.rs
  raw=../../alloc/src/raw_vec/mod.rs
  layout=../../core/src/alloc/layout.rs
  # Monomorphize the branches reached by a freshly constructed Vec<u8>.
  sed -n '1571p' "$vec" | sed 's/self.buf.try_reserve_exact(self.len, additional)/typed_exact(memory, bytes, additional)/' > "$out/vec_exact.rs"
  sed -n '384p' "$raw" | sed 's/unsafe { self.inner.try_reserve_exact(len, additional, T::LAYOUT) }/raw_exact(memory, bytes, additional)/' > "$out/typed_vec_exact.rs"
  sed -n '764p' "$raw" | sed 's/self.capacity(elem_layout.size())/capacity/' > "$out/capacity_test.rs"
  sed -n '97p' "$layout" | sed 's/unsafe { unchecked_sub(isize::MAX as usize + 1, alignment.as_usize()) }/(isize::MAX as usize + 1) - alignment/' > "$out/layout_max.rs"
  { echo '{'; sed -n '113,118p' "$layout" | sed 's/Layout::is_size_alignment_valid(size, alignment)/size <= max_size(alignment)/'; echo '}'; } > "$out/layout_validate.rs"
  { echo '{'; sed -n '533,538p' "$layout" | sed '/^ *\/\//d;s/self.size.checked_mul(n)/1usize.checked_mul(n)/;s/Layout::from_size_alignment(size, self.align)/sized_layout(size, 1)/'; echo '}'; } > "$out/layout_repeat.rs"
  {
    echo '{'
    sed -n '549p;559,563p' "$raw" | sed -e 's/layout_array(cap, elem_layout)/byte_layout(cap)/' \
      -e 's/^ *} else {/let memory = {/' -e 's/self.alloc.allocate(new_layout)/memory.allocate(new_layout)/' \
      -e 's/const |_| AllocError { layout: new_layout, non_exhaustive: () }.into()/allocator_error/'
    echo '}'
  } > "$out/finish_fresh.rs"
  {
    echo '{'
    sed -n '794,801p' "$raw" | sed -e 's/len.checked_add(additional).ok_or(CapacityOverflow)?/checked_count(len, additional)?/' \
      -e 's/unsafe { self.finish_grow(cap, elem_layout)? }/finish_fresh(memory, cap)?/' \
      -e 's/unsafe { self.set_ptr_and_cap(ptr, cap) }/M::attach(bytes, ptr, cap)/'
    echo '}'
  } > "$out/grow_fresh.rs"
  {
    echo '{'
    sed -n '722p;725p;727p;732p' "$raw" | sed -e 's/self.needs_to_grow(len, additional, elem_layout)/needs_to_grow(M::capacity(bytes), len, additional)/' \
      -e 's/self.grow_exact(len, additional, elem_layout)/grow_fresh(memory, bytes, len, additional)/'
    echo '}'
  } > "$out/raw_exact.rs"
  grep -Fq 'if elem_layout.size() == 0 || self.cap.as_inner() == 0' "$raw"
  grep -Fq 'self.ptr = Unique::from(ptr.cast());' "$raw"
  grep -Fq 'self.cap = unsafe { Cap::new_unchecked(cap) };' "$raw"
  # Vec::resize uses the reserved allocation, ptr::write, and SetLenOnDrop.
  sed -n '3572,3578p' "$vec" | sed -e '1i verus_exec_expr!({' -e '$a })' \
    -e 's/self.len()/bytes.len()/' -e 's/self.extend_with(new_len - len, value)/filled::<M>(bytes, new_len - len, value)/' \
    -e 's/self.truncate(new_len);/assert(new_len == 0);/' > "$out/resize_empty.rs"
  grep -Fxq '            for _ in 1..n {' "$vec"
  grep -Fxq '        self.reserve(n);' "$vec"
  grep -Fxq '        self.local_len += increment;' ../../alloc/src/vec/set_len_on_drop.rs
  grep -Fxq '        *self.len = self.local_len;' ../../alloc/src/vec/set_len_on_drop.rs
  sed -n '3725,3728p' "$vec" | sed -e '1i {' -e '$a }' \
    -e 's/ptr::write(ptr, value.clone());/M::write_spare(bytes, ptr, value);/' \
    -e 's/ptr = ptr.add(1);/ptr += 1;/' -e 's/local_len.increment_len(1);/local_len += 1;/' > "$out/extend_write.rs"
  sed -n '3731,3735p' "$vec" | sed -e '1i {' -e '$a }' \
    -e 's/ptr::write(ptr, value);/M::write_spare(bytes, ptr, value);/' \
    -e 's/local_len.increment_len(1);/local_len += 1;/' > "$out/extend_last.rs"

  # Split only at the loop boundary to attach invariants. The original body
  # keeps the mutable subslice, offset increment and both error branches.
  sed -n '121s/.*while \(.*\) {$/\1/p' os/unix/fs.rs > "$out/remaining.rs"
  {
    echo '{'
    sed -n '122,131p' os/unix/fs.rs | sed 's/self\.read_at/reader.read_at/'
    echo '}'
  } > "$out/attempt.rs"
  sed -n '133p' os/unix/fs.rs > "$out/finish.rs"
  sed -n '135p' sys/io/error/unix.rs > "$out/interrupted.rs"

  # Use the Linux ssize_t cap and the argument expression before borrowing
  # the destination. Both supported targets have a signed 64-bit off64_t.
  sed -n '85s/libc::ssize_t/i64/p' sys/fd/unix.rs > "$out/read_limit.rs"
  sed -n '197s/.*cmp::min(\(.*\)),/std::cmp::min(\1)/p' sys/fd/unix.rs > "$out/read_count.rs"
  sed -n '428s/.*cmp::min(\(.*\)),/std::cmp::min(\1)/p' sys/fd/unix.rs | cmp - "$out/read_count.rs"
  minus_one=$(sed -n '230s/.*\*self/raw/p' sys/pal/unix/mod.rs)
  {
    echo '{'
    sed -n '240p' sys/pal/unix/mod.rs | sed -e "s/t.is_minus_one()/$minus_one/" \
      -e 's/io::Error::last_os_error()/kernel.last_os_error()/' -e 's/Ok(t)/Ok(raw)/'
    echo '}'
  } > "$out/cvt.rs"
  positioned() {
    {
      echo '{'
      sed -n "$1" sys/fd/unix.rs | sed \
        -e '1s/cvt(//' -e '1s/^ */let raw = kernel./' -e 's/self.as_raw_fd()/fd/' \
        -e 's/buf.as_mut_ptr() as \*mut libc::c_void/buf/' -e 's/buf.as_ptr() as \*const libc::c_void/buf/' \
        -e 's/cmp::min(buf.len(), READ_LIMIT)/count/' -e 's/offset as off64_t/signed/' -e '$s/))*$/);/'
      echo '(include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/cvt.rs")))'
      sed -n "$2"'s/|n| n as usize/narrow/p' sys/fd/unix.rs
      echo '}'
    } > "$out/$3.rs"
  }
  positioned '194,199p' 201 pread
  positioned '425,430p' 431 pwrite

  # Project the shared cursor's initialized-prefix advance. The focus of
  # the memory contract is the exact unfilled extent passed to libc.
  sed -n '267p' ../../core/src/io/borrowed_buf.rs | grep -Fq 'get_unchecked_mut(self.buf.filled..)'
  { echo '{'; sed -n '304p' ../../core/src/io/borrowed_buf.rs | sed 's/self.buf.filled/self.used/'; echo '}'; } \
    > "$out/cursor_advance.rs"
  sed -n '487p' ../../core/src/io/error.rs | grep -Fq 'ErrorData::Os(code) => is_interrupted(code)'

  # The two stack/borrowed paths follow File, &File, Unix File, then FileDesc.
  # Seek starts at Unix File and Read at FileDesc. Both forward to
  # the same OwnedFd that is moved into std::fs::File and later dropped.
  sed -n '1755p' sys/fs/unix.rs | grep -Fxq '        self.0.as_raw_fd()'
  sed -n '706p' sys/fd/unix.rs | grep -Fxq '        self.0.as_raw_fd()'
  sed -n '166s/self.fd.as_inner()/self.owner.descriptor/p' os/fd/owned.rs > "$out/response_fd.rs"
  sed -n '1490p' fs.rs | grep -Fxq '        (&*self).read(buf)'
  sed -n '1496p' fs.rs | grep -Fxq '        (&*self).read_buf(cursor)'
  sed -n '1330p' fs.rs | grep -Fxq '        self.inner.read(buf)'
  sed -n '1351p' fs.rs | grep -Fxq '        self.inner.read_buf(cursor)'
  sed -n '1470p' sys/fs/unix.rs | grep -Fxq '        self.0.read(buf)'
  sed -n '1487p' sys/fs/unix.rs | grep -Fxq '        self.0.read_buf(cursor)'
  {
    echo 'verus_exec_expr!({'
    sed -n '143s/.*cmp::min(buf.len(), \(.*\)),/let count = std::cmp::min(max, \1);/p' sys/fd/unix.rs
    echo 'assert(count == if max <= READ_LIMIT { max } else { READ_LIMIT });'
    sed -n '140,144p' sys/fd/unix.rs | sed \
      -e '1s/^ *libc::read(/let raw = kernel.read_slice(/' \
      -e 's/self.as_raw_fd()/fd/' -e 's/buf.as_mut_ptr() as \*mut libc::c_void/buf, max/' \
      -e 's/cmp::min(buf.len(), READ_LIMIT)/count/' -e '$s/)/);/'
    echo 'let ret = include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/cvt.rs"))?;'
    sed -n '146p' sys/fd/unix.rs
    echo '})'
  } > "$out/response_read.rs"
  {
    echo 'verus_exec_expr!({'
    echo 'let available = cursor.capacity(); let ghost prior = cursor.bytes@;'
    sed -n '210s/.*cmp::min(cursor.capacity(), \(.*\)),/let count = std::cmp::min(available, \1);/p' sys/fd/unix.rs
    echo 'assert(count == if available <= READ_LIMIT { available } else { READ_LIMIT });'
    sed -n '207,211p' sys/fd/unix.rs | sed \
      -e '1s/^ *libc::read(/let raw = kernel.read_cursor(/' \
      -e 's/self.as_raw_fd()/fd/' -e 's/cursor.as_mut().as_mut_ptr().cast::<libc::c_void>()/cursor/' \
      -e 's/cmp::min(cursor.capacity(), READ_LIMIT)/count/' -e '$s/)/);/'
    echo 'proof {
      assert(cursor.bytes@.skip(cursor.used as int) =~= Seq::<u8>::empty());
    }'
    echo 'let ret = include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/cvt.rs"))?;'
    sed -n '216p' sys/fd/unix.rs | sed \
      's/ret as usize/ret as usize, Ghost(kernel.read_calls().last().reply->Ok_0)/'
    echo 'proof { assert(cursor.bytes@.skip(prior.len() as int) =~= kernel.read_calls().last().reply->Ok_0); }'
    sed -n '218p' sys/fd/unix.rs
    echo '})'
  } > "$out/response_read_buf.rs"

  # Retain the offset, whence, conversion and result branches. Bind the
  # indirections for &File, the Unix File, and errno to proof receivers.
  sed -n '1529p' fs.rs | sed 's/(\&\*self)\.seek/self.borrowed_seek/' > "$out/file_seek.rs"
  sed -n '1461p' fs.rs | sed 's/self\.inner\.seek/self.unix_seek/' > "$out/borrowed_seek.rs"
  { echo '{'; sed -n '78,79p' ../../core/src/io/seek.rs; echo '}'; } > "$out/seek_rewind.rs"
  {
    echo '{'
    sed -n '1525,1533p' sys/fs/unix.rs | sed \
      -e 's/off as i64/#[verifier::truncate] (off as i64)/' \
      -e 's/let n = cvt(unsafe { lseek64(self.as_raw_fd(), pos as off64_t, whence) })?/let raw = kernel.lseek64(fd, pos, whence);\n        let n = include!(concat!(env!("RUST_UNIX_FILE_EXT"), "\/cvt.rs"))?/'
    echo '}'
  } > "$out/unix_seek.rs"
  awk '/^impl read_budget::ReadSource for File \{/,/^}/' ${../src/files.rs} > "$TMPDIR/read_source"
  awk '/^impl read_budget::RegularFiles for RegularInput \{/{ getline; print; exit; }' \
    ${../src/files.rs} > "$TMPDIR/regular_file_type"
  cd "$TMPDIR"
  sha256sum --check --strict <<'EOF'
  192fcba60ccb563bbdceb23776f1e5f56a191353ab5825095a5eca02bc155197  read_source
  64f1ee067929781fc4ccc9d3a95a9a3243002545ab7724c7a8a2dcd45e61f4ce  regular_file_type
  EOF
  sed -n '5p' read_source > "$out/response_seek_end.rs"
  sed -n '9p' read_source | sed 's/Seek::rewind(self)/self.default_rewind()/' > "$out/response_rewind.rs"
  {
    echo 'verus_exec_expr!({'
    sed -n '13,15p' read_source | sed \
      -e 's/Vec::new()/K::Storage::fresh()/' \
      -e 's/self\.take(limit)\.read_to_end(\&mut bytes)/let read=read_to_end_capped(self, limit, \&mut bytes); self.reservation_failed=Ghost(bytes.reservation_failed()); read/' \
      -e 's/Ok(bytes)/Ok(bytes.into_vec())/'
    echo '})'
  } > "$out/response_read_capped.rs"

  # Extract both local functions too. Bind the allocator and the exact-read
  # method to their proof receivers and give the error constructors names.
  awk '/^fn reserve_bytes\(/,/^}/' ${../src/artifact.rs} > "$TMPDIR/reserve"
  awk '/^fn read_file\(/,/^}/' ${../src/artifact.rs} > "$TMPDIR/read"
  cd "$TMPDIR"
  sha256sum --check --strict <<'EOF'
  ec4fc2d8834839c6d76e1c494f8cb6f0815805fe764bb0fa6f718e55bad633b2  reserve
  ca644295ab3cb58cf7c5f3811fdc4db3e114f06960a8662db8e0bd8510904b01  read
  EOF
  {
    echo '{'
    sed '1d;$d;s/Vec::new()/A::fresh()/;s/bytes$/allocator/;s/\.try_reserve_exact(count)/.try_reserve_exact(\&mut bytes, count)/;s/|_| io::ErrorKind::OutOfMemory/alloc_error/' reserve
    echo '}'
  } > "$out/reserve.rs"
  {
    echo '{'
    sed '1d;$d;s/|_| io::Error::other("byte range exceeds the address space")/address_error/;s/reserve_bytes(count)/reserve_bytes(allocator, count)/;s/bytes.resize(count, 0)/A::resize(\&mut bytes, count)/;s/file\.read_exact_at(\&mut bytes, /exact(file, A::destination(\&mut bytes), /' read
    echo '}'
  } > "$out/read_file.rs"

  # Bind the same pinned positioned-write loop to its proof receiver.
  sed -n '343s/.*while \(.*\) {$/\1/p' "$std/os/unix/fs.rs" > "$out/write_remaining.rs"
  {
    echo '{'
    sed -n '344,354p' "$std/os/unix/fs.rs" | sed 's/self\.write_at/writer.write_at/'
    echo '}'
  } > "$out/write_attempt.rs"
  sed -n '356p' "$std/os/unix/fs.rs" > "$out/write_finish.rs"
''
