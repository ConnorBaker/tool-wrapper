{ runCommand, rustPlatform }:
runCommand "rust-unix-exact-read" { } ''
  std=${rustPlatform.rustLibSrc}/std/src
  cd "$std"
  sha256sum --check <<'EOF'
  038fb0ad99eb2d21744410aa3fc9a6b99a4251fe0b978433f05dc0cd7cdde055  os/unix/fs.rs
  4ac04298541758028422e9460960618d460d7ea1b9d627a34d7e224809ed452d  sys/io/error/unix.rs
  6c706c9a79d6a6ca3870a605800d7a74ba98cf41764c12cd4538a37812bba6aa  sys/pal/unix/mod.rs
  7ae90a0b33ebe207a7025ea0637ea4b9be1ac15631079bb2ef1079a9c3d0142d  sys/fd/unix.rs
  EOF
  mkdir -p "$out"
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

  # Extract both local functions too. Bind the allocator and the exact-read
  # method to their proof receivers and give the error constructors names.
  awk '/^fn reserve_bytes\(/,/^}/' ${../src/artifact.rs} > "$TMPDIR/reserve"
  awk '/^fn read_file\(/,/^}/' ${../src/artifact.rs} > "$TMPDIR/read"
  cd "$TMPDIR"
  sha256sum --check <<'EOF'
  ec4fc2d8834839c6d76e1c494f8cb6f0815805fe764bb0fa6f718e55bad633b2  reserve
  ca644295ab3cb58cf7c5f3811fdc4db3e114f06960a8662db8e0bd8510904b01  read
  EOF
  {
    echo '{'
    sed '1d;$d;s/bytes$/allocator/;s/\.try_reserve_exact(count)/.try_reserve_exact(\&mut bytes, count)/;s/|_| io::ErrorKind::OutOfMemory/alloc_error/' reserve
    echo '}'
  } > "$out/reserve.rs"
  {
    echo '{'
    sed '1d;$d;s/|_| io::Error::other("byte range exceeds the address space")/address_error/;s/reserve_bytes(count)/reserve_bytes(allocator, count)/;s/file\.read_exact_at(/exact(file, /' read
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
