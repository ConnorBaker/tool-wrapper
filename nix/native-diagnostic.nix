{
  runCommand,
  rustPlatform,
  src,
  staticRustLibSrc,
  vendor,
}:
runCommand "tool-wrapper-native-diagnostic" { } ''
  mkdir -p "$out"
  for source in ${rustPlatform.rustLibSrc} ${staticRustLibSrc}; do
    (cd "$source" && sha256sum --check --strict) <<'HASHES'
  5fac503588c2a5acab4b3cb06dcad0d66c2808aef2a2704349cb205155bacf7e  core/src/fmt/builders.rs
  a05acbc7ff16c933da7c09199f1a96fb010fd124414efc1918b9b99c57d9f332  core/src/fmt/mod.rs
  f61c893fce373f4234a7a304ec1314984857189040431ff9a415b6a55b9fe8dc  core/src/io/error.rs
  a6c344ba3ef0b8d9d0ec8ee85c8b0ece1f1a522a0e0f897e5ee911ffe21234ea  core/src/io/write.rs
  4c6455e5edd44f4767e537de3fa2c69b3e04de62211d391699aed9847dc1bf6f  core/src/str/lossy.rs
  644def5f8476adaa7450a6d677023d9c771eccb42d2b92b0dff61e1218a06546  core/src/char/methods.rs
  6c8f8e56e0dc92d6afa17dcca050ace3696e0bc46d977749489c8831cbc55af7  core/src/fmt/num.rs
  af6f7c1c71eef0923e1f4128729e744e2ca6b6c9954245cc8b87e5c579713f66  core/src/macros/mod.rs
  fc18fd9479db9a95a94d96bd7b4c5ac5b479fbef97d13c2545aebebbbb2af9c0  std/src/ffi/os_str.rs
  78710ae8be5b0d60e00bc265e13e99ce3bbe7e43b597d4e415f84f8be827ee75  std/src/io/error.rs
  1f153042bcb99252db274392242ff825bc51e39c6ccf2dbe080776fb4d894737  std/src/io/stdio.rs
  a41beffcf2ecd2b331c71cc7d6d2e7ca18f85e613106abee770821dd0e53be14  std/src/path.rs
  b8db748fa98d57b9c5358dd0ad48c4950691defea188786b0d17c2c23533a721  std/src/sys/os_str/bytes.rs
  7ae90a0b33ebe207a7025ea0637ea4b9be1ac15631079bb2ef1079a9c3d0142d  std/src/sys/fd/unix.rs
  4ac04298541758028422e9460960618d460d7ea1b9d627a34d7e224809ed452d  std/src/sys/io/error/unix.rs
  6c706c9a79d6a6ca3870a605800d7a74ba98cf41764c12cd4538a37812bba6aa  std/src/sys/pal/unix/mod.rs
  50e156984af5bc199c850cf3024e78a1624c020216d4c9ff931d80d5779134b4  std/src/sys/stdio/unix.rs
  HASHES
  done
  cd ${vendor}/libc-0.2.191
  sha256sum --check --strict <<'HASHES'
  3f633a8c6776d1442f014717785fea3f068d1d3edbfad545d445f8076cb58447  src/new/common/posix/unistd.rs
  14b34f908d2cbd0a482c874ed3ed7fb7de0d5a31ab02bda509b7ff6afe061243  src/unix/linux_like/linux_l4re_shared.rs
  HASHES
  sed -n 's/^pub const \(EBADF\|EINTR\|EPIPE\|STDERR_FILENO\): c_int = \(.*\);/pub(super) const \1: i32 = \2;/p' \
    src/new/common/posix/unistd.rs src/unix/linux_like/linux_l4re_shared.rs > "$out/constants.rs"
  test "$(wc -l < "$out/constants.rs")" -eq 4

  cd ${staticRustLibSrc}
  block() { echo '{'; sed -n "$1" "$reader"; echo '}'; }
  reader=std/src/sys/fd/unix.rs
  {
    echo 'verus_exec_expr!({'
    sed -n '379s/.*cmp::min(\(.*\)),/let count = cmp::min(\1);/p' "$reader"
    echo 'assert(count == if buf.len() <= READ_LIMIT { buf.len() } else { READ_LIMIT });'
    sed -n '376,382p' "$reader" | sed \
      -e 's/libc::write(/let raw = io.write(/' \
      -e 's/self.as_raw_fd()/fd/; s/buf.as_ptr().*/buf,/' \
      -e 's/cmp::min(buf.len(), READ_LIMIT)/count/' \
      -e 's/^            )$/            );/; s/})?;/proof { assert(io.frame().1.drop_last() =~= before.frame().1); } let ret = cvt(io, raw)?;/'
    echo '})'
  } > "$out/descriptor_write.rs"
  sed -n '85s/libc::ssize_t::MAX/i64::MAX/p' "$reader" > "$out/limit.rs"
  reader=std/src/sys/pal/unix/mod.rs
  sed -n '240s/t.is_minus_one()/t == -1/;240s/io::Error::last_os_error()/Error::Os(native_invocation::last_error(io))/p' "$reader" > "$out/cvt.rs"
  reader=std/src/sys/stdio/unix.rs
  block '74p' | sed 's/unsafe { ManuallyDrop::new(FileDesc::from_raw_fd(STDERR_FILENO)).write(buf) }/descriptor_write(io, STDERR_FILENO, buf)/' > "$out/stderr.rs"
  sed -n '93s/err.raw_os_error()/raw_errno(err)/;93s/EBADF as i32/EBADF/p' "$reader" > "$out/ebadf.rs"
  reader=std/src/io/stdio.rs
  block '204,207p' | sed 's/stdio::is_ebadf(e)/is_ebadf(*e)/; s/default()/Ok(())/' > "$out/handle_ebadf.rs"
  grep -Fxq '        handle_ebadf(self.0.write_all(buf), || Ok(()))' "$reader"
  grep -Fxq '        self.inner.borrow_mut().write_all(buf)' "$reader"
  reader=core/src/io/write.rs
  block '216,223p' | sed \
    -e 's/match self.write(buf)/match outcome/' \
    -e 's/Error::WRITE_ALL_EOF/Error::NoProgress/' \
    -e 's/\&buf\[n\.\.\]/tail(buf,n)/' \
    -e 's/e.is_interrupted()/raw_errno(*e) == Some(EINTR)/' > "$out/advance.rs"
  grep -Fxq '            match self.inner.write_all(s.as_bytes()) {' "$reader"
  grep -Fxq '        $dst.write_fmt($crate::format_args_nl!($($arg)*))' core/src/macros/mod.rs
  sed -n '526s/^ *write!(fmt, "{detail}\(.*\){code}\(.*\)")$/\(b"\1", b"\2"\)/p' \
    core/src/io/error.rs > "$out/os_text.rs"

  reader=${src}/src/process/invocation.rs
  sed -n '/^fn report_startup(/,/^}$/p' "$reader" > "$TMPDIR/startup.rs"
  test "$(sed '4d' "$TMPDIR/startup.rs")" = 'fn report_startup(label: &OsStr, error: &io::Error) {
      let _ = writeln!(
          io::stderr().lock(),
          label.to_string_lossy()
      );
  }'
  sed -n '4s/^        "{}\(.*\){error}",$/b"\1"/p' "$TMPDIR/startup.rs" > "$out/startup_text.rs"
  sed -n '/^fn invalid_name()/,/^}$/p' "$reader" |
    sed '1d;$d;s/^    io::Error::other("\(.*\)")$/b"\1"/' > "$out/invalid_name.rs"
  sed -n '/^    fn startup_failed(/,/^    }$/p' "$reader" |
    sed '1d;$d;s/^        report_startup(\&self.0, \&\(.*\));$/\1/' > "$out/startup_error.rs"

  process=${src}/src/process.rs
  sed -n '/^fn launch_failed(/,/^}$/p' "$process" > "$TMPDIR/diagnostic.rs"
  reader="$TMPDIR/diagnostic.rs"
  test "$(sed '4d' "$reader")" = 'fn launch_failed(name: &OsStr, program: &OsStr, error: &io::Error) {
      let _ = writeln!(
          io::stderr().lock(),
          name.to_string_lossy(),
          Path::new(program).display()
      );
  }'
  sed -n '4s/^        "{}\(.*\){}\(.*\){error}",$/\(b"\1", b"\2"\)/p' "$reader" > "$out/exec_text.rs"
  test -s "$out/exec_text.rs"
  sed -n '/^impl entry::ExecFailure for LinuxExec/,/^}$/p' "$process" > "$TMPDIR/exec-adapter.rs"
  reader="$TMPDIR/exec-adapter.rs"
  test "$(sed -n '/^    fn report(/,/^    }$/p' "$reader")" = '    fn report(&mut self, program: Vec<u8>, error: io::Error) {
          launch_failed(&self.0, OsStr::from_bytes(&program), &error);
      }'
  sed -n '/^    fn protect_diagnostic(/,/^    }$/p' "$reader" | sed '1d;$d' |
    sed 's/invocation::ignore_sigpipe()/ignore_sigpipe(io)/' > "$out/protect.rs"
  reader=${src}/src/process/invocation.rs
  test "$(sed -n '/^pub fn forward_main()/,/^}$/p' "$reader" | sed '3d')" = 'pub fn forward_main() -> ExitCode {
      ExitCode::from(command_words::standalone(&mut LinuxExec(Cow::Borrowed(
      ))))
  }'
  sed -n '/^pub fn forward_main()/,/^}$/p' "$reader" |
    sed -n 's/^ *OsStr::new("\(.*\)"),$/b"\1"/p' > "$out/startup_name.rs"
  reader=${src}/src/process/command_words.rs
  sed -n '/^pub(super) fn standalone</,/^}$/p' "$reader" |
    sed -n 's/^ *None => \(.*\),$/\1/p' > "$out/startup_exit.rs"
  reader=${src}/src/process/entry.rs
  {
    echo 'verus_exec_expr!({'
    sed -n '/^    if .*io.protect_diagnostic()/,/^    LAUNCH_FAILED$/p' "$reader" | sed \
      -e 's/io.protect_diagnostic()/protect(io)/' \
      -e 's/io.report(program, error);/report = Some(report_exec(io,name,program,error,Ghost(before)));/'
    echo '})'
  } > "$out/overlay_exit.rs"
  reader="$TMPDIR/scratch-drop.rs"
  sed -n '/^impl Drop for ScratchDirectory {/,/^}$/p' ${src}/src/scratch.rs > "$reader"
  test "$(sed '4d;7d' "$reader")" = 'impl Drop for ScratchDirectory {
      fn drop(&mut self) {
          let (_, report) = cleanup::release_owned(ScratchLease(&self.path), &mut self.lease);
              let _ = writeln!(
                  io::stderr().lock(),
                  quoted_path(&self.path)
              );
          }
      }
  }'
  sed -n '7s/^                "\(.*\){}\(.*\){error}",$/\(b"\1", b"\2"\)/p' "$reader" > "$out/scratch-warning-text.rs"
  {
    echo '{'
    sed -n '4p' "$reader"
    echo 'Some(write_warning(actor, path, error))'
    echo '} else { None }'
    echo '}'
  } > "$out/scratch-warning.rs"

  # The public Display thunk invokes Debug with the original Path. Retain
  # each forwarding call through Path, OsStr and the Unix byte slice.
  sed -n '/^impl<F> fmt::Display for FromFn<F>/,/^}/p' core/src/fmt/builders.rs |
    grep -Fxq '        (self.0)(f)'
  sed -n '/^pub(crate) fn quoted_path[(]/,/^}$/p' ${src}/src/files.rs | sed -n \
    's/fmt::from_fn(move |f| fmt::Debug::fmt(path, f))/path_debug(io, codec, path)/p' > "$out/quoted-path.rs"
  for pair in 'path.rs:Path:path-to-os:os_debug' 'ffi/os_str.rs:OsStr:os-to-slice:slice_debug'; do
    IFS=: read -r source type target next <<< "$pair"
    sed -n "/^impl fmt::Debug for $type {/,/^}/p" "std/src/$source" | sed -n \
      "s/fmt::Debug::fmt(\\&self.inner, formatter)/$next(io, codec, path)/p" > "$out/$target.rs"
  done
  sed -n '/^impl fmt::Debug for Slice {/,/^}/p' std/src/sys/os_str/bytes.rs | sed -n \
    's/fmt::Debug::fmt(\&self.inner.utf8_chunks().debug(), f)/debug_bytes(io, codec, path)/p' > "$out/slice-debug.rs"

  reader=core/src/str/lossy.rs
  sed -n '116p;148p' "$reader" | sed -n \
    's/.*f.write_char(\x27\(.\)\x27).*/b\x27\1\x27/p' > "$out/quote-bytes"
  test "$(wc -l < "$out/quote-bytes")" = 2
  sed -n '1p' "$out/quote-bytes" > "$out/open-quote.rs"
  sed -n '2p' "$out/quote-bytes" > "$out/close-quote.rs"
  grep -Fxq '        for chunk in self.0.utf8_chunks() {' "$reader"
  grep -Fxq '                for (i, c) in valid.char_indices() {' "$reader"
  grep -Fxq '                        escape_grapheme_extender: true,' "$reader"
  grep -Fxq '                        escape_single_quote: false,' "$reader"
  grep -Fxq '                        escape_double_quote: true,' "$reader"
  grep -Fxq '                        f.write_str(&valid[from..i])?;' "$reader"
  grep -Fxq '                            f.write_char(c)?;' "$reader"
  grep -Fxq '                        from = i + c.len_utf8();' "$reader"
  grep -Fxq '                f.write_str(&valid[from..])?;' "$reader"
  grep -Fxq '            for &b in chunk.invalid() {' "$reader"
  awk 'NR==144 && /02X/ {print "hex(b)"}' "$reader" > "$out/debug-byte.rs"
  for fragment in "$out"/*.rs; do test -s "$fragment"; done
''
