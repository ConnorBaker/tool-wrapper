{
  runCommand,
  rustLibSrc,
  src,
  vendor,
}:
runCommand "tool-wrapper-native-diagnostic" { } ''
  mkdir -p "$out"
  cd ${vendor}/libc-0.2.191
  sha256sum --check --strict <<'HASHES'
  3f633a8c6776d1442f014717785fea3f068d1d3edbfad545d445f8076cb58447  src/new/common/posix/unistd.rs
  14b34f908d2cbd0a482c874ed3ed7fb7de0d5a31ab02bda509b7ff6afe061243  src/unix/linux_like/linux_l4re_shared.rs
  HASHES
  sed -n 's/^pub const \(EBADF\|EINTR\|EPIPE\|STDERR_FILENO\): c_int = \(.*\);/pub(super) const \1: i32 = \2;/p' \
    src/new/common/posix/unistd.rs src/unix/linux_like/linux_l4re_shared.rs > "$out/constants.rs"
  test "$(wc -l < "$out/constants.rs")" -eq 4

  cd ${rustLibSrc}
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

  process=${src}/src/process/exec.rs
  sed -n '/^pub(super) fn launch_failed(/,/^}$/p' "$process" > "$TMPDIR/diagnostic.rs"
  reader="$TMPDIR/diagnostic.rs"
  test "$(sed '4d' "$reader")" = 'pub(super) fn launch_failed(name: &OsStr, program: &OsStr, error: &io::Error) {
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
  # Keep the whole decision, including the early return, in the proof.
  # Only the adapter calls change their carrier. On success the pinned
  # command takes the captured caller and no inherited inputs.
  sed -n '/^pub fn forward_main()/,/^}$/p' "$reader" > "$TMPDIR/forward.rs"
  reader="$TMPDIR/forward.rs"
  test "$(sed '4,13d;16,17d' "$reader")" = 'pub fn forward_main() -> ExitCode {
      let words = command_words::capture(original_arguments());
      let path = executable();
          caller_state(),
          &InputFiles::default(),
      let mut io = LinuxExec(Cow::Owned(OsString::from_vec(plan.name)));
      ExitCode::from(super::entry::overlay(&mut io, image) as u8)
  }' || { echo 'unexpected static shim observation sequence' >&2; exit 1; }
  sed -n '7s/^ *report_startup(OsStr::new(".*"), \&\(.*\));$/\1/p' "$reader" > "$out/startup_error.rs"
  {
    echo 'verus_exec_expr!({'
    sed -n '2,3p' "$reader" | sed \
      -e 's/original_arguments()/original.into_iter()/' \
      -e 's/executable()/startup_path::installed_executable(\&mut lookup)/'
    echo 'let source = Ghost((words,path));
        proof! { seen.lookup = lookup.log(); }
        let mut kernel = lookup.kernel;
        proof! { seen.before = kernel; }'
    sed -n '4,10p' "$reader" | sed \
      -e 's/^ *report_startup(OsStr::new(\(".*"\)), \&.*);$/let receipt = diag::report_startup(\&mut kernel,b\1,error);/' \
      -e 's/^ *return ExitCode::from(\(.*\));$/return (kernel,RunOutcome::StartupFailed(\1,error,receipt),Ghost(seen));/'
    sed -n '14s/^ *caller_state(),$/let caller = capture.read();/p' "$reader"
    echo '(kernel,plan,caller,source) })'
  } > "$out/forward.rs"
  sed -n '11,17p' "$reader" | sed \
    -e '1s/^ *let image = command_words::command_slice($/execute_packaged(\&mut session,/' \
    -e '4,5c\state,' -e '7s/^ *);$/envp,environment)/' > "$out/packaged.rs"
  reader=${src}/src/process/entry.rs
  {
    echo 'verus_exec_expr!({'
    sed -n '/^pub(super) fn after_failure</,/^}$/p' "$reader" | sed '1,/^) -> i32 {$/d;$d' | sed \
      -e 's/io.release(command)/command.release()/' \
      -e 's/io.protect_diagnostic()/protect(io)/' \
      -e 's/io.report(program, error);/report = Some(report_exec(io,name,program.as_slice(),error,Ghost(before)));/'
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
  quoted_path=$(sed -n '/^pub(crate) fn quoted_path[(]/,/^}$/p' ${src}/src/files.rs |
    sed '1d;$d;/^ *\/\//d' | xargs)
  test "$quoted_path" = 'fmt::from_fn(move |f| fmt::Debug::fmt(path, f))' ||
    { echo 'unexpected quoted_path adapter body' >&2; exit 1; }
  echo 'path_debug(io, codec, path)' > "$out/quoted-path.rs"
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
