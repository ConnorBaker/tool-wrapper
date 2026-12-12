# Lower the stable protected Unix environment to live byte slices.
set -euo pipefail
rust=$1
musl=$2
gnu=$3
xz=$4
out=$5
cd "$rust/std/src"


{
  echo '{'
  sed -n '265s/env_imp::getenv(key.as_ref())/getenv(env,name)/p' env.rs
  echo '}'
} > "$out/var-os.rs"
# The short-key path copies the original name and appends one NUL.
# Its validated C string triggers exactly one call of the closure, whose
# read guard spans the lookup and all reads from the returned C string.
reader=../../core/src/ffi/c_str.rs
sed -n '560s/unsafe { slice::from_raw_parts(bytes.as_ptr(), bytes.len() - 1) }/row.len() - 1/p' "$reader" > "$out/env-cstr-end.rs"
{
  echo '{'
  sed -n '116,126p' sys/env/unix.rs | sed \
    -e 's/env_read_lock()/env.read_lock(verus_exec_expr!(Ghost(name@)))/' \
    -e 's/unsafe { libc::getenv(k.as_ptr()) } as \*const libc::c_char/libc_getenv(\&_guard,name)/' \
    -e 's/v.is_null()/v.is_none()/;s/Ok(None)/None/' \
    -e 's/let bytes = unsafe { CStr::from_ptr(v) }.to_bytes().to_vec();/let (row,start) = v.unwrap(); let bytes = copy(row,start);/' \
    -e 's/Ok(Some(OsStringExt::from_vec(bytes)))/Some(bytes)/'
  echo '}'
} > "$out/unix-env.rs"

# u8 takes to_vec's TrivialClone specialization. One exact extension models
# the initialized bytes supplied by its paired copy and length update.
{
  echo '{'
  sed -n '447,448p;452p;454p;457,458p' ../../alloc/src/slice.rs | sed \
    -e 's/s.len()/value.len()/; s/Vec::with_capacity_in(len, alloc)/Vec::with_capacity(len)/' \
    -e 's/s.as_ptr().copy_to_nonoverlapping(v.as_mut_ptr(), len)/v.extend_from_slice(slice_subrange(value,0,len))/'
  echo '}'
} > "$out/env-copy.rs"

# In the locked interval the GNU environ counter stays constant. Both scans
# start at the first slot, advance in order, and stop at the null pointer.
cd "$TMPDIR"
tar --use-compress-program="$xz" -xOf "$gnu" glibc-2.44/stdlib/getenv.c > gnu-getenv.c
printf '%s  %s\n' 101b2667c4ffef028ad3c72c7ee50107273b3d7c9ad09d1d4b6d1d66c59ee597 gnu-getenv.c | sha256sum --check --strict
grep -Fq 'if (atomic_load_acquire (&__environ_counter) == start_counter)' gnu-getenv.c
{
  echo '{'
  sed -n '55,57p' gnu-getenv.c | sed \
    -e 's/if (name\[0\] == entry\[0\]/if name[0] == row[0]/' \
    -e "s/strncmp (name, entry, len) == 0 \&\& entry\[len\] == '=')/equal_prefix(row,name) \&\& len < row.len() \&\& row[len] == b'=' {/" \
    -e 's/return entry + len + 1;/Some(len + 1) } else { None }/'
  echo '}'
} > "$out/gnu-env-row.rs"
reader="$musl/src/env/getenv.c"
printf '%s  %s\n' 40d803615b9ef1e1f59cfd0a8fc025ff50d5308b56d4b76ecaec7a596bc92ec9 "$reader" | sha256sum --check --strict
{
  echo '{'
  sed -n '10,11p' "$reader" | sed \
    -e "s/if (!strncmp(name, \*e, l) \&\& l\[\*e\] == '=')/if equal_prefix(row,name) \&\& len < row.len() \&\& row[len] == b'=' {/" \
    -e 's/return \*e + l+1;/Some(len+1) } else { None }/'
  echo '}'
} > "$out/musl-env-row.rs"
