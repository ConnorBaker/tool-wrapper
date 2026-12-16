# Run from the pinned std/src directory on GNU and musl.
reader=sys/args/unix.rs
{
  echo '{'
  sed -n '/^    unsafe fn really_init(/,/^    }/p' "$reader" | sed -n \
    's/ARGC.store(\([^,]*\), Ordering::Relaxed);/self.argc = \1;/p;
     s/ARGV.store(\([^ ]*\) as \*mut _, Ordering::Relaxed);/self.argv = \1;/p'
  echo '}'
} > "$out/store_coordinates.rs"
sed -n '/^    pub unsafe fn init(argc:/,/^    }/s/unsafe { really_init(\(.*\)) };/self.store(\1)/p' "$reader" > "$out/rust_coordinates.rs"
sed -n '/^        extern "C" fn init_wrapper(/,/^        }/s/unsafe { really_init(\(.*\)) };/self.store(\1)/p' "$reader" > "$out/gnu_coordinates.rs"
grep -Fq '#[unsafe(link_section = ".init_array.00099")]' "$reader"
grep -Fq '    #[cfg(all(target_os = "linux", target_env = "gnu"))]' "$reader"
{
  echo '{'
  sed -n '/^    pub fn argc_argv()/,/^    }/{p; /^    }/q; }' "$reader" | sed -n \
    '/let argv = ARGV.load/s/ARGV.load(Ordering::Relaxed)/self.argv/p;
     /let argc = if/s/argv.is_null()/argv == 0/; /let argc = if/s/ARGC.load(Ordering::Relaxed)/self.argc/p;
     s/argv.cast()/argv/p'
  echo '}'
} > "$out/load_coordinates.rs"
grep -Fxq '    for i in 0..argc {' "$reader"
grep -Fxq '    Args::new(vec)' "$reader"
grep -Fxq '        Args { iter: args.into_iter() }' sys/args/common.rs
grep -A6 '^impl Iterator for Args {' sys/args/common.rs | grep -Fxq '        self.iter.next()'
grep -A6 '^impl Iterator for ArgsOs {' env.rs | grep -Fxq '        self.inner.next()'
grep -Fxq '        FromInner::from_inner(Buf { inner: vec })' os/unix/ffi/os_str.rs
grep -Fxq '        self.into_inner().inner' os/unix/ffi/os_str.rs
{
  echo '{'
  sed -n '30,58p' "$reader" | sed -n 's/let ptr = unsafe { argv.offset(\(.*\)).read() };/let ptr = mem.pointer_at(argv + SLOT * (\1));/p;
    /if ptr.is_null() {/s/ptr.is_null()/ptr == 0/p;
    /break;/s/break;/return words;/p;
    /^        }$/p;
    s/unsafe { CStr::from_ptr(\(.*\)) }/with_nul(mem, \1)/p;
    s/vec.push(OsStringExt::from_vec(\(.*\).to_bytes().to_vec()))/words.push(crate::exec_runtime::copy_word(without_nul(\1)))/p'
  echo '}'
} > "$out/native_argv_word.rs"
reader=../../core/src/ffi/c_str.rs
{
  echo '{'
  sed -n '/^    pub const unsafe fn from_ptr/,/^    }/p' "$reader" | sed -n \
    's/unsafe { strlen(\(.*\)) }/mem.strlen(\1)/p;
     s/unsafe { Self::from_bytes_with_nul_unchecked(slice::from_raw_parts(ptr.cast(), \(.*\))) }/mem.slice(ptr, \1)/p'
  echo '}'
} > "$out/from_ptr.rs"
sed -n '/^    pub const fn to_bytes(&self)/,/^    }/s/unsafe { slice::from_raw_parts(bytes.as_ptr(), \(.*\)) }/vstd::slice::slice_subrange(bytes, 0, \1)/p' "$reader" > "$out/without_nul.rs"
grep -Fq 'let bytes = unsafe { &*((&raw const self.inner) as *const [u8]) };' "$reader"
grep -Fxq '            unsafe { strlen(s) }' "$reader"
