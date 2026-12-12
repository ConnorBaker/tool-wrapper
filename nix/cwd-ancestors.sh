# Select the in-libc openat implementation of the generic GNU cwd walk.
set -euo pipefail
gnu=$1
xz=$2
out=$3
reader=sysdeps/posix/getcwd.c
sed -n '22,27p;40,44p;81,85p' "$reader" > defines
diff -u defines - <<'FLAGS'
#else
# define HAVE_OPENAT 1
# define D_INO_IN_DIRENT 1
# define HAVE_MSVC_INVALID_PARAMETER_HANDLER 0
# define HAVE_MINIMALLY_WORKING_GETCWD 0
#endif
#if defined HAVE_OPENAT || (defined GNULIB_OPENAT && defined HAVE_FDOPENDIR)
# define HAVE_OPENAT_SUPPORT 1
#else
# define HAVE_OPENAT_SUPPORT 0
#endif
#if D_INO_IN_DIRENT
# define MATCHING_INO(dp, ino) ((dp)->d_ino == (ino))
#else
# define MATCHING_INO(dp, ino) true
#endif
FLAGS
for file in fdopendir closedir opendir readdir64 rewinddir; do
  tar --use-compress-program="$xz" -xf "$gnu" --strip-components=1 \
    "glibc-2.44/sysdeps/unix/sysv/linux/$file.c"
done
(cd sysdeps/unix/sysv/linux && sha256sum --check --strict) <<'HASHES'
ffce60290826c3a9c37063c43bbad13867ed41fe316a63ba3ee544d9371f03dc  closedir.c
9ea17b6bc45c770c3dc2ad8bc13c38e8e4cb8a631de87c2300765fa5875dcfcc  fdopendir.c
0177f7f7c7f9bf084f3047fd100d3e396417994a08b16adf3c0b0dd7fb89f4b8  opendir.c
bb42589fc309e38eb18d7cd608d1d72f3740f5d815199ebee34cee61b6de3fbb  readdir64.c
084c4e82ee5c7a26173445d549b14adc047c30d6efa10a758697813aa98a7aa9  rewinddir.c
HASHES

# A successful adoption transfers this fd. Closing the stream frees its
# allocation before closing the original fd. Rewind may fail to seek.
grep -Fxq '  return __alloc_dir (fd, false, flags, &statbuf);' sysdeps/unix/sysv/linux/fdopendir.c
grep -Fxq '  return __close_nocancel (fd);' sysdeps/unix/sysv/linux/closedir.c
grep -Fq '(void) __lseek' sysdeps/unix/sysv/linux/rewinddir.c

{
  echo '{'
  sed -n '482,487p;494p' "$reader" | sed \
    -e 's/int save = errno;/let save = error;/' \
    -e 's/if (dirstream)/if let Some(fd) = owner.stream.take() {/' \
    -e 's/__closedir (dirstream);/let _ = io.closedir(fd); }/' \
    -e '/#if HAVE_OPENAT_SUPPORT/d' \
    -e 's/if (fd_needs_closing)/if let Some(fd) = owner.raw.take() {/' \
    -e 's/__close_nocancel_nostatus (fd);/io.close_raw(fd); }/' \
    -e 's/__set_errno (save);/save/'
  echo '}'
} > "$out/ancestor-lose.rs"

# Goto failure edges return to the common lose arm. The old stream is
# consumed when closedir is invoked, even if the call returns an error.
{
  echo '{'
  sed -n '173p;282,286p;293,300p;309,312p' "$reader" | sed \
    -e 's/int fd = AT_FDCWD;/let base = owner.stream.unwrap_or(-100);/' \
    -e 's/fd = __openat64 (fd, "..", O_RDONLY);/let fd = io.openat(base, b"..", 0)?;/' \
    -e '/if (fd < 0)/,+1d' \
    -e 's/fd_needs_closing = true;/owner.raw = Some(fd);/' \
    -e 's/parent_status = __fstat64_time64 (fd, \&st);/let st = io.fstat(fd)?;/' \
    -e '/if (parent_status != 0)/,+1d' \
    -e 's/if (dirstream \&\& __closedir (dirstream) != 0)/if let Some(prior) = owner.stream.take()/' \
    -e 's/dirstream = NULL;/io.closedir(prior)?;/' \
    -e '/goto lose;/d' \
    -e 's/dirstream = __fdopendir (fd);/io.fdopendir(fd)?; owner.stream = Some(fd);/' \
    -e '/if (dirstream == NULL)/d' \
    -e 's/fd_needs_closing = false;/owner.raw = None;/'
  echo 'Ok((fd,(st.dev,st.ino))) }'
} > "$out/ancestor-prepare.rs"

sed -n '305s/mount_point = dotdev != thisdev;/parent.0 != child.0/p' "$reader" > "$out/ancestor-mount.rs"
sed -n '323,324p' "$reader" |
  sed -e '1s/__set_errno (0);/{ let initial_errno = 0;/' \
    -e 's/d = __readdir64 (dirstream);/io.readdir(fd,initial_errno) }/' > "$out/ancestor-read.rs"
sed -n '333s/if (d == NULL \&\& errno == 0 \&\& use_d_ino)/r is Ok \&\& r.unwrap().is_none() \&\& filter/p' "$reader" |
  sed 's/r is Ok/matches!(r, Ok(None))/;s/ \&\& r.unwrap().is_none()//' > "$out/ancestor-retry.rs"
{
  echo '{'
  sed -n '335,337p' "$reader" | sed \
    -e 's/use_d_ino = false;/filter = false;/' \
    -e 's/__rewinddir (dirstream);/let initial_errno = io.rewind(fd);/' \
    -e 's/d = __readdir64 (dirstream);/io.readdir(fd,initial_errno)/'
  echo '}'
} > "$out/ancestor-rewind.rs"

# The d_name view excludes its verified C terminator, so the two
# comparisons with NUL in the source become exact length checks.
sed -n '348,350p' "$reader" | sed \
  -e "s/if (d->d_name\[0\] == '\\.'/(name[0] == b'.'/" \
  -e "s/d->d_name\[1\] == '\\\\0'/name.len() == 1/" \
  -e "s/d->d_name\[1\] == '\\.' \&\& d->d_name\[2\] == '\\\\0'/name.len() == 2 \&\& name[1] == b'.'/" \
  -e 's/)))/)))/' > "$out/ancestor-dot.rs"
sed -n '408,409p' "$reader" | sed \
  -e 's/if (entry_status == 0 \&\& S_ISDIR (st.st_mode)/(st.mode \& 0xf000 == 0x4000/' \
  -e 's/st.st_dev == thisdev \&\& st.st_ino == thisino/st.dev == child.0 \&\& st.ino == child.1/' \
  > "$out/ancestor-matches.rs"
{
  echo '{ if dot(&d.name) { return false; }'
  sed -n '353,358p;363,364p' "$reader" | sed \
    -e 's/if (use_d_ino)/if filter/' \
    -e 's/bool match = (MATCHING_INO (d, thisino) || mount_point);/let matches = d.ino == child.1 || mount;/' \
    -e 's/if (! match)/if !matches {/' \
    -e 's/continue;/return false; }/' \
    -e 's/entry_status = __fstatat64_time64 (fd, d->d_name, \&st,/let observed = io.fstatat(fd, \&d.name,/' \
    -e 's/AT_SYMLINK_NOFOLLOW);/256);/'
  echo 'match observed { Ok(st) => matches_directory(st,child), Err(_) => false } }'
} > "$out/ancestor-probe.rs"
sed -n '345s/__set_errno (ENOENT);/2/p' "$reader" > "$out/ancestor-end.rs"
# Represent the backwards writes as their resulting initialized suffix.
{
  echo '{'
  sed -n '414,417p;421p;443,444p' "$reader" | sed \
    -e 's/dirroom = dirp - dir;/let dirroom = capacity - suffix.len();/' \
    -e 's/namlen = _D_EXACT_NAMLEN (d);/let namlen = name.len();/' \
    -e 's/if (dirroom <= namlen)/if dirroom <= namlen {/' \
    -e 's/__set_errno (ERANGE);/return Err(34); }/' \
    -e '/memcpy (dirp, d->d_name, namlen);/d' \
    -e "s/\*--dirp = '\/';/let mut path = Vec::new(); path.push(b'\/');/"
  echo 'path.extend_from_slice(name); path.extend_from_slice(suffix); Ok(path) }'
} > "$out/ancestor-prepend.rs"
for file in "$out"/ancestor-*.rs; do test -s "$file"; done

# Outer supplied-buffer walk, selected when opening via openat above.
sed -n '257s/\*--dirp = '\''\\0'\'';/{ let mut start = Vec::new(); start.push(0u8); start }/p' "$reader" > "$out/ancestor-begin.rs"
{
  echo '{'
  sed -n '259,267p' "$reader" | sed \
    -e 's/if (__lstat64_time64 ("\.", \&st) < 0)/let start = io.lstat(b".")?;/' \
    -e 's/if (__lstat64_time64 ("\/", \&st) < 0)/let root = io.lstat(b"\/")?;/' \
    -e '/goto lose;/d' \
    -e '/^$/d' \
    -e 's/thisdev = st.st_dev;/let child_dev = start.dev;/' \
    -e 's/thisino = st.st_ino;/let child_ino = start.ino;/' \
    -e 's/rootdev = st.st_dev;/let root_dev = root.dev;/' \
    -e 's/rootino = st.st_ino;/let root_ino = root.ino;/'
  echo 'Ok(((child_dev,child_ino),(root_dev,root_ino))) }'
} > "$out/ancestor-endpoints.rs"
sed -n  '269s/while (!(thisdev == rootdev \&\& thisino == rootino))/!(child.0 == root.0 \&\& child.1 == root.1)/p' \
  "$reader" > "$out/ancestor-continue.rs"
sed -n '446,447p' "$reader" | sed \
  -e 's/thisdev = dotdev;/{ let thisdev = parent.0;/' \
  -e 's/thisino = dotino;/let thisino = parent.1; (thisdev,thisino) }/' > "$out/ancestor-advance.rs"
{
  echo '{'
  sed -n '450,454p' "$reader" | sed \
    -e 's/if (dirstream \&\& __closedir (dirstream) != 0)/if let Some(fd) = owner.stream.take()/' \
    -e 's/dirstream = NULL;/io.closedir(fd)?;/' \
    -e '/goto lose;/d'
  echo '}'
} > "$out/ancestor-final-release.rs"
sed -n '456,457p' "$reader" | sed \
  -e 's/if (dirp == \&dir\[allocated - 1\])/if suffix.len() == 1 {/' \
  -e "s/\*--dirp = '\/';/{ let mut root_path = Vec::new(); root_path.push(b'\/'); root_path.push(0); root_path } } else { suffix }/" > "$out/ancestor-root-slash.rs"
for file in "$out"/ancestor-*.rs; do test -s "$file"; done
