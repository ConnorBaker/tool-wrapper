# Pinned GNU allocation and regular-file installation. The retry projection
# starts at any attempt after collisions. It returns AGAIN only for a
# nonfinal EEXIST, which creates no file and gives the shell no authority.
set -euo pipefail
tar -xJf "$1" coreutils-9.12/{src/{mktemp,install,copy}.c,lib/{tempname,close-stream}.c}
grep -Fqx '    staged=$(mktemp -- "$directory/.tool-wrapper.XXXXXXXX") || return' "$2"
grep -Fqx '    if ! install -T -- "$wrapper" "$staged" || ! cmp -s -- "$wrapper" "$staged" ||' "$2"
(
  cd coreutils-9.12
  sha256sum --check --strict <<'HASHES'
254e9d2a26aae1816b6d355ff5f17c4cdae69dffdfc14fd7a91baf4ac370549c  lib/close-stream.c
780fb4e1fd131f204d31454b63d854af532a0f683c41d701ab641b3327d94f80  src/install.c
fc2dbbc205803e4cc5af330de96c2904d8bfd13004ff82ccacd787a337af0874  src/mktemp.c
834f3c12343e4467b2b437be9480705851408ec5cecea20b6dd701e3f322d310  lib/tempname.c
9ed17419dfab1f0f7863b4d8b3a245fd79eba5bc13fdd46d729d83fb27b5e501  src/copy.c
HASHES
) >&2
(
  cd coreutils-9.12
  sed -n '54,77p' lib/close-stream.c
  sed -n '64,67p;127,134p;153,154p' lib/tempname.c
  echo 'static size_t suffix_origin(size_t len, size_t x_suffix_len, size_t suffixlen) {'
  sed -n '235s/.*\[\(.*\)\];/return \1;/p' lib/tempname.c
  echo '}'
  # An arbitrary digit proves the write frame for every prefix length and
  # each of the eight loop indices without bounding the directory spelling.
  sed -n '190,193p;194p;203,211p' lib/tempname.c
  echo 'size_t len = logical_length;'
  sed -n '235p;237,238p' lib/tempname.c | sed 's/count = 0/count = attempt/'
  echo 'for (size_t i = 0; i < x_suffix_len; i++) { random_value vdigbuf = choices[i];'
  sed -n '251p;254,263p' lib/tempname.c
  echo 'if (count + 1 < attempts) return AGAIN;'
  sed -n '264,269p' lib/tempname.c
  sed -n '173,185p' lib/tempname.c
  sed -n '114,128p;144,151p' src/mktemp.c
  echo 'static int installed_mktemp(int argc, char **argv) { int optind = 2;'
  sed -n '158p;160,169p;177p;215,216p' src/mktemp.c
  echo 'forbidden();'
  sed -n '222,230p' src/mktemp.c | sed 's/template = (char \*) default_template;/forbidden();/'
  sed -n '232p' src/mktemp.c
  echo 'forbidden();'
  sed -n '248,259p;266p;267p' src/mktemp.c
  echo 'forbidden();'
  sed -n '276p' src/mktemp.c
  echo 'forbidden();'
  sed -n '317,319p' src/mktemp.c
  echo 'forbidden();'
  sed -n '330,360p' src/mktemp.c
) > mktemp.inc
# Bash stops on either EOF or an error from zread. Its newline trimming
# only shortens that prefix. Derive the guard width from the installed pattern.
(
  cd "$5"
  sha256sum --check --strict <<'HASHES'
501f0941105ce39281f3c60c8e5853d8e77f1558ca2383e1757b8c2cc0a3ba56  subst.c
8301f756648053b310a7701930c8c6949a2eee4f70922218151db82ff3c182c5  stringlib.c
HASHES
  grep -Fq 'bufn = zread (fd, buf, sizeof (buf));' subst.c
  grep -Fq 'if (bufn <= 0)' subst.c
) >&2
guard=$(sed -n 's/^    \[\[ \$staged == "\$directory\/\.tool-wrapper\."\([?]*\) \]\] || return 1$/\1/p' "$2")
test -n "$guard"
echo "#define GUARD_WIDTH ${#guard}" >> mktemp.inc
(
  cd "$5"
  sed -n '261,279p' stringlib.c
  sed -n '6642,6663p' subst.c
  echo 'static void captured_tail(char *istring, const char *pipe, int length, int quoted) {'
  echo 'int istring_index = 0, flags = PF_ASSIGNRHS, skip_ctlesc = 0, skip_ctlnul = 0;'
  echo 'for (int i = 0; i < length; i++) { int c = pipe[i];'
  sed -n '6735,6736p;6759,6760p;6762,6763p;6776,6805p' subst.c
  echo '}'
) >> mktemp.inc
cp "$3" installer-allocation.c
cbmc installer-allocation.c --function main --unwind 12 --unwinding-assertions --bounds-check --pointer-check
(
  cd coreutils-9.12
  sed -n '53,54p;68,69p;76p;78p;82p;94p;97p;319,351p' src/install.c
  sed -n '220,229p;671,702p' src/copy.c
  # Admission supplies the two live descriptors for the stable source and
  # newly created destination. Observe all effects until both close.
  sed -n '720,726p;733,734p' src/copy.c
  echo 'if (!admit(src_name, dst_dirfd, dst_relname)) return false;'
  echo 'int source_desc = source_fd, dest_desc = dest_fd, extra_permissions = 0; struct stat src_open_sb, sb;'
  sed -n '998,1023p;1034,1042p;1090,1100p;1124,1142p' src/copy.c
  sed -n '1614,1625p' src/copy.c
  echo 'mode_t src_mode = S_IFREG, dst_mode_bits = x->mode, omitted_permissions = 0; bool new_dst = true, copied_as_regular = false, delayed_ok; struct stat src_sb;'
  sed -n '2291p' src/copy.c
  echo 'if (false) forbidden();'
  sed -n '2478,2481p;2491,2495p;2619,2620p' src/copy.c
  echo 'forbidden(); un_backup: return false; }'
  sed -n '2791,2796p;2809,2815p' src/copy.c
  sed -n '409p;415,431p;436,439p;452,464p;547,550p' src/install.c
  echo 'forbidden();'
  sed -n '565,568p' src/install.c
  echo 'forbidden();'
  sed -n '583,585p;716,743p' src/install.c
  echo 'static int installed(int argc, char **argv) { int optind = 3;'
  sed -n '843p;847,850p;854p;931p;997,998p;1011,1023p' src/install.c
  echo 'else forbidden(); if (specified_mode) forbidden();'
  echo 'struct cp_options *p = &x;'
  sed -n '2822p' src/copy.c | sed 's/sizeof [*]x/sizeof *p/;s/memset (x/memset (p/'
  sed -n '258,259p;265p;268p;270,271p;274,275p;278p;285,286p;295p' src/install.c | sed 's/x->/p->/'
  sed -n '1071,1073p;1082,1089p' src/install.c
  echo 'else forbidden();'
  sed -n '1101,1102p' src/install.c
) > install.inc
cp "$4" installer-copy.c
cbmc installer-copy.c --function main --bounds-check --pointer-check --unwinding-assertions
