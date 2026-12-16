# Source-bound Coreutils 9.12 projection for ln -PT -- SOURCE DEST.
# Arguments are the pinned tarball, shipping shell hook and CBMC harness.
set -eu
tar -xJf "$1" coreutils-9.12/src/{ln,force-link}.c
ln_src=coreutils-9.12/src/ln.c
force_src=coreutils-9.12/src/force-link.c
sha256sum --check --strict <<'HASHES'
1da53343f9288242b233238c382831586652b22ffaa9da51f8c15302745bf91d  coreutils-9.12/src/ln.c
513b5ac098aa7c1139eabecec508292ce6723bd504f3cfabc9cdbcc6e49dfd80  coreutils-9.12/src/force-link.c
HASHES
# Only this single option word and the two quoted operands are admitted.
options=$(sed -n 's/^        ! ln -\([PTf]*\) -- "\$staged" "\$vendor"; then$/\1/p' "$2")
test -n "$options"
{
  # Any reach of the omitted forced-replacement, backup, symbolic-link or
  # target-directory paths is a failed assertion. Diagnostics are effect-free.
  sed -n '94,103p' "$force_src"
  echo 'forbidden(); return -1; }'
  sed -n '/^static bool \(symbolic_link\|relative\|interactive\|remove_existing_files\|hard_dir_link\|beware_hard_dir_link\|verbose\);$/p' "$ln_src"
  echo 'static bool logical;'
  sed -n '159,168p;177,215p' "$ln_src"
  echo 'forbidden();'
  sed -n '327,346p' "$ln_src"
  echo 'forbidden(); } else { if (backup_base) forbidden(); }'
  sed -n '/^  return link_errno <= 0;/p' "$ln_src"
  echo '}'
  echo 'static int installed_ln(int argc, char **argv) {'
  sed -n '/^  bool ok;/p; /^  bool make_backups =/p; /^  char const \*target_directory =/p; /^  bool no_target_directory =/p; /^  int n_files;/p; /^  char \*\*file;/p; /^  int link_errno =/p' "$ln_src"
  # getopt_long consumes the named option characters and then --. Initialize
  # the platform default symbol-following mode nondeterministically.
  echo 'int optind = 3; logical = any_bool();'
  while [[ $options ]]; do
    c=${options:0:1}; options=${options:1}
    sed -n "/^        case '$c':\$/,/^          break;\$/{ /^        case /d; /^          break;/d; p; }" "$ln_src"
  done
  sed -n '606,607p' "$ln_src"
  echo 'assert(n_files == 2);'
  sed -n '618,622p' "$ln_src" | sed 's/priv_set_remove_linkdir ();/(void)0;/;s/cannot_unlink_dir ()/any_bool()/'
  sed -n '624p' "$ln_src"
  echo '{ assert(!target_directory && n_files == 2); } else forbidden();'
  sed -n '668,670p;674p' "$ln_src"
  echo 'forbidden();'
  sed -n '709,712p' "$ln_src"
  echo '}'
} > link.inc
cp -- "$3" installer-link.c
cbmc installer-link.c --function main --unwinding-assertions --bounds-check --pointer-check
