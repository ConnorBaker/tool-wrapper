# Shipping command bodies after GNU option decoding. The mv projection starts
# from successful metadata admission of two distinct existing entries. It uses
# the actual resulting EEXIST assignment and rejoins at the move dispatch.
set -eu
tar -xJf "$1" coreutils-9.12/{src/{mv,copy,unlink},lib/renameatu}.c
tar -xf "$4" --strip-components=5 glibc-2.44/sysdeps/unix/sysv/linux/renameat2.c
echo '2870bbc391be23a46a8668d313b39e0500ada5164a9004fc8ffd45cc91673a2c  renameat2.c' | sha256sum --check --strict
cd coreutils-9.12
sha256sum --check --strict <<'HASHES'
9ed17419dfab1f0f7863b4d8b3a245fd79eba5bc13fdd46d729d83fb27b5e501  src/copy.c
b86fdc0941c4963c04c866904e14fa5793c453b4b7aa676c25844be55cd655da  src/mv.c
588e9d508347e2fe3d408799dda44aa772dc4cb34e9284d549d00e25ad80f689  src/unlink.c
9399dde0d560d13828be710c51a57d34ad5db3779f49693ffa9a1df79b1bb9d7  lib/renameatu.c
HASHES
grep -Fqx '    mv -T --exchange --no-copy -- "$vendor" "$program" || return 1' "$2"
grep -Fqx '    if ! unlink -- "$staged" || ! sync -- "${directory:-/}"; then' "$2"
grep -Fqx '  {"exchange", no_argument, NULL, EXCHANGE_OPTION},' src/mv.c
grep -Fqx '  {"no-copy", no_argument, NULL, NO_COPY_OPTION},' src/mv.c
{
  sed -n '23,43p' ../renameat2.c
  # No RENAME_SWAP on Linux. Forbid gnulib's other-flag fallback bodies.
  sed -n '105,138p;139p;142p' lib/renameatu.c
  echo 'forbidden(); return -1;'
  sed -n '159,165p' lib/renameatu.c
  echo '#endif'
  echo 'forbidden(); return -1; }'
  sed -n '1614,1625p;1635p;1641,1651p;1745p;2137,2175p;2182,2200p;2217,2218p;2254,2255p' src/copy.c
  echo '} forbidden(); return false; }'
  sed -n '2791,2796p;2809,2815p' src/copy.c
  sed -n '168,229p' src/mv.c
  echo 'forbidden();'
  sed -n '241,244p' src/mv.c
  echo 'static int installed_mv(int argc, char **argv) {'
  echo 'int optind = 5; struct cp_options x = {0}; struct cp_options *p = &x;'
  sed -n '2838p' src/copy.c | sed 's/x->/p->/'
  sed -n '133p;142p;158p' src/mv.c | sed 's/x->/p->/'
  sed -n '350,351p;405p;391p;394p;439,440p;455,466p' src/mv.c
  echo 'else forbidden();'
  sed -n '543,544p' src/mv.c
  echo 'forbidden();'
  sed -n '566,573p' src/mv.c
  echo 'static int installed_unlink(int argc, char **argv) { int optind = 2;'
  sed -n '70,86p' src/unlink.c
} > exchange.inc
cp -- "$3" installer-exchange.c
for route in syscall glibc glibc-no-assumed-renameat2; do
  case $route in
    syscall) flags=(-DHAVE_WORKING_RENAMEAT2=0) ;;
    glibc) flags=(-DHAVE_WORKING_RENAMEAT2=1 -D__ASSUME_RENAMEAT2=1) ;;
    glibc-no-assumed-renameat2) flags=(-DHAVE_WORKING_RENAMEAT2=1) ;;
  esac
  cbmc installer-exchange.c "${flags[@]}" \
    --function main --bounds-check --pointer-check --unwinding-assertions
done
