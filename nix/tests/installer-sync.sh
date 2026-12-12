# Take the complete single-operand sync implementation from the pinned utility.
# getopt_long returned -1 on -- with the one quoted operand remaining.
set -eu
tar -xJf "$1" coreutils-9.12/src/sync.c
src=coreutils-9.12/src/sync.c
echo "813102634559d632c66ddb9bc41b818e187783695b20274c2ce8db9e13ed4a5c  $src" | sha256sum --check --strict
test "$(grep -Fo 'sync -- "$staged"' "$2" | wc -l)" -eq 1
test "$(grep -Fo 'sync -- "${directory:-/}"' "$2" | wc -l)" -eq 2
{
  sed -n '38,44p;87,164p' "$src"
  echo 'static int installed_sync(int argc, char **argv) { int optind = 2;'
  sed -n '169,170p;203,231p' "$src"
} > sync.inc
cp -- "$3" installer-sync.c
cbmc installer-sync.c --function main --unwind 2 --unwinding-assertions --bounds-check --pointer-check
