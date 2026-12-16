#!/usr/bin/env bash
set -euo pipefail
cd -- "$1"
mkdir expressions
python3 "$VERIFICATION/tests/installer-compare.py" "$DIFFUTILS_SOURCE" expressions "$SOURCE/nix/install-adjacent-wrapper.sh"
cc -x c -std=gnu11 -c -o abi.o - <<'C'
#include <limits.h>
#include <signal.h>
#include <stdint.h>
#include <sys/types.h>
_Static_assert(sizeof (void *) == 8 && CHAR_BIT == 8 && INT_MAX == 2147483647, "word");
_Static_assert(sizeof (off_t) == 8 && SSIZE_MAX == INT64_MAX && SA_RESTART, "read");
C
export INSTALLER_CMP="$PWD/expressions"
"${VERUS_BIN:-verus}" --crate-type lib --edition 2024 --no-cheating "$SOURCE/proof/installer_compare.rs"
