#!/usr/bin/env bash
set -euo pipefail

VERIFICATION=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
SOURCE=$(cd -- "$VERIFICATION/.." && pwd)
export VERIFICATION SOURCE

usage() {
    echo 'usage: verification/check.sh {verus|kani} [OUTPUT]' >&2
    exit 2
}

command=${1:-}
case "$command" in
    verus|kani) ;;
    *) usage ;;
esac
(( $# <= 2 )) || usage
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
if (( $# == 2 )); then
    mkdir -p -- "$2"
    results=$(cd -- "$2" && pwd)
else
    results=$work/results
    mkdir -- "$results"
fi

case "$command" in
    verus)
        export PATH="${VERUS_TOOLCHAIN:?set VERUS_TOOLCHAIN}/bin:$PATH"
        export VERUS_USE_RUSTUP=0
        cd "$work"
        "${VERUS_BIN:-verus}" --crate-type lib --edition 2024 --no-cheating "$SOURCE/proof/lib.rs" 2>&1 |
            tee "$results/verus.txt"
        ;;
    kani)
        export PATH="${KANI_BIN:?set KANI_BIN}:${KANI_TOOLCHAIN:?set KANI_TOOLCHAIN}/bin:$PATH"
        bash "$VERIFICATION/check-kani.sh" "$work" "$results"
        ;;
esac
