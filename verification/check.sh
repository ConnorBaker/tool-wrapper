#!/usr/bin/env bash
set -euo pipefail

VERIFICATION=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
SOURCE=$(cd -- "$VERIFICATION/.." && pwd)
export VERIFICATION SOURCE

usage() {
    echo 'usage: verification/check.sh {verus|kani|prepare} [OUTPUT]' >&2
    exit 2
}

command=${1:-}
case "$command" in
    verus|kani|prepare) ;;
    *) usage ;;
esac
(( $# <= 2 )) || usage
if [[ $command == prepare && $# != 2 ]]; then
    usage
fi

work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
if (( $# == 2 )); then
    mkdir -p -- "$2"
    results=$(cd -- "$2" && pwd)
else
    results=$work/results
    mkdir -- "$results"
fi

project() (
    out=$2
    TMPDIR=$(mktemp -d "$work/projection.XXXXXXXX")
    export out TMPDIR
    cd "$TMPDIR"
    # The recipes use GNU text tools. Some intentionally take a prefix of a
    # pipe, so use the same pipeline behavior as the original build recipes.
    bash -e "$VERIFICATION/projections/$1.sh"
)

pins() {
    export RUST_SOURCE=$work/rust-source
    project rust-sources "$RUST_SOURCE"
}

prepare() {
    local destination=$1 variable recipe
    pins
    mkdir -p -- "$destination"
    while read -r variable recipe; do
        printf 'Preparing %s\n' "$recipe" >&2
        project "$recipe" "$destination/$recipe"
        export "$variable=$destination/$recipe"
    done < "$VERIFICATION/verus-inputs"
}

case "$command" in
    prepare) prepare "$results" ;;
    verus)
        export PATH="${VERUS_TOOLCHAIN:?set VERUS_TOOLCHAIN}/bin:$PATH"
        export VERUS_USE_RUSTUP=0
        prepare "$work/inputs"
        bash "$VERIFICATION/installer-verus.sh" "$work" | tee "$results/installer-verus.txt"
        cd "$work"
        "${VERUS_BIN:-verus}" --cfg pinned_archive --cfg pinned_elf --cfg pinned_response \
            --crate-type lib --edition 2024 --no-cheating "$SOURCE/proof/lib.rs" 2>&1 |
            tee "$results/verus.txt"
        ;;
    kani)
        export PATH="${KANI_BIN:?set KANI_BIN}:${KANI_TOOLCHAIN:?set KANI_TOOLCHAIN}/bin:$PATH"
        pins
        project archive-fields "$work/archive-fields"
        export OBJECT_ARCHIVE_FIELDS=$work/archive-fields
        bash "$VERIFICATION/check-kani.sh" "$work" "$results"
        ;;
esac
