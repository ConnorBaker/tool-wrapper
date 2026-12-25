#!/usr/bin/env bash
set -euo pipefail

if (( $# > 1 )); then
    echo 'usage: verification/check-kani.sh [OUTPUT]' >&2
    exit 2
fi

verification=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
source=$(cd -- "$verification/.." && pwd)
vendor=${VENDOR:?run in the Nix development shell}
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir -p -- "${1:-$work/results}"
results=$(cd -- "${1:-$work/results}" && pwd)
cd -- "$work"

jobs=${NIX_BUILD_CORES:-2}
if [[ $jobs == 0 ]]; then
    jobs=2
fi
export CARGO_BUILD_JOBS="$jobs"
reports=$work/reports
mkdir "$reports"

check_report() {
    local report="$reports/$1.json"
    cp -- "$report" "$results/"
    jq -se -f "$verification/kani-results.jq" "$report" >/dev/null
}

RUSTFLAGS='--edition=2024 --cfg=feature="wrapper"' kani \
    --target-dir "$work/standalone" -Z unstable-options --export-json "$reports/standalone.json" \
    --output-format terse --solver kissat "$source/proof/kani.rs"
check_report standalone

export CARGO_HOME="$work/cargo-home"
mkdir .cargo
cat > .cargo/config.toml <<TOML
[net]
offline = true
[source.crates-io]
replace-with = "vendored"
[source.vendored]
directory = "$vendor"
TOML
# ABI executables need separate links because their C models replace some of
# the same symbols. This temporary manifest only adds binary target metadata.
binaries=(exit_status check_sigwaitinfo signal_restore caller_state positioned_io check_direct_close check_elf_allocation check_publication_sync)
mkdir abi
cd abi
cat "$source/Cargo.toml" > Cargo.toml
cp "$source/Cargo.lock" .
ln -s "$source/src" "$source/proof" "$source/examples" .
for file in "${binaries[@]}"; do
    name=${file#check_}
    printf '\n[[bin]]\nname = "verify-%s"\npath = "proof/platform/abi/%s.rs"\n' "${name//_/-}" "$file" >> Cargo.toml
done
for file in "${binaries[@]}"; do
    boundary=${file#check_}
    features=wrapper
    if [[ $boundary == publication_sync ]]; then features=publish; fi
    cargo kani --target-dir "$work/abi/target" --bin "verify-${boundary//_/-}" --features "$features" \
        -Z stubbing -Z c-ffi -Z unstable-options --c-lib "proof/platform/abi/$boundary.c" \
        --export-json "$reports/$boundary.json" --solver kissat --output-format terse
    check_report "$boundary"
done

cd -- "$work"
cargo kani --manifest-path "$source/Cargo.toml" --lib --features publish -Z stubbing -Z unstable-options \
    --target-dir "$work/target" --export-json "$reports/library.json" --output-format terse --jobs "$jobs" \
    --cbmc-args --unwindset memcmp.0:9
check_report library
