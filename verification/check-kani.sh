#!/usr/bin/env bash
set -euo pipefail
work=$1
results=$2
cd -- "$work"

jobs=${NIX_BUILD_CORES:-2}
if [[ $jobs == 0 ]]; then
    jobs=2
fi
export CARGO_BUILD_JOBS="$jobs"

RUSTFLAGS='--edition=2024 --cfg=feature="wrapper"' kani \
    --target-dir "$work/standalone" -Z unstable-options --export-json "$results/standalone.json" \
    --output-format terse --solver kissat "$SOURCE/proof/kani.rs"

# The ABI harness executables link separate C models. Keep them out of the
# production manifest and out of each other's address space.
binaries=(exit_status check_sigwaitinfo signal_restore caller_state positioned_io check_direct_close check_elf_allocation)
export CARGO_HOME="$work/cargo-home"
mkdir .cargo
cat "$SOURCE/Cargo.toml" > Cargo.toml
for file in "${binaries[@]}"; do
    name=${file#check_}
    printf '\n[[bin]]\nname = "verify-%s"\npath = "proof/%s.rs"\n' "${name//_/-}" "$file" >> Cargo.toml
done
cp "$SOURCE/Cargo.lock" Cargo.lock
ln -s "$SOURCE/src" "$SOURCE/proof" "$SOURCE/examples" .
cat > .cargo/config.toml <<TOML
[net]
offline = true
[source.crates-io]
replace-with = "vendored"
[source.vendored]
directory = "$VENDOR"
TOML
kani-driver kani --lib --features publish -Z stubbing -Z unstable-options \
    --export-json "$results/dependencies.json" --solver kissat --output-format terse --jobs "$jobs" \
    --cbmc-args --unwindset memcmp.0:9
for file in "${binaries[@]}"; do
    boundary=${file#check_}
    kani-driver kani --bin "verify-${boundary//_/-}" --features wrapper -Z stubbing -Z c-ffi \
        -Z unstable-options --c-lib "proof/$boundary.c" --export-json "$results/${boundary//_/-}.json" \
        --solver kissat --output-format terse
done
jq -se --slurpfile expected "$VERIFICATION/kani-cases.json" -f "$VERIFICATION/kani-results.jq" "$results"/*.json
