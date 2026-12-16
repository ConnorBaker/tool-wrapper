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
reports=$work/reports
mkdir "$reports"

check_report() {
    local report="$reports/$1.json"
    cp -- "$report" "$results/"
    jq -se -f "$VERIFICATION/kani-results.jq" "$report" >/dev/null
}

RUSTFLAGS='--edition=2024 --cfg=feature="wrapper"' kani \
    --target-dir "$work/standalone" -Z unstable-options --export-json "$reports/standalone.json" \
    --output-format terse --solver kissat "$SOURCE/proof/kani.rs"
check_report standalone

export CARGO_HOME="$work/cargo-home"
mkdir .cargo
cat > .cargo/config.toml <<TOML
[net]
offline = true
[source.crates-io]
replace-with = "vendored"
[source.vendored]
directory = "$VENDOR"
TOML
# ABI executables need separate links because their C models replace some of
# the same symbols. This temporary manifest only adds binary target metadata.
binaries=(exit_status check_sigwaitinfo signal_restore caller_state positioned_io check_direct_close check_elf_allocation)
mkdir abi
cd abi
cat "$SOURCE/Cargo.toml" > Cargo.toml
cp "$SOURCE/Cargo.lock" .
ln -s "$SOURCE/src" "$SOURCE/proof" "$SOURCE/examples" .
for file in "${binaries[@]}"; do
    name=${file#check_}
    printf '\n[[bin]]\nname = "verify-%s"\npath = "proof/%s.rs"\n' "${name//_/-}" "$file" >> Cargo.toml
done
for file in "${binaries[@]}"; do
    boundary=${file#check_}
    kani-driver kani --bin "verify-${boundary//_/-}" --features wrapper -Z stubbing -Z c-ffi \
        -Z unstable-options --c-lib "proof/$boundary.c" --export-json "$reports/$boundary.json" \
        --solver kissat --output-format terse
    check_report "$boundary"
done

cd -- "$work"
kani-driver kani --manifest-path "$SOURCE/Cargo.toml" --lib --features publish -Z stubbing -Z unstable-options \
    --target-dir "$work/target" --export-json "$reports/library.json" --output-format terse --jobs "$jobs" \
    --cbmc-args --unwindset memcmp.0:9
check_report library
