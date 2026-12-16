#!/usr/bin/env bash
set -euo pipefail
work=$1
results=$2
cd -- "$work"

tests=$VERIFICATION/tests
hook=$SOURCE/nix/install-adjacent-wrapper.sh
{
    bash "$tests/installer-sync.sh" "$COREUTILS_SOURCE" "$hook" "$tests/installer-sync.c"
    bash "$tests/installer-link.sh" "$COREUTILS_SOURCE" "$hook" "$tests/installer-link.c"
    bash "$tests/installer-admission.sh" "$INSTALLER_BASH_SOURCE" "$hook" "$tests/installer-admission.c"
    bash "$tests/installer-cleanup.sh" "$COREUTILS_SOURCE" "$hook" "$tests/installer-cleanup.c" "$INSTALLER_BASH_SOURCE"
    bash "$tests/installer-stage.sh" "$COREUTILS_SOURCE" "$hook" "$tests/installer-allocation.c" "$tests/installer-copy.c" "$INSTALLER_BASH_SOURCE"
    bash "$tests/installer-exchange.sh" "$COREUTILS_SOURCE" "$hook" "$tests/installer-exchange.c" "$GLIBC_SOURCE"
} 2>&1 | tee "$results/installer-commands.txt"

RUSTFLAGS='--edition=2024 --cfg=feature="wrapper"' kani \
    --target-dir "$work/standalone" -Z unstable-options --export-json "$results/standalone.json" \
    --output-format terse --solver kissat "$SOURCE/proof/kani.rs"

# The ABI harness executables link separate C models. Keep them out of the
# production manifest and out of each other's address space.
binaries=(exit_status archive_fields check_sigwaitinfo signal_restore caller_state positioned_io check_direct_close check_elf_allocation)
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
    --export-json "$results/dependencies.json" --solver kissat --output-format terse --jobs 2 \
    --cbmc-args --unwindset memcmp.0:9
kani-driver kani --bin verify-archive-fields -Z stubbing -Z unstable-options \
    --export-json "$results/archive-fields.json" --solver kissat --output-format terse
for file in "${binaries[@]}"; do
    [[ $file != archive_fields ]] || continue
    boundary=${file#check_}
    kani-driver kani --bin "verify-${boundary//_/-}" --features wrapper -Z stubbing -Z c-ffi \
        -Z unstable-options --c-lib "proof/$boundary.c" --export-json "$results/${boundary//_/-}.json" \
        --solver kissat --output-format terse
done
jq -se --slurpfile expected "$VERIFICATION/kani-cases.json" -f "$VERIFICATION/kani-results.jq" "$results"/*.json
