# tool-wrapper

A Rust library and binary for wrapping Linux executables. It provides direct
execution, optional child supervision, anonymous inputs, response-file replay,
locked scratch directories, and post-run artifact editing. The library can
wrap any tool that fits the adjacent-executable layout.

## Build with Nix

Run `nix build` to build the generic `tool-wrapper` shim as a static musl
executable on aarch64 or x86-64 Linux.

Use `nix develop` for the Rust toolchain and Git hooks, `nix fmt` for Nix
and Rust formatting, and `nix flake check` for Nix lints, wrapper tests,
Clippy across all feature configurations, rustdoc with warnings denied,
Verus proofs, and Kani model checking of Linux wait-status decoding,
signal setup, receipt and restoration, wrapper exit behavior, command and response-file ownership,
file coordinates, and selected operations in the pinned `object` and `rustix` crates.
The [domain laws](./docs/design.md#domain-laws) define the observations a caller can rely on. The [verification inventory](./docs/verification.md#work-status-and-next-steps) links those laws to production code, proof obligations and native evidence.
The Rust check requires public API docs, including error and panic contracts,
and checks for unused dependencies on the library target.

## Wrap an executable

Build the pass-through shim with Rust 1.98 or newer.

```sh
cargo build --locked --release --features wrapper --bin tool-wrapper
```

In your staged install tree, use the public name for the shim and
`.<name>-wrapped` for the original executable. For example, install the shim
as `bin/my-tool` and the executable as `bin/.my-tool-wrapped`. The shim
replaces itself with the executable and forwards arguments byte for byte.

To inspect arguments, supervise the child, or edit its output, define an
adapter in Rust and enable the `wrapper` feature on the dependency.

```toml
[dependencies]
tool-wrapper = { path = "../tool-wrapper", features = ["wrapper"] }
```

Call [`wrap_tool!`](./src/lib.rs) in the adapter's entry point and choose
`Tool::exec`, `Tool::run_command`, or `Tool::edit_output` according to what the tool
needs. The [wrapper guide](./docs/wrappers.md) covers process semantics and
the Nix setup hook for installing shims.

The `wrapper` feature enables the shim binary and the Linux process and
descriptor APIs, which use `libc` and `rustix`. The `publish` feature adds
atomic publication of fresh output files, using `tempfile` to stage each
file in a private directory on the destination filesystem.

## Edit artifacts directly

Use `tool-wrapper` with default features for byte-preserving path prefix
maps, in-place edits to named, uncompressed sections in little-endian ELF64,
and normalization of regular and thin `ar` archive dates and ownership. The
artifact APIs run on Unix and accept mutable byte slices or open files.

## Tests

Run these on Linux.

```sh
cargo test --locked --lib
cargo test --locked --all-features --all-targets
```

The proof checks exercise production Rust and run on both Linux systems
supported by the flake. The inventory covers the shipped pass-through binary,
supervised commands, response files, descriptor ownership and file edits.
It links each guarantee to its proof or native fixture and names the remaining
runtime and vendor assumptions.
[Work status and next steps](./docs/verification.md#work-status-and-next-steps)
[Process lifecycle coverage](./docs/verification.md#process-lifecycle)
[Proof scope and commands](./docs/verification.md)
