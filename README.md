# tool-wrapper

A Rust library and binary for wrapping Linux executables. It provides direct
execution, optional child supervision, anonymous inputs, response-file replay,
locked scratch directories, and post-run artifact editing. The library can
wrap any tool that fits the adjacent-executable layout.

## Build with Nix

Run `nix build` to build the generic `tool-wrapper` shim as a static musl
executable on aarch64 or x86-64 Linux.

Use `nix develop` for the Rust and verification toolchains and Git hooks, and
`nix fmt` for formatting. Run verification separately from the build with
`verification/check.sh verus` or `verification/check.sh kani` in the development shell.
Nix can also build a result for each [out-of-band test](docs/verification.md#choice-of-verifier).
The [domain laws](docs/design.md#domain-laws) describe what callers can
observe. The [verification inventory](docs/verification.md#work-status-and-next-steps)
links each law to the code and records outstanding obligations.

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

## Source layout

- [Artifact and archive editing](src/artifact.rs) owns the byte edits. The
  [archive module](src/archive.rs) drives archive traversal over `object` readers.
- [Files](src/files.rs) stages inputs and admits regular files for reading.
  [Generated outputs](src/files/generated.rs) joins the direct-edit law to
  native file operations. [Publication](src/output.rs) owns the separate
  staging and rename protocol.
- [Response arguments](src/response.rs) follows and rewrites tool-specific
  argument files. [Scratch directories](src/scratch.rs) manages filesystem
  leases that can outlive the launching process.
- [Process](src/process.rs) exposes tool commands and reports. Its
  [exec adapter](src/process/exec.rs) builds and replaces an image. Its
  [Linux adapter](src/process/linux.rs) binds supervision to child handles,
  process groups, signal state and waits. The [shim](src/bin/tool-wrapper.rs)
  calls the library entry point.
- [Production connections](docs/production-connections.md) maps these paths to
  shared Rust proof bodies, boundary models in `proof/` and drivers in `verification/`.

## Tests

Run these on Linux.

```sh
cargo test --locked --lib
cargo test --locked --all-features --all-targets
```

Find an entry point in the [public API index](docs/public-coverage.md).
The [verification guide](docs/verification.md) explains how to run the
proofs and which guarantees depend on [Linux and caller behavior](docs/io-model.md).
