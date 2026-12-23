# tool-wrapper

Rust library and shim for Linux executables. Forward or supervise a command,
stage anonymous inputs, rewrite response files, lease scratch space, and
edit or publish its outputs.

## Build with Nix

- `nix build` builds the static musl shim on AArch64 or x86-64 Linux.
- `nix develop` provides Nixpkgs Rust, the pinned verifiers and Git hooks.
- `nix fmt` formats the tree.

## Wrap an executable

Build the pass-through shim with Rust 1.98 or newer.

```sh
cargo build --locked --release --features wrapper --bin tool-wrapper
```

In the staged install tree, put the shim at `bin/my-tool` and the original
at `bin/.my-tool-wrapped`. The shim replaces itself with the original and
forwards arguments byte for byte.

To inspect arguments, supervise the child, or edit its output, define an
adapter in Rust and enable the `wrapper` feature on the dependency.

```toml
[dependencies]
tool-wrapper = { path = "../tool-wrapper", features = ["wrapper"] }
```

Use `wrap_tool!` at the entry point. The `wrapper` feature enables the shim
and Linux process and descriptor APIs. The `publish` feature adds atomic
publication of fresh output files. [Adapter APIs, setup hook, and examples](docs/wrappers.md)

## Edit artifacts directly

Use default features for byte-preserving path prefix maps, edits to named
uncompressed sections in little-endian ELF64, and date and ownership
normalization for regular and thin `ar` archives. Use `Artifact::file` to borrow
an open regular file. Positioned edits preserve the seek position.

## Source layout

| Area | Source |
| --- | --- |
| ELF and byte edits, archive traversal and normalization | [Artifacts](src/artifact.rs) · [Archives](src/archive.rs) |
| Input staging, direct editing, and publication | [Files](src/files.rs) · [Outputs](src/output.rs) |
| Argument expansion and directory leases | [Responses](src/response.rs) · [Scratch](src/scratch.rs) |
| Command execution and supervision | [Process](src/process.rs) · [Shim](src/bin/tool-wrapper.rs) |

## Tests

Run these on Linux.

```sh
cargo test --locked --lib
cargo test --locked --all-features --all-targets
```

Run [formal verification](docs/verification.md#choice-of-verifier) separately
from the build.

## Documentation

| Document | Use it to |
| --- | --- |
| [Wrapper guide](docs/wrappers.md) | Set up an adapter and find examples. |
| [Domain laws](docs/design.md#domain-laws) | Determine what callers can observe. |
| [Platform contracts](docs/io-model.md) | Check assumptions about Linux and dependencies. |
| [Verification inventory](docs/verification.md#work-status-and-next-steps) | Trace laws to production code, proofs, and open obligations. |
| [API index](docs/public-coverage.md) | Look up evidence by public symbol. |
