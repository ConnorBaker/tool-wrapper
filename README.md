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
an open regular file without append mode. Positioned edits preserve the seek
position. [File and alias requirements](docs/io-model.md#artifact-descriptors)

## Source layout

| Area | Source |
| --- | --- |
| Byte edits, path maps, store references and quoting | [Edits](src/byte_edits.rs) · [Maps](src/path_prefix_map.rs) · [Store](src/nix_store.rs) · [Quoting](src/quoting.rs) |
| ELF edits, archive traversal and normalization | [Artifacts](src/artifact.rs) · [Archives](src/archive.rs) |
| Input staging, direct editing, and publication | [Files](src/files.rs) · [Outputs](src/output.rs) |
| Argument expansion and directory leases | [Responses](src/response.rs) · [Scratch](src/scratch.rs) |
| Command execution and supervision | [Process](src/process.rs) · [Shim](src/bin/tool-wrapper.rs) |

The [proof directory](proof/README.md) groups Verus proofs, Kani harnesses
and platform contracts by capability. [Verus](proof/lib.rs) imports the
production modules from `src/`. The [Kani runner](verification/check-kani.sh)
and [process tests](verification/check-process.sh) live in `verification/`.
The [Nix recipes](nix/) select tools and package the suites.

## Tests

Run these on Linux.

```sh
cargo test --locked --lib
cargo test --locked --all-features --all-targets
```

Cargo tests do not run the formal or process suites. See
[what each suite checks](docs/verification.md#choice-of-verifier) and
[how to run all four with Nix](docs/verification.md#build-selection).

## Documentation

| Document | Use it to |
| --- | --- |
| [Wrapper guide](docs/wrappers.md) | Set up an adapter and find examples. |
| [Domain laws](docs/design.md#domain-laws) | Determine what callers can observe. |
| [Platform contracts](docs/io-model.md) | Check assumptions about Linux and dependencies. |
| [Verification inventory](docs/verification.md#work-status-and-next-steps) | Trace laws to production code, proofs, and open obligations. |
| [API index](docs/public-coverage.md) | Look up evidence by public symbol. |
| [Architecture decision](docs/architecture-comparison.md#decision-pause-the-migration-search) | See why the rewrite search stopped and what would justify reopening it. |
| [Historical measurements](docs/measurements.md) | Compare revisions, solver costs and runs against pinned consumers. |
