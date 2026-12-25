# Proof directory

Start with the [domain law](../docs/design.md#domain-laws) or a
[public symbol](../docs/public-coverage.md). The [verification inventory](../docs/verification.md#work-status-and-next-steps)
connects each law to the production operation, its checks and the assumptions
that remain. This directory groups the proof files by the operation they
support, not by verifier.

| Directory | Where to start |
| --- | --- |
| [archive](archive/) | [Thin member delivery](archive/archive_thin_api.rs) and [metadata normalization](archive/archive_normal_form.rs) |
| [artifact](artifact/) | [Descriptor admission](artifact/native_artifact.rs), [positioned writes](artifact/artifact_exact_write.rs) and [ELF section edits](artifact/elf_wire_admission.rs) |
| [files](files/) | [Public file helpers](files/public_files.rs), [regular reads](files/response_open.rs), [input staging](files/response_stage.rs) and [direct editing](files/public_producer_direct.rs) |
| [response](response/) | [Recursive walk](response/response_walker.rs), [GNU expansion](response/gnu_expansion.rs) and [owner retirement](response/response_owners.rs) |
| [process](process/) | [Entry](process/library_entry.rs), [direct exec](process/public_exec.rs), [parent launch](process/native_parent.rs), [supervision](process/native_child.rs) and [producer completion](process/native_completion.rs) |
| [scratch](scratch/) | [Lease acquisition](scratch/scratch_acquire.rs), [release](scratch/scratch_lease.rs) and [recursive removal](scratch/scratch_tree.rs) |
| [output](output/) | [Public publication](output/public_publication.rs), [reservation](output/native_reservation.rs) and [commit and cleanup](output/publication_commit.rs) |
| [platform](platform/) | Shared [directory state](platform/native_directory.rs), [Unix command storage](platform/std_command.rs), [signal operations](platform/raw_signals.rs) and [ABI harnesses](platform/abi/) |

## How the files enter a check

* **Verus:** [lib.rs](lib.rs) is the [proof crate](Cargo.toml) root.
  Its `#[path]` declarations and `verified_modules!` list select the Rust
  modules, including production code in [src](../src/). The directories
  do not add Rust module levels. For example, `crate::response_walker`
  [includes](response/response_walker.rs) the [production walker](../src/response/walker.rs).
* **Kani:** [check-kani.sh](../verification/check-kani.sh) checks the
  [standalone root](kani.rs), links each [ABI executable](platform/abi/)
  with its own C model, then checks the library. Library harnesses enter
  through `#[cfg(kani)]` in production modules, for example
  [response](../src/response.rs) imports the [loader harness](response/response_loader.rs).
* **Native checks:** the [linked startup probe](../verification/tests/linked-startup.rs)
  and [musl startup proof](process/musl_startup.rs) share the
  [initializer table](process/initializer_table.rs). The [native recipe](../nix/native-tests.nix)
  selects that file separately from the [formal suites](../nix/verification.nix).

See [how to run the suites](../docs/verification.md#build-selection) and
[which observations depend on external contracts](../docs/io-model.md).
