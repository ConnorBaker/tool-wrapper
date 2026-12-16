# Production connections

Use the [public API index](public-coverage.md) to find the checked behavior
and the [verification inventory](verification.md#work-status-and-next-steps)
for its laws and distinguishing checks. This map records how the maintained
gates get from production code to that evidence. It covers the base library,
`wrapper`, `publish`, the shipped static shim and the adjacent installer.

**Source** means the proof includes Rust from the production tree or uses a
projection from the named extractor. A projection can replace operations
with their contracts. Its presence means the gate runs it. Whole-body
correspondence across each projection is an [open audit](#audit).
**Native**, **MIR**, **linked image** and **bounded** describe evidence for
the exercised cases or inspected artifacts. The [external contracts](verification.md#obligations-by-owner)
apply throughout.

## Base library

| Production route | Maintained connection |
| --- | --- |
| Archive open, physical headers, members, thin paths and metadata normalization | Source through [reader and hashing](../verification/projections/archive-api.sh), [metadata writes](../verification/projections/archive-metadata.sh) and [pinned object branches](../verification/projections/archive-fields.sh). Bounded [archive fields](../proof/archive_fields.rs) and [borrow origins](../proof/kani_object.rs). |
| Artifact admission, length, positioned reads and writes, byte rewrites and ELF probing | Source through [read](../verification/projections/artifact-read.sh), [complete rewrite adapters](../verification/projections/artifact-mutation.sh) and [exact transfer](../verification/projections/exact-read.sh). Bounded [positioned I/O](../proof/positioned_io.rs). |
| ELF admission, object headers, row positions, slice and cache identity, ordered callbacks and writes | Source through [editor](../verification/projections/elf-editor.sh), [object fields](../verification/projections/elf-fields.sh) and [OnceCell](../verification/projections/once-cell.sh), and the artifact transfer route above. Bounded [allocation](../proof/elf_allocation.rs) and [object offsets](../proof/object_elf.rs). |
| Byte edits, quoting, Nix store recognition and replacement, prefix maps and environment snapshots | Source in [splicing](../src/byte_edits.rs), [quoting](../src/quoting.rs) and [blanking](../src/nix_store/blank.rs), through [public values](../verification/projections/public-values.sh) and [positioned scanning](../verification/projections/store-scan.sh). |
| Shared byte search and CPU feature selection | Source through [portable and selected SIMD paths](../verification/projections/memchr-search.sh), under the [CPU contract](io-model.md#startup). |

## Wrapper files and response arguments

| Production route | Maintained connection |
| --- | --- |
| Paths, cwd mapping, metadata identity, procfs names and anonymous files | Source through [public files](../verification/projections/public-files.sh), [regular file adapter](../verification/projections/response-open.sh) and [native path status](../verification/projections/native-path-status.sh). Native [descriptor effects](../verification/tests/descriptor_effects.py). |
| Input staging, duplicate and retained owners, attached hooks and final release | Source through [staging](../verification/projections/response-stage.sh), [public exec](../verification/projections/public-exec.sh), [runtime](../verification/projections/process-runtime.sh) and [Arc](../verification/projections/native-arc.sh). Bounded [hooks and drops](../proof/kani.rs). |
| Regular reads, size and budget, response visit and rewrite, GNU replay, option and error reports | Source through [open](../verification/projections/response-open.sh), [stream reads](../verification/projections/response-stream.sh), [walker and grammar](../verification/projections/response-walker.sh) and [diagnostics](../proof/response_diagnostic.rs). Native [GNU](../verification/tests/response.py) and [Clang](../verification/tests/clang_config.py) fixtures. |
| Scratch ID, acquisition, marker, locking, directory walk, release and drop | Source in [ID framing](../src/scratch/stable_id.rs) and through [scratch lease](../verification/projections/scratch-lease.sh), [directory stream](../verification/projections/native-dirstream.sh), [fdopendir](../verification/projections/native-fdopendir.sh), [native path status](../verification/projections/native-path-status.sh) and [unlink](../verification/projections/native-unlink.sh). [MIR and native unwind](../nix/directory-unwind.nix). |

## Commands and the static executable

| Production route | Maintained connection |
| --- | --- |
| Library macro, launcher and standalone entry, original arguments and startup errors | Source and complete macro comparison through [library entry](../verification/projections/library-entry.sh), [argument and executable path](../verification/projections/process-runtime.sh) and [native diagnostic](../verification/projections/native-diagnostic.sh). Native [startup hooks](../verification/tests/startup_hooks.py). |
| Static shim, startup capture and caller-state restoration | Source through [runtime](../verification/projections/process-runtime.sh), [musl startup](../verification/projections/musl-startup.sh), [invocation](../verification/projections/native-invocation.sh), [raw signals](../verification/projections/raw-signals.sh) and [static exit](../verification/projections/static-exit.sh). [Linked image](../verification/tests/linked-startup.rs) uses unstripped symbols from the same link. Bounded [caller state](../proof/caller_state.rs). [Descriptor adapter check](verification.md#checked-adapter-bodies). |
| Tool construction, prepared arguments, direct `forward` and `exec`, and returning failure | Source through [public exec](../verification/projections/public-exec.sh), [runtime and std command](../verification/projections/process-runtime.sh), [execvp](../verification/projections/execvp.sh) and [diagnostics](../verification/projections/native-diagnostic.sh). Native [inherited environment and lookup](../verification/tests/inherited-environment.py). |
| Supervised spawn, process group, stdio protection, ordered child hooks and private error channel | Source through [parent](../verification/projections/native-parent.sh), [group](../verification/projections/native-group.sh), [getpgrp](../verification/projections/native-getpgrp.sh), [pipes](../verification/projections/native-pipes.sh), [pre-exec and launch channel](../verification/projections/pre-exec.sh) and [fork mask](../verification/projections/fork-mask.sh). Native [supervision](../verification/tests/supervision.py) and [credentials](../verification/tests/credential_setup.py). [Group adapter checks](verification.md#checked-adapter-bodies). |
| Signal setup and restoration, receive, forwarding, stop, wait and cleanup | Source through [signals](../verification/projections/native-signals.sh), [raw signal ABI](../verification/projections/raw-signals.sh), [child](../verification/projections/native-child.sh), [delivery](../verification/projections/native-delivery.sh), [forwarding](../verification/projections/native-forward.sh), [stop](../verification/projections/native-stop.sh) and [wait](../verification/projections/native-wait.sh). Bounded [signal restore](../proof/signal_restore.rs) and [receipt](../proof/sigwaitinfo.rs). Native [lifecycle](../verification/tests/process_lifecycle.py). |
| Run reports, exit status, failure diagnostics and producer authorization | Source through [CLI report](../verification/projections/report-cli.sh), [producer](../verification/projections/public-producer.sh), [signal exit](../proof/native_exit_signal.rs) and [diagnostics](../verification/projections/native-diagnostic.sh). Bounded [exit status](../proof/exit_status.rs) and [callback eligibility](../proof/completion_kani.rs). |

## Output editing and publication

| Production route | Maintained connection |
| --- | --- |
| Direct output edits, generated files, descriptor close and failure cleanup | Source through [producer](../verification/projections/public-producer.sh), [public values and error formatting](../verification/projections/public-values.sh), [publication adapters](../verification/projections/public-publication.sh), [path status](../verification/projections/native-path-status.sh) and [unlink](../verification/projections/native-unlink.sh). Bounded [direct close](../proof/direct_close.rs), [MIR](../verification/tests/editor-unwind.py) and native [producer effects](../verification/tests/producer_effects.py). |
| Staged output reservation, edit, sync, rename, reports and cleanup | Source through [publication](../verification/projections/public-publication.sh), [reservation](../verification/projections/native-reservation.sh), [commit](../verification/projections/native-commit.sh), [path status](../verification/projections/native-path-status.sh) and [unlink](../verification/projections/native-unlink.sh). Bounded [publication](../proof/native_publication.rs), [MIR](../verification/tests/editor-unwind.py) and native [producer effects](../verification/tests/producer_effects.py). |

## Adjacent installer

The [installed hook](../nix/install-adjacent-wrapper.sh) is packaged by
[the flake](../flake.nix). The process gate compares the installed hook
against the proof input, checks the loaded function and utility bindings,
and feeds that hook to the shell model. [The comparison extractor](../verification/tests/installer-compare.py)
connects its use of `cmp` to [Verus](../proof/installer_compare.rs).
[The Kani runner](../verification/check-kani.sh) runs CBMC on selected Bash and coreutils
branches for admission, staging, copy, linking, sync, exchange and cleanup.
[A finite shell model](../verification/tests/installer-proof.py) checks name bindings
and replies. The [native fixture](../verification/tests/install-adjacent-wrapper.sh)
exercises the packaged hook. The universal shell and utility composition
is [open](verification.md#open-connections).

At the locked Nixpkgs revision, the interactive and noninteractive Bash
packages use the same source and patches. Coreutils' package patch touches
`env` and `printenv`. Recheck package transforms when the lock changes.

## Build selection

| Build | Connection to the proof or check |
| --- | --- |
| Base, `wrapper`, and `publish` library configurations | [Cargo features](../Cargo.toml) select the library modules. The flake's [Rust gate](../flake.nix) tests the base and all-feature configurations and lints all three. |
| Verus proof crate | [The Verus runner](../verification/check.sh) prepares the [source projections](../verification/verus-inputs) and enables the pinned archive, ELF and response paths in [the proof crate](../proof/lib.rs). The extractors include the shell scripts they call. |
| Rust and vendor sources | The proof build compares the [manifested Rust files](../verification/rust-sources.sha256) across the GNU and static musl toolchains. [Cargo.lock](../Cargo.lock) and the extractors pin the dependency inputs. Review must establish that the selected branches match the production features, target and ABI. |
| Rustix syscall backend | [The builds](../flake.nix) check Cargo's Rustix configuration for the static shim, the native process fixtures and the library gate. These builds select `linux_raw`, the backend used by the descriptor and process proofs. |
| Kani harnesses | [The Kani runner](../verification/check-kani.sh) selects the standalone harnesses, the `publish` library and the wrapper ABI harnesses. The [manifest](../verification/kani-cases.json) records the required harnesses and covers. |
| Native process fixtures | The [process gate](../flake.nix) builds the GNU examples and static musl contracts with `publish`. It also runs the packaged shim. |
| Adjacent installer setup hook | The [process gate](../verification/check-process.sh) checks the packaged shell source and the coreutils and diffutils programs selected by Bash. The [Nix environment](../nix/verification.nix) supplies the corresponding package sources. |
| Shipped static executable | The [package](../flake.nix) builds the shim with `wrapper` and static musl. The [linked-image check](../verification/tests/linked-startup.rs) checks initializer and selected startup instructions on both architectures, with additional AArch64 wrapper probes. Rust body correspondence relies on compiler correctness. |

## Audit

For each route above, follow the production entry to the checked function
through feature selection, dispatch, projected calls and cleanup. Check that
the proof preserves the actual branches, conditions, operands, return and
error conversion, and effect order. A source pin fixes the version used for
review. A projection still needs a correspondence argument for what it omits
or replaces. Record the proof or full-code check and a distinguishing case
for each obligation in the [inventory](verification.md#work-status-and-next-steps).

The [checked bodies](verification.md#checked-adapter-bodies) record changes
that the previous gate accepted, and the [open list](verification.md#open-connections)
tracks the remaining coverage audit. End-to-end audit status remains open.
