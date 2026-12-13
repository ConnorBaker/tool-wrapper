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
| Archive open, physical headers, members, thin paths and metadata normalization | Source through [reader and hashing](../nix/archive-api.nix), [metadata writes](../nix/archive-metadata.nix) and [pinned object branches](../nix/proof.nix). Bounded [archive fields](../proof/archive_fields.rs) and [borrow origins](../proof/kani_object.rs). |
| Artifact admission, length, positioned reads and writes, byte rewrites and ELF probing | Source through [read](../nix/artifact-read.nix), [complete rewrite adapters](../nix/artifact-mutation.nix) and [exact transfer](../nix/exact-read.nix). Bounded [positioned I/O](../proof/positioned_io.rs). |
| ELF admission, object headers, row positions, slice and cache identity, ordered callbacks and writes | Source through [editor](../nix/elf-editor.nix), [object fields and OnceCell](../nix/proof.nix), and the artifact transfer route above. Bounded [allocation](../proof/elf_allocation.rs) and [object offsets](../proof/object_elf.rs). |
| Byte edits, quoting, Nix store recognition and replacement, prefix maps and environment snapshots | Source in [splicing](../src/byte_edits.rs), [quoting](../src/quoting.rs) and [blanking](../src/nix_store/blank.rs), through [public values](../nix/public-values.nix) and [positioned scanning](../nix/store-scan.nix). |
| Shared byte search and CPU feature selection | Source through [portable and selected SIMD paths](../nix/memchr-search.nix), under the [CPU contract](io-model.md#startup). |

## Wrapper files and response arguments

| Production route | Maintained connection |
| --- | --- |
| Paths, cwd mapping, metadata identity, procfs names and anonymous files | Source through [public files](../nix/public-files.nix), [regular file adapter](../nix/response-open.nix) and [native path status](../nix/native-path-status.nix). Native [descriptor effects](../nix/tests/descriptor_effects.py). |
| Input staging, duplicate and retained owners, attached hooks and final release | Source through [staging](../nix/response-stage.nix), [public exec](../nix/public-exec.nix), [runtime](../nix/process-runtime.nix) and [Arc](../nix/native-arc.nix). Bounded [hooks and drops](../proof/kani.rs). |
| Regular reads, size and budget, response visit and rewrite, GNU replay, option and error reports | Source through [open](../nix/response-open.nix), [stream reads](../nix/response-stream.nix), [walker and grammar](../nix/response-walker.nix) and [diagnostics](../proof/response_diagnostic.rs). Native [GNU](../nix/tests/response.py) and [Clang](../nix/tests/clang_config.py) fixtures. |
| Scratch ID, acquisition, marker, locking, directory walk, release and drop | Source in [ID framing](../src/scratch/stable_id.rs) and through [scratch lease](../nix/scratch-lease.nix), [directory stream](../nix/native-dirstream.nix), [fdopendir](../nix/native-fdopendir.nix), [native path status](../nix/native-path-status.nix) and [unlink](../nix/native-unlink.nix). [MIR and native unwind](../nix/directory-unwind.nix). |

## Commands and the static executable

| Production route | Maintained connection |
| --- | --- |
| Library macro, launcher and standalone entry, original arguments and startup errors | Source and complete macro comparison through [library entry](../nix/library-entry.nix), [argument and executable path](../nix/process-runtime.nix) and [native diagnostic](../nix/native-diagnostic.nix). Native [startup hooks](../nix/tests/startup_hooks.py). |
| Static shim, startup capture and caller-state restoration | Source through [runtime](../nix/process-runtime.nix), [musl startup](../nix/musl-startup.nix), [invocation](../nix/native-invocation.nix), [raw signals](../nix/raw-signals.nix) and [static exit](../nix/static-exit.nix). [Linked image](../nix/tests/linked-startup.rs) uses unstripped symbols from the same link. Bounded [caller state](../proof/caller_state.rs). [Descriptor adapter check](verification.md#checked-adapter-bodies). |
| Tool construction, prepared arguments, direct `forward` and `exec`, and returning failure | Source through [public exec](../nix/public-exec.nix), [runtime and std command](../nix/process-runtime.nix), [execvp](../nix/execvp.nix) and [diagnostics](../nix/native-diagnostic.nix). Native [inherited environment and lookup](../nix/tests/inherited-environment.py). |
| Supervised spawn, process group, stdio protection, ordered child hooks and private error channel | Source through [parent](../nix/native-parent.nix), [group](../nix/native-group.nix), [getpgrp](../nix/native-getpgrp.nix), [pipes](../nix/native-pipes.nix), [pre-exec and launch channel](../nix/pre-exec.nix) and [fork mask](../nix/fork-mask.nix). Native [supervision](../nix/tests/supervision.py) and [credentials](../nix/tests/credential_setup.py). [Group adapter checks](verification.md#checked-adapter-bodies). |
| Signal setup and restoration, receive, forwarding, stop, wait and cleanup | Source through [signals](../nix/native-signals.nix), [raw signal ABI](../nix/raw-signals.nix), [child](../nix/native-child.nix), [delivery](../nix/native-delivery.nix), [forwarding](../nix/native-forward.nix), [stop](../nix/native-stop.nix) and [wait](../nix/native-wait.nix). Bounded [signal restore](../proof/signal_restore.rs) and [receipt](../proof/sigwaitinfo.rs). Native [lifecycle](../nix/tests/process_lifecycle.py). |
| Run reports, exit status, failure diagnostics and producer authorization | Source through [CLI report](../nix/report-cli.nix), [producer](../nix/public-producer.nix), [signal exit](../proof/native_exit_signal.rs) and [diagnostics](../nix/native-diagnostic.nix). Bounded [exit status](../proof/exit_status.rs) and [callback eligibility](../proof/completion_kani.rs). |

## Output editing and publication

| Production route | Maintained connection |
| --- | --- |
| Direct output edits, generated files, descriptor close and failure cleanup | Source through [producer](../nix/public-producer.nix), [public values and error formatting](../nix/public-values.nix), [publication adapters](../nix/public-publication.nix), [path status](../nix/native-path-status.nix) and [unlink](../nix/native-unlink.nix). Bounded [direct close](../proof/direct_close.rs), [MIR](../nix/tests/editor-unwind.py) and native [producer effects](../nix/tests/producer_effects.py). |
| Staged output reservation, edit, sync, rename, reports and cleanup | Source through [publication](../nix/public-publication.nix), [reservation](../nix/native-reservation.nix), [commit](../nix/native-commit.nix), [path status](../nix/native-path-status.nix) and [unlink](../nix/native-unlink.nix). Bounded [publication](../proof/native_publication.rs), [MIR](../nix/tests/editor-unwind.py) and native [producer effects](../nix/tests/producer_effects.py). |

## Adjacent installer

The [installed hook](../nix/install-adjacent-wrapper.sh) is packaged by
[the flake](../flake.nix). The process gate compares the installed hook
against the proof input, checks the loaded function and utility bindings,
and feeds that hook to the shell model. [The comparison extractor](../nix/tests/installer-compare.py)
connects its use of `cmp` to [Verus](../proof/installer_compare.rs).
[The proof build](../nix/proof.nix) runs CBMC on selected Bash and coreutils
branches for admission, staging, copy, linking, sync, exchange and cleanup.
[A finite shell model](../nix/tests/installer-proof.py) checks name bindings
and replies. The [native fixture](../nix/tests/install-adjacent-wrapper.sh)
exercises the packaged hook. The universal shell and utility composition
is [open](verification.md#open-connections).

At the locked Nixpkgs revision, the interactive and noninteractive Bash
packages use the same source and patches. Coreutils' package patch touches
`env` and `printenv`. Recheck package transforms when the lock changes.

## Build selection

| Build | Connection to the proof or check |
| --- | --- |
| Base, `wrapper`, and `publish` library configurations | [Cargo features](../Cargo.toml) select the library modules. The flake's [Rust gate](../flake.nix) tests the base and all-feature configurations and lints all three. |
| Verus proof crate | [The proof build](../nix/proof.nix) supplies the extractor outputs and enables the pinned archive, ELF and response paths in [the proof crate](../proof/lib.rs). The extractors include the shell scripts they call. |
| Rust and vendor sources | The proof build compares the [manifested Rust files](../nix/rust-sources.sha256) across the GNU and static musl toolchains. [Cargo.lock](../Cargo.lock) and the extractors pin the dependency inputs. Review must establish that the selected branches match the production features, target and ABI. |
| Rustix syscall backend | [The builds](../flake.nix) check Cargo's Rustix configuration for the static shim, the native process fixtures and the library gate. These builds select `linux_raw`, the backend used by the descriptor and process proofs. |
| Kani harnesses | [The proof build](../nix/proof.nix) selects the standalone harnesses, the `publish` library and the wrapper ABI harnesses. The [manifest](../nix/kani-cases.json) records the required harnesses and covers. |
| Native process fixtures | The [process gate](../flake.nix) builds the GNU examples and static musl contracts with `publish`. It also runs the packaged shim. |
| Adjacent installer setup hook | The [process gate](../flake.nix) checks the packaged shell source and the coreutils and diffutils programs selected by Bash. The [proof build](../nix/proof.nix) selects the corresponding package sources. |
| Shipped static executable | The [package](../flake.nix) builds the shim with `wrapper` and static musl. The [linked-image check](../nix/tests/linked-startup.rs) checks initializer and selected startup instructions on both architectures, with additional AArch64 wrapper probes. Rust body correspondence relies on compiler correctness. |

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
