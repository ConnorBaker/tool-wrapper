# Verification

Whole-program composition remains open on AArch64 and x86-64. Verus
checks shared Rust under named contracts. Kani, native fixtures, compiler
MIR and linked-image inspections supply evidence for specific cases.

[Public API index](public-coverage.md) · [Domain laws](design.md#domain-laws) ·
[External effects](io-model.md) · [Open work](#open-connections) · [Run the checks](#choice-of-verifier)

## Work status and next steps

Each row connects a law to its production path, proof and distinguishing
evidence. The [external assumptions](#obligations-by-owner) apply throughout.

### Entry and execution

| Law | Production and proof | Distinguishing evidence |
| --- | --- | --- |
| Preserve original Unix argument bytes and select the adjacent executable. A launcher error attempts one diagnostic and returns 1. | [Mode and path](../src/process/command_words.rs), [entry driver](../src/process/entry.rs), [entry proof](../proof/library_entry.rs). | [Compiled launcher](../verification/tests/launcher-entry.rs) exercises a supplied argument zero, non-UTF-8 operands, adapter errors and absent descriptors. |
| The static shim uses the captured caller state. Lookup failure returns 1, overlay failure returns 127, and success replaces the image. | [Capture](../src/process/invocation.rs), [constructor table](../proof/initializer_table.rs), [entry](../proof/exec_runtime.rs) and [shutdown](../proof/static_exit.rs) under the [startup contract](io-model.md#startup). | [Images](../verification/tests/linked-startup.rs) check initializer targets, AArch64 capture instructions and x86-64 relocation bounds and distinct destinations. [Kani](../proof/caller_state.rs) checks capture and restoration operands under symbolic replies. [Native traces](../verification/tests/startup_hooks.py) catch a wrong descriptor, hidden flag error or lost argument zero. |
| Direct exec preserves command settings and hook order. On returning failure it copies the program name before releasing the command and attempts to restore descriptor flags. | [Command construction](../src/process/tool.rs), [public exec](../proof/public_exec.rs), [libc lookup](../proof/execvp.rs) and [stderr](../proof/native_diagnostic.rs). | [Native lookup](../verification/tests/exec-lookup.py) checks PATH order, denied-candidate precedence, slash paths and GNU shell fallback. [Descriptor faults](../verification/tests/descriptor_effects.py) distinguish the slot left enabled after a failed restoration. |

### Process lifecycle

| Law | Production and proof | Distinguishing evidence |
| --- | --- | --- |
| Reserve missing standard slots and select a group before spawn. Close the terminal probe before probing stderr, stdin and stdout in order. | [Group selection](../src/process/group.rs), [stdio guard](../src/process/stdio.rs), [parent composition](../proof/native_parent.rs) and [spawn contract](../proof/native_pipes.rs). | [Native launch and group cases](../verification/tests/process_lifecycle.py) exercise closed standard slots and a terminal probe occupying stderr. |
| Child preparation preserves the selected streams and high descriptors. Ordered hooks permit exec, return a setup error, or take the packetless exit path. | [Child hooks](../src/process/launch.rs), [std preparation receipt](../proof/child_setup.rs) and [paired launch channel](../proof/launch_channel.rs). | [Native launch traces](../verification/tests/process_lifecycle.py) exercise packet errors, fork and reaping. [Credential](../verification/tests/credential_setup.py) and [environment](../verification/tests/inherited-environment.py) probes check the adapter. |
| Save and restore state on the launching thread. Preserve a pending child notification until a receive or disposition change can consume it. | [Signal drivers](../src/process/signals.rs), [fork mask](../proof/fork_mask.rs), [signal effects](../proof/native_signals.rs) and [caller proof](../proof/primary.rs). | [GNU and musl birth traces](../verification/tests/process_lifecycle.py) distinguish continuous fork protection from a matching final mask alone. [Kani](../proof/signal_restore.rs) checks save and restore call order. |
| Classify received signals, select the recipient, and suspend or resume in order. Keep the first stop error and report restoration separately. | [Decoder](../src/process/wake.rs), [receive effects](../proof/native_delivery.rs), [forwarding](../src/process/forwarding.rs) and [job control](../proof/job.rs). | [Lifecycle](../verification/tests/process_lifecycle.py) and [terminal jobs](../verification/tests/supervision.py) distinguish direct and group sends, reserved targets and poll-before-continue. Kani checks [receipt and errno sampling](../proof/sigwaitinfo.rs) and [stop and restore operands](../proof/signal_stop.rs). |
| Wait on the owned PID and consume at most one terminal word. Preserve the supervision error through cleanup. | [Wait driver](../src/process/waiting.rs), [cleanup](../src/process/reap.rs) and [wait composition](../proof/primary.rs) under the [progress contract](io-model.md#wait-and-delivery-effects). | [Native faults](../verification/tests/process_lifecycle.py) distinguish an interrupted probe from an interrupted blocking wait and check the kill and wait targets. |
| Keep the primary result and restoration report. A launch error and child exit 127 have distinct reports. Editing requires a zero terminal word and successful restoration. | [Report dispatch](../src/process/completion.rs), [CLI proof](../proof/report_cli.rs), [producer dispatch](../src/process/producer.rs) and [public composition](../proof/public_producer.rs). | [Native reports](../src/process/tests.rs) distinguish the two 127 cases. [Kani](../proof/completion_kani.rs) checks that failed restoration withholds completion. [Exit harnesses](../proof/exit_status.rs) check re-raise and fallback. |

### Strong owner lifetime

The last strong owner retires the slot, including when multiple commands
capture the same input. Verus composes [prepared words and owners](../proof/command_materialization.rs),
[counts](../proof/native_arc.rs), [inheritance](../src/files/inheritance.rs) and
[destruction](../proof/command_drop.rs) under the [Rust drop contract](io-model.md#strong-owner-occurrences).
[Native tests](../src/process/tests.rs) drop the tool and a sibling command,
launch twice and observe final retirement. [Kani](../proof/kani.rs) checks
cleanup after actual Rust drops.

### Inputs and response files

| Law | Production and proof | Distinguishing evidence |
| --- | --- | --- |
| Resolve a cwd alias by followed device and inode using one environment snapshot. | [Remapping](../src/path_prefix_map/remap.rs), [native paths](../proof/public_files.rs) and [snapshot](../proof/public_values_environment.rs). | [Cwd cases](../src/path_prefix_map.rs) distinguish path spelling from followed identity. |
| Admit a regular input on its opened descriptor, respect the budget and charge bytes before decoding. | [Read driver](../src/files/read_budget.rs), [open receipt](../proof/response_open.rs), [stream receipt](../proof/response_take.rs) and [input lifetime](../proof/response_input.rs). | [GNU response traces](../verification/tests/response.py) distinguish a positive-count EOF probe at the exact budget from a zero cap, and check failure after a consumed prefix. |
| Stage requested bytes, relocate the slot when needed and release failed candidates. Reserve keeps a separate writer. | [Shared staging](../src/files/staged.rs), [staging effects](../proof/response_stage.rs) and [anonymous input contract](io-model.md#anonymous-input-failures). | [Native descriptor effects](../verification/tests/descriptor_effects.py) and [Kani](../proof/response_storage.rs) check relocation, failed writes and candidate release. |
| Visit each occurrence in order through the first refusal or break. Rewrite preserves the required owners. | [Shared traversal](../src/response/replay.rs) builds [nested occurrences](../src/response/chronology.rs). Those occurrences give the chronological trace and [replayed arguments](../src/response/render.rs). The [adapter proof](../proof/response_walker.rs) relates the observations to native operations. | [Native tests](../src/response/tests.rs) distinguish skipped nested visits, repeated includes and owner release after a returning edit. [Kani](../proof/response_owners.rs) exercises public rewrite ownership. |
| Deliver the classifier's typed value. Stage the completed, changed replay of the child just read. | [Shared traversal](../src/response/replay.rs), [child staging](../src/response/include.rs) and [adapter trace](../proof/response_walker.rs). | Verus rejects a substitute with equal projected bytes, a stage missing the child's read, and an unchanged return after a successful child edit. Shared references compare by referent value in the [Verus type model](https://verus-lang.github.io/verus/guide/reference-types.html#shared-reference-t). |
| GNU callbacks follow the logical expansion. The child replays edited arguments under direct exec, the [GNU attempt limit and reopen contract](io-model.md#response-files). | [Reference expansion](../proof/gnu_expansion.rs) and [launch replay](../proof/response_walker.rs). | [GNU](../verification/tests/response.py) checks the vendor attempt limit and replay through procfs. [Clang](../verification/tests/clang_config.py) checks its config syntax. |
| Report the failing operation, cause, word and emitted prefix. | [Read errors](../src/files/read_error.rs), [response diagnostics](../proof/response_diagnostic.rs) and [path formatting](../proof/quoted_path.rs). | [Native formatter](../src/files.rs) checks failure prefixes for a path with malformed UTF-8, multibyte characters and escapes. |

### Outputs and scratch space

| Law | Production and proof | Distinguishing evidence |
| --- | --- | --- |
| Direct edit requires a new or changed, singly linked regular file matching the sampled entry. Cleanup rechecks identity and preserves the primary error. | [Generated state](../src/files/generated_state.rs), [direct driver](../src/files/direct.rs), [native open and status](../proof/native_direct_output.rs) and [producer proof](../proof/public_producer_direct.rs). | [Producer effects](../verification/tests/producer_effects.py) distinguish editor, unlink and late close errors. [Kani](../proof/direct_close.rs) checks close results. [Rust tests](../src/files/generated.rs) check typed errors and diagnostics. |
| Publish after producer and editor admission. Use the coordinates captured at reservation. The report preserves what file sync, rename and parent sync establish, including uncertainty. | [Reservation](../src/output/reservation.rs), [publication driver](../src/output/publication.rs), [public proof](../proof/public_publication.rs) and [native history](../proof/native_publication_io.rs). | [Native faults](../verification/tests/producer_effects.py) and [Kani](../proof/native_publication.rs) distinguish pre-rename failure, unknown rename and unknown durability. [Rust tests](../src/output/tests.rs) check reports and cleanup. |
| A scratch lease binds the resolved path, lock and marker. Release rechecks the binding and reports the first removal failure. | [Acquisition](../src/scratch/acquire.rs), [preparation](../src/scratch/prepare.rs), [release](../src/scratch/cleanup.rs), [lease proof](../proof/scratch_lease.rs) and [ID framing](../src/scratch/stable_id.rs). | [Native lease cases](../src/scratch.rs) distinguish unmarked contents, a changed binding, a competing holder and a lost directory observation. Stable IDs can collide. |

### Editor panic and descriptor scope

[MIR](../verification/tests/editor-unwind.py) checks file drop before
staging removal, panic before resize, and the supervision guard's unwind
edge. Abort has no unwind edge. [Native tests](../src/process/linux/tests.rs)
panic after arming the real guard and observe mask and `SIGCHLD`
restoration. [Staging tests](../src/output/tests.rs) retain a handle
across unlink to distinguish unlink from undoing writes.

### Recursive directory stream ownership

The [proof](../proof/scratch_tree.rs) assumes the standard library's
[returning removal effects](io-model.md#directory-streams-during-recursive-removal).
[GNU and musl probes](../verification/tests/process_lifecycle.py) exercise
`ScratchDirectory::release` on success and after an injected unlink error.
They check the reported errno, the partially removed tree, the outside
symlink target and descriptor counts. Panic and abort inside the standard
library remain outside this contract.

### Artifact layout and byte transforms

| Law | Production and proof | Distinguishing evidence |
| --- | --- | --- |
| Reject append mode for edits. Use the inspected descriptor and sampled length for the editor and preserve partial effects on failure. Skip the editor after a failed snapshot. | [Admission](../src/artifact/admission.rs), [storage](../src/artifact/storage.rs), [native composition](../proof/native_artifact.rs) and [raw transfer law](../proof/transfers.rs). | [Kani](../proof/positioned_io.rs) checks signed offsets and errno. [Native writes](../verification/tests/response.py) distinguish a short write followed by failure. [Artifact tests](../src/tests.rs) observe length after partial rewrite. |
| Admit supported ELF metadata and visit matching sections in order, including empty matches. The first rejection precedes edits. | [Table driver](../src/artifact/table_driver.rs), [plan](../src/artifact/elf.rs), [editing](../src/artifact/sections.rs) and [admission proof](../proof/elf_wire_admission.rs) under the [object contract](io-model.md#artifact-source-offsets). | [Kani](../proof/object_elf.rs) checks header and table requests, vacant cache, retained errno and equal bytes at distinct offsets. The [allocation harness](../proof/elf_allocation.rs) checks `OutOfMemory` before the read. The editor driver calls the callback only after a successful read. [Native ELF cases](../src/tests.rs) check diagnostics and first-terminator name matching. |
| Traverse headers in physical order through break or first error. Thin paths borrow from the indexed header or name table. A second successful normalization needs no writes. | [Open and read](../src/archive/read.rs), [layout](../src/archive/layout.rs), [thin walk](../src/archive/thin.rs), [adapter](../proof/archive_thin_api.rs), [metadata edits](../src/artifact/metadata.rs) and [idempotence](../proof/archive_normal_form.rs). | [Kani](../proof/archive_fields.rs) runs the pinned reader through the production snapshot. [Borrow cases](../proof/kani_object.rs) distinguish equal bytes at different offsets and exercise date trimming. |
| Preserve untouched bytes, escape order and last matching prefix. Detect store hashes across read boundaries. | [Splicing](../src/byte_edits.rs), [quoting](../src/quoting.rs), [prefix maps](../proof/public_values.rs), [positioned scan](../src/nix_store/positioned.rs), [scan proof](../proof/store_scan.rs) and [blanking](../src/nix_store/blank.rs). | [Native store tests](../src/nix_store.rs) exercise component spelling, truncation, early stop and seek preservation. |

### Index and arithmetic safety

[File ranges](../src/file_bytes.rs), [archive index](../src/archive/index.rs)
and [option bounds](../src/response/option.rs) check ends before narrowing
or indexing. [Archive layout](../src/archive/layout.rs) checks decimal sizes
and padding. [Kani](../proof/kani.rs) compares member ends with widened
arithmetic. The guarantees apply to these checked operations and inputs.

### Adjacent installation

The [packaged hook](../nix/install-adjacent-wrapper.sh) compares the staged
shim before exchanging names. The [process gate](../verification/check-process.sh)
loads that hook and checks the tools Bash selected. The [native fixture](../verification/tests/install-adjacent-wrapper.sh)
distinguishes same-length corruption and comparison errors. It tests lost
replies and process death around copy, sync and exchange under the
[installer effect contracts](io-model.md#installer-effects).

## Remaining proof obligations

### Open connections

Close a connection at the production call or return that supplies the
proof's premise. Carry the observed value, owned resource or effect through
that handoff. Check that changing the handoff can fail the composed proof.

| Boundary | What remains |
| --- | --- |
| Public entry and static shim | Compose the maintained routes through compiled adapter operands, dispatch, errors and cleanup. The [startup contract](io-model.md#startup) covers the runtime handoff. The image check attests to selected instructions and bindings. |
| CLI launch diagnostics | Connect the [installed writers](../src/process.rs) and their cleanup order to the [CLI proof](../proof/report_cli.rs). Model `SIGPIPE` at the write. With a broken stderr pipe, the default unblocked disposition terminates the process. Ignoring the signal returns 127 and blocking it returns 127 with `SIGPIPE` pending. Deleting the installed diagnostic still passed Verus and changed the default-disposition outcome. |
| Parent spawn handoff | Connect the [actual spawned child](../src/process/stdio.rs) to the [PID, endpoints and first wait](../src/process/linux.rs). These must come from the same [fork observation](../proof/native_parent.rs) as the restored caller mask and owed or pending `SIGCHLD`. |
| Unused output editor | Record editor invocation or retirement in [publication](../src/output/publication.rs) and [direct editing](../src/files/direct.rs). A failed preflight or [artifact admission](../src/artifact/admission.rs) can retire an uninvoked editor and close a captured file. Account for that release and its order in the [publication](../proof/public_publication.rs) and [direct](../proof/public_producer_direct.rs) compositions. |
| Private response-stage owner | The [adapter theorem](../proof/response_walker.rs) derives delivery or retirement if returning editor proposals cannot own an earlier private slot and proposal owners stay live. Establish that premise and connect rejection cleanup and final transfer to the [public handoff](../src/response.rs). Child replay also requires the [reopen contract](io-model.md#response-files). |
| Store scan entry | Connect the [public file selection](../src/nix_store.rs) to the descriptor and sampled size used by the [positioned scan proof](../proof/store_scan.rs). Native tests exercise that call. |
| Adjacent installer | Compose the [installation law](design.md#adjacent-installation) with Bash and utility effects for all admitted histories. Native faults cover selected histories. |
| Target check | All four [suites](#choice-of-verifier) passed on AArch64 at `a59f9ed`. Verification of the current suite on x86-64 remains outstanding. |

### Repeated fact discovery

- [Publication ownership](../proof/native_publication_io.rs) recovers an open
  description from the acquisition index and replays its lifetime. Carry the
  binding from acquisition and preserve it as observations are recorded.
- [Process supervision](../src/process/supervision.rs) repeats the wait
  interpretation, and [completion](../src/process/producer.rs) classifies the
  same report twice. Carry the consuming wait through to the report and
  derive disposal order and CLI status from its outcome.
- [ELF admission](../src/artifact/table_driver.rs) checks the program-table
  extent before [planning](../src/artifact/elf.rs) checks it again. Keep the
  checked extent and preserve table order for callbacks. Carry the
  [cache result](../src/artifact/metadata_cache.rs) into the
  [adapter proof](../proof/elf_wire_admission.rs) at the load.
- [Thin archives](../src/archive/thin.rs) reclassify names from the
  [physical header](../src/archive/header.rs). Carry the classification with
  the record and preserve the point where malformed names are reported.
- [Scratch acquisition](../proof/scratch_acquire.rs) presents lock and entry
  observations in two proof timelines. Derive both views from one attempt
  while keeping the separate samples before and after the blocking lock.

### Obligations by owner

| External owner | Assumptions used by these proofs |
| --- | --- |
| Linux and filesystem | [Syscalls, scheduling and signals](io-model.md#process-effects), [stable admitted descriptors and aliases](io-model.md#artifact-descriptors), procfs reopen and [stable sampled names and sync effects](io-model.md#staged-output). Publication assumes a durable parent name, a producer that reports write errors and storage that honors both syncs. |
| Rust std command and libc | [Ordinary spawn](io-model.md#supervised-command-admission) assumes an intact channel, ordered preparation and a wait after a received error packet. A failed close-on-exec change can delay EOF. Hard channel errors can panic. The unstable pidfd option would need a separate channel proof. [In-place exec](io-model.md#in-place-command-admission) uses ordered preparation. [GNU or musl lookup](io-model.md#program-lookup-and-image-replacement) supplies default paths, buffer limits and the full retry set. |
| Compiler, runtime and CPU | Faithful compilation, valid pointer provenance, allocation, atomics and instruction effects. [Startup](io-model.md#startup) covers loader, TLS, stack and capture order. [Static shutdown](../proof/static_exit.rs) assumes ordered musl finalization and the exit-group ABI. |
| Rust std I/O and paths | [Stderr and formatting](../proof/native_diagnostic.rs) supply fragments, descriptor identity, short writes and the returning error. [Path Debug](../proof/quoted_path.rs) supplies byte spelling and failure prefixes. [Unix coordinates](io-model.md#unix-path-coordinates) and the [directory cursor](io-model.md#directory-streams-during-recursive-removal) are dependency contracts. [Native probes](../verification/tests/contracts.rs) exercise unusual Unix path spellings. |
| Dependencies | [ELF borrows](io-model.md#artifact-source-offsets) depend on pinned `object`, vendor byte search and the standard cache and allocation APIs. [Archive lookup and the set](../proof/archive_thin_api.rs) are assumed. Reservation preserves membership and supplies insertion space. Insertion adds the key and reports previous absence. Review evidence when [Cargo](../Cargo.lock) or [Nix](../flake.lock) pins change. |
| Application and tools | Returning laws require returning callbacks. Custom formatting, destructors and hooks supply their own effects. Static transfer assumes ordinary nonprivileged images and stable inherited state. [Installer effects](io-model.md#installer-effects) assume shell interpretation, utility effects, stable bindings and atomic exchange. |

### Consumers

Check consumer response grammars against the real compiler or linker.
A consumer accepting an additional ELF version supplies layout compatibility.
Cargo feature unification can select Rustix's libc backend. The descriptor
and process proofs use `linux_raw`, checked in the [build](../nix/package.nix).

## Choice of verifier

| Gate | Evidence |
| --- | --- |
| Verus | [Direct verification](../nix/verification.nix) of [the proof crate](../proof/lib.rs), which imports production Rust. It uses `--no-cheating` under the named contracts. |
| Kani | [Bounded harnesses](../verification/check-kani.sh) run standalone, as separate C ABI links and against the Cargo library. [Each report](../verification/kani-results.jq) must be fresh, nonempty and successful with every reported cover satisfied. The filter also accepts a report with a missing harness or cover if the remaining results meet those checks. |
| Rust | [Cargo](../nix/native-tests.nix) tests the base and all-feature builds, lints all three feature configurations and checks rustdoc and MIR. |
| Process | [Native integration](../verification/check-process.sh) uses the actual shim and its pre-strip symbol image, GNU and static musl probes, Python process and fault drivers, and the installed Bash hook. |

### Build selection

The [package recipe](../nix/package.nix) builds the static musl shim with
`wrapper`, checks the Rustix backend, and keeps the symbols from the same
link for the startup check. The [flake](../flake.nix) exports the package,
setup hook, development shell, and formatting tools.

The shim, native probes and ordinary Cargo use Nixpkgs Rust. The
[verifier recipes](../nix/verification.nix) use Nixpkgs' binary Rust
installer with hash-pinned official distributions. The Verus release
loads Rust 1.100.0 and Kani loads nightly-2026-08-21. The default
development shell puts those compiler builds on the verifier commands'
paths.

Run from the repository root in `nix develop`.

```sh
verus --crate-type lib --edition 2024 --no-cheating proof/lib.rs
verification/check-kani.sh
```

For library harnesses only, use
`cargo kani --lib --features publish -Z stubbing -Z unstable-options --cbmc-args --unwindset memcmp.0:9`.
The full runner also checks each reported cover and accepts an optional report directory.

The package exposes the suites through `passthru.tests`. Formatting and
pre-commit checks are available through `nix flake check`.

```sh
nix build --option builders "" --no-link --keep-going -L \
  .#tool-wrapper.tests.{verus,kani,rust,process}
```
