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
| Preserve original Unix argument bytes and select the adjacent executable. A launcher error attempts one diagnostic and returns 1. | Both proofs call the installed [argument cursor](../src/process/arguments.rs) and [Tool constructor](../src/process/tool.rs). The [launcher partition](../src/process/command_words.rs) feeds the [entry driver](../src/process/entry.rs) and [entry proof](../proof/library_entry.rs). | Verus rejects a skipped argument or relative launcher. [Compiled launcher](../verification/tests/launcher-entry.rs) exercises a supplied argument zero, non-UTF-8 operands, adapter errors and absent descriptors. |
| The static shim uses the captured caller state. Lookup failure returns 1, overlay failure returns 127, and success replaces the image. | [The shim](../src/bin/tool-wrapper.rs) uses the same standalone entry as adapters. [The adapter proof](../proof/library_entry.rs) and [static proof](../proof/exec_runtime.rs) use the same [startup dispatcher](../src/process/entry.rs) and tool-creation contract. The static driver runs the overlay only after the dispatcher selects that continuation, under the [startup contract](io-model.md#startup). [Shutdown](../proof/static_exit.rs) covers returning status. | [Images](../verification/tests/linked-startup.rs) check initializer targets, the AArch64 call from the shim to `Tool::forward` and the captured-state load, and x86-64 relocation bounds and distinct destinations. [Kani](../proof/caller_state.rs) checks capture and restoration operands under symbolic replies. [Native traces](../verification/tests/startup_hooks.py) catch a wrong descriptor, hidden flag error or lost argument zero. |
| Direct exec preserves command settings and hook order. On returning failure it copies the program name before releasing the command and attempts to restore descriptor flags. | [Command construction](../src/process/tool.rs), [installed Unix command assembly](../src/process/command_words.rs) and its [byte and hook law](../proof/command_materialization.rs), [installed exec return](../src/process/entry.rs), [public exec](../proof/public_exec.rs), [libc lookup](../proof/execvp.rs) and [stderr](../proof/native_diagnostic.rs). | Verus rejects changing argument zero before exec. [Supervised lookup fixtures](../verification/tests/exec-lookup.py) exercise the shared libc lookup dependency. [Direct descriptor faults](../verification/tests/descriptor_effects.py) distinguish the slot left enabled after a failed restoration. |

### Process lifecycle

| Law | Production and proof | Distinguishing evidence |
| --- | --- | --- |
| Reserve missing standard slots and select a group before spawn. Close the terminal probe before probing stderr, stdin and stdout in order. | [Group selection](../src/process/group.rs), [stdio guard and launch cut](../src/process/stdio.rs), [parent composition](../proof/native_parent.rs) and [spawn contract](../proof/native_pipes.rs). The cut determines the fork witness and opened endpoints. | [Native launch and group cases](../verification/tests/process_lifecycle.py) exercise closed standard slots, placeholder cleanup, stdin EOF and output peers. |
| Child preparation preserves the selected streams and high descriptors. Ordered hooks permit exec, return a setup error, or take the packetless exit path. | The [installed Linux hook](../src/process/linux/child_hook.rs) checks the Rustix registration and PID sample and calls libc exit with the selected code. The [preparation receipt](../proof/child_setup.rs) and [paired launch channel](../proof/launch_channel.rs) compose the child law with std. | [Native launch traces](../verification/tests/process_lifecycle.py) exercise packet errors, fork and reaping. [Credential](../verification/tests/credential_setup.py) and [environment](../verification/tests/inherited-environment.py) probes check the adapter. |
| Save and restore state on the launching thread. Preserve a pending child notification until a receive or disposition change can consume it. | [Signal drivers](../src/process/signals.rs), [fork mask](../proof/fork_mask.rs), [signal effects](../proof/native_signals.rs) and [caller proof](../proof/primary.rs). | [GNU and musl birth traces](../verification/tests/process_lifecycle.py) distinguish continuous fork protection from a matching final mask alone. [Kani](../proof/signal_restore.rs) checks save and restore call order. |
| Classify received signals, select the recipient, and suspend or resume in order. Keep the first stop error and report restoration separately. | The [driver's stop decision](../src/process/supervision.rs) uses the owned poll and the delivered request. Routing and the [job law](../proof/job.rs) project the current stop from the same wait history. The [installed stop driver](../src/process/signals.rs) satisfies the [ordered stop and reporting law](../proof/native_stop.rs). | Verus rejects retaining a stale stop after a continued wait, suspending for mismatched signals and promoting a restoration error ahead of an earlier stop error. [Kani](../proof/signal_restore.rs) checks ABI operands and combined failures. [Terminal jobs](../verification/tests/supervision.py) distinguish recipients and poll-before-continue. |
| Wait on the owned PID and consume at most one terminal word. Preserve the supervision error through cleanup. | The [installed wait driver](../src/process/waiting.rs) checks the Rustix PID, flags, retry policy, status bits and errno. The [Rustix contract](../proof/std_wait.rs) records each attempt. The [wait observer](../proof/native_wait.rs) places those replies on the child timeline. [Cleanup](../src/process/reap.rs) composes these results under the [progress contract](io-model.md#wait-and-delivery-effects). The [launch driver](../src/process/launch.rs) carries the result of that cleanup into release as an erased receipt. | Verus rejects changing the wait PID or request, clearing the core-dump bit, or substituting a different cleanup result at release. [Native faults](../verification/tests/process_lifecycle.py) distinguish interrupted probes from blocking retries and check the kill and wait targets. |
| Keep the primary result and restoration report. A launch error and child exit 127 have distinct reports. Editing requires a zero terminal word and successful restoration. | The [producer driver and completion law](../src/process/producer.rs) serve the [public composition](../proof/public_producer.rs) directly. The [exit directive interpreter](../src/process/completion.rs) is shared by the installed path and [proof adapter](../proof/report_cli.rs). | [Native reports](../src/process/tests.rs) distinguish the two 127 cases. [Kani](../proof/completion_kani.rs) rejects releasing scratch before retiring the callback when restoration fails after exit zero. [Exit harnesses](../proof/exit_status.rs) check re-raise and fallback. |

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
| Admit each word through the first refusal. Stage requested bytes, relocate the slot when needed and release failed candidates. Reserve keeps a separate writer. | [Shared staging](../src/files/staged.rs), [staging effects](../proof/response_stage.rs), [slice iterator contract](io-model.md#response-files) and [anonymous input contract](io-model.md#anonymous-input-failures). | [Native descriptor effects](../verification/tests/descriptor_effects.py) and [Kani](../proof/response_storage.rs) check exact admission of equal words, relocation, failed writes and candidate release. |
| Visit each occurrence in order through the first refusal or break. An editor's decision selects both the replacement and which owners stay live. | [Shared traversal and owner transfer](../src/response/replay.rs) check [completed or cut intervals](../src/response/chronology.rs) of the reply ledger. [Rendering](../src/response/render.rs) derives each argument slot from the group that ends there. A completed group preserves its earlier slots. The [adapter proof](../proof/response_walker.rs) relates replies to native operations. | Verus rejects retaining a proposal's owners while discarding its selected replacement. [Native tests](../src/response/tests.rs) distinguish equal words at different slots, missed visits to equal paths and editor-before-owner release. [Kani](../proof/response_owners.rs) exercises public rewrite ownership. |
| Deliver the classifier's typed value. Stage the completed, changed replay of the child just read. | [Shared traversal](../src/response/replay.rs), [child staging](../src/response/include.rs) and [adapter trace](../proof/response_walker.rs). Native execution and the adapter share the edit and staging decision paths. The adapter derives chronological replies from those completed receipts. | Verus rejects a substitute with equal projected bytes, a stage missing the child's read, and an unchanged return after a successful child edit. Shared references compare by referent value in the [Verus type model](https://verus-lang.github.io/verus/guide/reference-types.html#shared-reference-t). |
| GNU callbacks deliver the original expansion or its exact prefix at a cut. After a successful rewrite, the child expands the accepted arguments at the native depth under the [reopen contract](io-model.md#response-files). | One [reference expansion](../proof/gnu_expansion.rs) follows the same group and child cuts as the [shared walk](../src/response/replay.rs). The [launch proof](../proof/response_walker.rs) binds staged images to the installed descriptors. | [Native tests](../src/response/tests.rs) stop at every callback in a nested expansion. [GNU](../verification/tests/response.py) checks the vendor attempt limit and replay through procfs. [Clang](../verification/tests/clang_config.py) checks its config syntax. |
| Report the failing operation, cause, word and emitted prefix. | [Read errors](../src/files/read_error.rs), [response diagnostics](../proof/response_diagnostic.rs) and [path formatting](../proof/quoted_path.rs). | [Native formatter](../src/files.rs) checks failure prefixes for a path with malformed UTF-8, multibyte characters and escapes. |

### Outputs and scratch space

| Law | Production and proof | Distinguishing evidence |
| --- | --- | --- |
| Direct edit requires a new or changed, singly linked regular file matching the sampled entry. Cleanup rechecks identity and preserves the primary error. | [Generated state](../src/files/generated_state.rs), [direct driver](../src/files/direct.rs), [native open and status](../proof/native_direct_output.rs) and [producer proof](../proof/public_producer_direct.rs). The driver releases the same owner after cleanup. | [Producer effects](../verification/tests/producer_effects.py) distinguish editor, unlink and late close errors. [Kani](../proof/direct_close.rs) checks close results. [Rust tests](../src/files/generated.rs) check typed errors and diagnostics. |
| Publish after producer and editor admission. Use the coordinates captured at reservation. Preserve the meaning of sync and rename replies, including uncertainty. | [Reservation](../src/output/reservation.rs), [publication driver](../src/output/publication.rs), [public proof](../proof/public_publication.rs) and [native owner history](../proof/native_publication_io.rs). | The proof rejects skipping parent close. [Native faults](../verification/tests/producer_effects.py) and [Kani](../proof/native_publication.rs) distinguish pre-rename failure, unknown rename and unknown durability. |
| A scratch lease binds the resolved path, lock and marker. Release rechecks the binding and reports the first removal failure. | [Acquisition](../src/scratch/acquire.rs), [native observation contracts](../proof/scratch_acquire.rs), [preparation](../src/scratch/prepare.rs), [release](../src/scratch/cleanup.rs), [lease proof](../proof/scratch_lease.rs) and [ID framing](../src/scratch/stable_id.rs). | Verus and the [native permission handoff](../src/scratch.rs) reject reuse of the pre-lock sample. The native rebinding test distinguishes a symlink from the held description. Other lease cases distinguish unmarked contents and a competing holder. Stable IDs can collide. |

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
| Admit supported ELF metadata and visit matching sections in order, including empty matches. The first rejection precedes edits. | [Table driver](../src/artifact/table_driver.rs), [plan](../src/artifact/elf.rs), [editing](../src/artifact/sections.rs), [installed row observation](../src/artifact/object_row.rs) and [admission proof](../proof/elf_wire_admission.rs) under the [object contract](io-model.md#artifact-source-offsets). | [Kani](../proof/object_elf.rs) checks header and table requests, vacant cache, retained errno and equal bytes at distinct offsets. The [allocation harness](../proof/elf_allocation.rs) checks `OutOfMemory` before the read. The editor driver calls the callback only after a successful read. [Native ELF cases](../src/tests.rs) check diagnostics and first-terminator name matching. |
| Traverse headers in physical order through break or first error, tying each event to its actual reader and visitor state. Thin selection and normalization derive their plans from one admitted physical prefix. Thin delivery carries the source of each name loan into its callback. A second successful normalization needs no writes. | [Open and read](../src/archive/read.rs), [layout](../src/archive/layout.rs), [thin walk](../src/archive/thin.rs), [adapter](../proof/archive_thin_api.rs), [metadata edits](../src/artifact/metadata.rs) and [idempotence](../proof/archive_normal_form.rs). | [Kani](../proof/archive_fields.rs) runs the pinned reader through the production snapshot. [Borrow cases](../proof/kani_object.rs) distinguish equal bytes at different offsets and exercise date trimming. |
| Preserve untouched bytes, escape order and last matching prefix. Detect store hashes across read boundaries. Require a whole-component store prefix and reject later `..`. | [Splicing](../src/byte_edits.rs), [quoting](../src/quoting.rs), [prefix maps](../proof/public_values.rs), [positioned scan](../src/nix_store/positioned.rs), [scan proof](../proof/store_scan.rs), [store path and hash](../src/nix_store.rs) under the [Unix path contract](io-model.md#unix-path-coordinates) and [blanking](../src/nix_store/blank.rs). | [Native store tests](../src/nix_store.rs) exercise component spelling, truncation, early stop and seek preservation. |

### Index and arithmetic safety

[File ranges](../src/file_bytes.rs), [archive index](../src/archive/index.rs)
and [option bounds](../src/response/option.rs) check ends before narrowing
or indexing. [Archive layout](../src/archive/layout.rs) checks decimal sizes
and padding. [Table loading](../src/archive/index.rs) uses that admitted
extent and checks length representability before reserving the buffer.
[Kani](../proof/kani.rs) compares member ends with widened arithmetic.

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
| Public entry and static shim | Both proofs call the installed [dispatcher and executable lookup](../src/process/entry.rs). Verus rejects a different procfs operand. The [static proof](../proof/exec_runtime.rs) uses the one optional caller-state hook and rejects skipping it. Connecting the actual image replacement to the same [startup history](io-model.md#startup) remains open. The [image check](../verification/tests/linked-startup.rs) binds selected linked instructions. |
| Direct exec effects | The installed [std exec call](../src/process/entry.rs) preserves the stored command words on return. The [ordered process proof](../proof/supervised_command.rs) checks wrapper hook dispatch and restoration from the pinned std admission, preparation and cleanup contracts. Skipping the hook visitor fails the proof. Joining actual callback dispatch, descriptor retirement and terminal image replacement to the same actor remains open under the [in-place contract](io-model.md#in-place-command-admission). |
| CLI launch diagnostics | The [shared producer driver](../src/process/producer.rs) schedules the diagnostic while the command is live and then retires it. The [installed diagnostic](../src/diagnostic.rs) and [returning proof](../proof/native_diagnostic.rs) share the request. Rust formatting and the Linux write and signal effects remain [external contracts](io-model.md#reporting-and-completion). [Native write faults](../verification/tests/startup_hooks.py) distinguish a changed line, lost fragments and premature termination. |
| Parent spawn handoff | The [installed handoff](../src/process/stdio.rs) takes the actual `Child` stdin owner and checks output fields and Rustix PID. Its [receipt](../proof/native_pipes.rs) relates the PID, requested group and endpoints to one fork, and the [spawn contract](../proof/std_child.rs) carries the ordered callbacks. The [child law](../proof/launch_channel.rs) takes the saved setup at dispatch and checks the resulting channel effect. Verus rejects skipping [registration](../src/process/launch.rs), swapping registrations, skipping the child callback, or returning after the supervisor chooses exit. Join actual slot reservations and closure captures to the fork's descriptor table and the child's signal state at dispatch. The [native trace](../verification/tests/process_lifecycle.py) observes the [spawn sequence](io-model.md#supervised-command-admission). |
| Scratch acquisition primitives | The [per-attempt receipt](../src/scratch/acquire.rs) ties status, lock, lookup and release to one description. [Kani](../proof/native_scratch_open.rs) checks installed open and lock operands. The [installed cursor adapter](../src/scratch/cursor.rs) preserves origin, exact reply and entry identity. Compose those facts with the [native actor's directory history](../proof/native_dirstream.rs), including retirement and marker effects. |
| Unused output editor | [Checked artifact admission](../src/artifact/admission.rs) shares the invoke-or-discard decision with the [native proof](../proof/native_publication_io.rs). The [direct rejection check](../src/files/generated.rs) observes editor destruction before file release. Connect captured destructor effects on earlier publication and direct exits and in the generated-byte proof adapter. |
| Publication filesystem | The [native composition](../proof/native_publication_io.rs) retains one actor history through publication and cleanup. Kani checks actual [lookup and rename](../proof/native_publication.rs) and up to three retries in installed [std sync](../proof/publication_sync.c) at the libc boundary. [Native traces](../verification/tests/producer_effects.py) join both syncs with their owners. The remaining formal connection is that both adapter routes advance the same actor under the [filesystem contracts](io-model.md#staged-output). |
| Private response-stage owner | The [checked proposal](../src/response/replay.rs) gives the editor an empty batch and carries its exact final owners into the replacement decision. Native tests distinguish an editor clearing that batch from retiring earlier accepted owners. The [return cut](../proof/response_walker.rs) binds the exact offered owners to occupied slots and preserves earlier private bindings under the [ownership contracts](io-model.md#response-files). Replacing the actual offer with an empty receipt fails the proof. Each recorded transition preserves one local owner per internal stage. Actual `File` acquisition and callback effects still need to advance that same modeled actor. Child replay requires the [reopen contract](io-model.md#response-files). |
| ELF dependency | [Header admission](../src/artifact/object_header.rs) checks the actual `object` parse, endian and field calls against one 64-byte cache borrow. [Section observation](../src/artifact/object_row.rs) checks the actual section accessors and string lookup. [Kani](../proof/object_elf.rs) checks the pinned getter contracts, pointer origins and the ordered section-table requests and failures through the default `ReadRef` typed methods. Connecting the installed copied reader to the [checked cache history](../proof/elf_wire_admission.rs) remains open. |
| Store scan entry | The [scan](../src/nix_store/positioned.rs) selects the descriptor and sampled size together and uses the same [positioned read](../src/artifact/storage.rs) as artifact inspection. The [native refinement](../proof/store_scan.rs) ties each block to that read's receipt, preserving a failed block and its preceding short transfers. Verus and the [store tests](../src/nix_store.rs) reject restarting each read at zero. The borrowed-file projection and `FileExt::read_exact_at` still need to advance the modeled read actor. |
| Adjacent installer | Compose the [installation law](design.md#adjacent-installation) with Bash and utility effects for all admitted histories. Native faults cover selected histories. |
| Target check | All four [suites](#choice-of-verifier) passed on AArch64 at `a59f9ed`. Current verification runs locally on AArch64. The x86-64 suite is deferred. |

### Producer report ownership

[Producer completion](../src/process/producer.rs) borrows the report to order
callback and scratch retirement. The CLI then consumes it to obtain the
selected error or status. Captured errors may have user-defined destructors,
so selecting and dropping the report's fields early can change unwind effects.

### Obligations by owner

| External owner | Assumptions used by these proofs |
| --- | --- |
| Linux and filesystem | [Syscalls, scheduling and signals](io-model.md#process-effects), [stable admitted descriptors and aliases](io-model.md#artifact-descriptors), procfs reopen and [stable sampled names and sync effects](io-model.md#staged-output). Publication assumes a durable parent name, a producer that reports write errors and storage that honors both syncs. |
| Rust std command and libc | [Unix command words](io-model.md#unix-command-words) assumes std byte conversion, sticky rejection and argument storage. [Ordinary spawn](io-model.md#supervised-command-admission) assumes an intact channel, ordered preparation, a wait after a received error packet, exact `Child` field projections and stdin descriptor retirement on drop. A failed close-on-exec change can delay EOF. Hard channel errors can panic. The unstable pidfd option needs a separate channel proof. [In-place exec](io-model.md#in-place-command-admission) uses ordered preparation. [GNU or musl lookup](io-model.md#program-lookup-and-image-replacement) supplies default paths, buffer limits and the full retry set. |
| Compiler, runtime and CPU | Faithful compilation, valid pointer provenance, allocation, atomics and instruction effects. [Startup](io-model.md#startup) covers loader, TLS, stack and capture order. [Static shutdown](../proof/static_exit.rs) assumes ordered musl finalization and the exit-group ABI. |
| Rust std I/O and paths | [Stderr and formatting](../proof/native_diagnostic.rs) supply the write effects of the requested diagnostic, including fragment boundaries, descriptor identity, short writes and the returning error. [Path Debug](../proof/quoted_path.rs) supplies byte spelling and failure prefixes. [Unix coordinates](io-model.md#unix-path-coordinates) and the [directory cursor](io-model.md#directory-streams-during-recursive-removal) are dependency contracts. [Native probes](../verification/tests/contracts.rs) exercise unusual Unix path spellings. |
| Dependencies | [ELF borrows](io-model.md#artifact-source-offsets) depend on pinned `object`, vendor byte search and the standard cache and allocation APIs. [Archive lookup](../proof/archive_thin_api.rs) lends inline name prefixes at their original header address, checked by the [bounded object harness](../proof/archive_fields.rs). The set is assumed. Reservation preserves membership and supplies insertion space. Insertion adds the key and reports previous absence. Review evidence when [Cargo](../Cargo.lock) or [Nix](../flake.lock) pins change. |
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
| Kani | [Bounded harnesses](../verification/check-kani.sh) run standalone, as separate C ABI links and against the Cargo library. [Each report](../verification/kani-results.jq) must account for every selected harness and match Kani's property counts. Every reported cover must be satisfied. |
| Rust | [Cargo](../nix/native-tests.nix) tests the base and all-feature builds, lints all three feature configurations and checks rustdoc and MIR. |
| Process | [Native integration](../verification/check-process.sh) uses the actual shim and its pre-strip symbol image, GNU and static musl probes, Python process and fault drivers, and the installed Bash hook. |

Kani's gate checks consistency within a run. Harness selection and property
discovery remain tool assumptions. Detecting a source obligation that Kani
omits from both the counts and the results requires independent discovery.
The pinned Kani run checks actual offset arithmetic and native call operands
over each harness's stated bounds. A substituted scanner contract reduced
the caller's formula but its separate leaf proof timed out. The gate keeps
the scanner inline. Verus checks the unbounded traversal and its stopping law.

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
paths. The [proof package](../proof/Cargo.toml) uses the pinned Rustix and
`object` libraries and the Verus standard-library contracts.

Run from the repository root in `nix develop`.

```sh
cargo verus verify --manifest-path proof/Cargo.toml --frozen \
  --config 'source.crates-io.replace-with="vendored"' \
  --config "source.vendored.directory=\"$VERUS_VENDOR\"" \
  --fwd-verus-args-to roots -- --no-cheating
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
