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
| The static shim uses the captured caller state. Lookup failure returns 1, overlay failure returns 127, and success replaces the image. | The [static proof](../proof/exec_runtime.rs) composes the [startup dispatcher](../src/process/entry.rs), the [public forward proof](../proof/public_exec.rs), the [musl literal-path law](../proof/execvp.rs) and [shutdown](../proof/static_exit.rs). The startup cut supplies the original active environment pointer and inherited process frame. The [capture proof](../proof/native_invocation.rs) computes a byte from the query suffix. The startup contract identifies the later load’s source. | [Linked images](../verification/tests/linked-startup.rs) check capture and the AArch64 call to `Tool::forward`. [Kani](../proof/caller_state.rs) checks the restoration mask under symbolic replies and replacement after repeated saves. [Verus](../src/process/caller_hook.rs) rejects swallowing a non-EBADF flag error. [Native traces](../verification/tests/startup_hooks.py) distinguish a lost argument zero and a restore failure that incorrectly reaches the vendor. |
| Direct exec preserves command settings and hook order. On returning failure it copies the program name before releasing the command and attempts to restore descriptor flags. | [Command construction](../src/process/tool.rs), [installed Unix command assembly](../src/process/command_words.rs) and its [byte and hook law](../proof/command_materialization.rs), [installed exec return](../src/process/entry.rs), [public exec](../proof/public_exec.rs), [libc lookup](../proof/execvp.rs) and [stderr](../proof/native_diagnostic.rs). | Verus rejects changing argument zero or dropping the captured environment before lookup. [GNU and musl fixtures](../verification/tests/exec-lookup.py) distinguish inherited rows during the hook, the override during lookup, and restoration of the original environment pointer on return. [Direct descriptor faults](../verification/tests/descriptor_effects.py) distinguish the slot left enabled after a failed restoration. |

### Process lifecycle

| Law | Production and proof | Distinguishing evidence |
| --- | --- | --- |
| Reserve missing standard slots and select a group before spawn. Close the terminal probe before probing stderr, stdin and stdout in order. | [Group selection](../src/process/group.rs), [stdio guard and launch cut](../src/process/stdio.rs), [parent composition](../proof/native_parent.rs) and [spawn contract](../proof/native_pipes.rs). The [terminal actor](../proof/native_group.rs) carries the actual std `File` through selection and retirement. The selected group is stored through the installed std setter on the composed command. The [reservation actor](../proof/native_stdio_guard.rs) records the raw slot reply and the actual Rustix owner in the guard that determines the fork witness and endpoints. | [Native launch and group cases](../verification/tests/process_lifecycle.py) trace the exact tty flags and interrupted open retry under GNU and musl, then the owning query and close before probing stderr, stdin and stdout, including an `EBADF` reply from the still-vacant stderr slot. They check the raw descriptor number, flag command and zero ABI word. They also observe channel reaping and receiver retirement before reverse-order placeholder closes, plus stdin EOF and output peers. |
| Child preparation preserves the selected streams and high descriptors. Ordered hooks permit exec, return a setup error, or take the packetless exit path. | The [registered Linux closure](../src/process/linux/child_hook.rs) checks the saved setup law, the Rustix calls and the exact libc exit status. Its [contract](../proof/std_command.rs) follows the registration identity. The [preparation receipt](../proof/child_setup.rs) and [paired launch channel](../proof/launch_channel.rs) compose the child law with std. | Verus rejects a registered closure that skips its body and returns success. [Native launch traces](../verification/tests/process_lifecycle.py) exercise packet errors, fork and reaping. [Credential](../verification/tests/credential_setup.py) and [environment](../verification/tests/inherited-environment.py) probes check the adapter. |
| Save and restore state on the launching thread. Preserve a pending child notification until a receive or disposition change can consume it. | [Signal drivers](../src/process/signals.rs), [one raw observation per effect receipt](../proof/native_signals.rs), [fork mask](../proof/fork_mask.rs) and [caller proof](../proof/primary.rs). | Verus rejects omitting the optional musl unmask and restoring with `SIG_BLOCK`. [GNU and musl birth traces](../verification/tests/process_lifecycle.py) check continuous fork protection. [Kani](../proof/signal_restore.rs) checks save and restore order. |
| Classify received signals, select the recipient, and suspend or resume in order. Keep the first stop error and report restoration separately. | The [driver's stop decision](../src/process/supervision.rs) uses the owned poll and the delivered request. Routing and the [job law](../proof/job.rs) project the current stop from the same wait history. The [installed stop driver](../src/process/signals.rs) satisfies the [ordered stop and reporting law](../proof/native_stop.rs). | Verus rejects retaining a stale stop after a continued wait, suspending for mismatched signals and promoting a restoration error ahead of an earlier stop error. [Kani](../proof/signal_restore.rs) checks ABI operands and combined failures. [Terminal jobs](../verification/tests/supervision.py) distinguish recipients and poll-before-continue. |
| Wait on the owned PID and consume at most one terminal word. Preserve the supervision error through cleanup. | The [installed wait driver](../src/process/waiting.rs) checks the Rustix PID, flags, retry policy, status bits and errno. The [Rustix contract](../proof/std_wait.rs) records each attempt. The [wait observer](../proof/native_wait.rs) places those replies on the child timeline. [Cleanup](../src/process/reap.rs) composes these results under the [progress contract](io-model.md#wait-and-delivery-effects). The [launch driver](../src/process/launch.rs) carries the result of that cleanup into release as an erased receipt. | Verus rejects changing the wait PID or request, clearing the core-dump bit, or substituting a different cleanup result at release. [Native faults](../verification/tests/process_lifecycle.py) distinguish interrupted probes from blocking retries and check the kill and wait targets. |
| Keep the primary result and restoration report. A launch error and child exit 127 have distinct reports. Editing requires a zero terminal word and successful restoration. | The [producer driver and completion law](../src/process/producer.rs) serve the [public composition](../proof/public_producer.rs) directly. The [exit directive interpreter](../src/process/completion.rs) is shared by the installed path and [proof adapter](../proof/report_cli.rs). | [Native reports](../src/process/tests.rs) distinguish the two 127 cases. [Kani](../proof/completion_kani.rs) rejects releasing scratch before retiring the callback when restoration fails after exit zero. [Exit harnesses](../proof/exit_status.rs) check re-raise and fallback. |

### Staged command lifetime

A prepared command takes sole ownership of its staged files. Its
[destructor](../src/files/hook.rs) and the [retirement proof](../proof/command_drop.rs)
restore flags before releasing the files under the [Rust drop contract](io-model.md#retiring-a-batch).
[Native tests](../src/process/tests.rs) check repeated launch and independent
command retirement. The [descriptor fault trace](../verification/tests/descriptor_effects.py)
distinguishes skipped restoration and lost closes after partial enable.
[Kani](../proof/kani.rs) checks the actual restoration callback.

### Inputs and response files

| Law | Production and proof | Distinguishing evidence |
| --- | --- | --- |
| Resolve a cwd alias by followed device and inode using one environment snapshot. | [Remapping](../src/path_prefix_map/remap.rs), [native paths](../proof/public_files.rs) and [snapshot](../proof/public_values_environment.rs). | [Cwd cases](../src/path_prefix_map.rs) distinguish path spelling from followed identity. |
| Admit a regular input on its opened descriptor, respect the budget and charge bytes before decoding. | [Read driver](../src/files/read_budget.rs), [open receipt](../proof/response_open.rs), [installed File](../src/files/regular_file.rs), and [stream law](../proof/response_take.rs). The read state follows from the seek replies and one capped read receipt on the opened owner. | [GNU response traces](../verification/tests/response.py) check both seek operands and the slot, distinguish a positive EOF probe from a synthetic end at zero cap, and check failure after a consumed prefix. |
| Admit each word through the first refusal. Stage requested bytes, relocate the slot when needed and release failed candidates. Reserve keeps a separate writer. | [Shared staging](../src/files/staged.rs), [installed memfd and File retirement](../src/files/open.rs), [staging effects](../proof/response_stage.rs), [slice iterator contract](io-model.md#response-files) and [anonymous input contract](io-model.md#anonymous-input-failures). | [Native descriptor effects](../verification/tests/descriptor_effects.py) and [Kani](../proof/response_storage.rs) check exact admission of equal words, low-slot relocation and candidate release after a partial write. |
| Visit each occurrence in order through the first refusal or break. An editor's decision selects both the replacement and which owners stay live. | One [Rust edit function](../src/response/replay.rs) transfers or retires the returned owners before validating the prefixed word. The traversal checks [completed or cut intervals](../src/response/chronology.rs) of one reply ledger. Closing a group [derives the final word of its interval](../src/response/render.rs) and preserves its other words. The [shared adapter](../src/response/replay.rs) calls the original closure. The [walker proof](../proof/response_walker.rs) uses the [returning callback contract](io-model.md#response-files). | Verus rejects skipping the visitor, discarding a selected replacement and validating any spelling other than the complete NUL-free replacement. [Native tests](../src/response/tests.rs) distinguish equal words at different slots, missed visits to equal paths and editor-before-owner release. [Kani](../proof/response_owners.rs) exercises public rewrite ownership. |
| Deliver the classifier's typed value. Stage the completed, changed replay of the child just read. | [Shared traversal](../src/response/replay.rs), [child staging](../src/response/include.rs) and [adapter trace](../proof/response_walker.rs). Native execution and the adapter share the edit and staging decision paths. The adapter derives chronological replies from those completed receipts. | Verus rejects a substitute with equal projected bytes, a stage missing the child's read, and an unchanged return after a successful child edit. Shared references compare by referent value in the [Verus type model](https://verus-lang.github.io/verus/guide/reference-types.html#shared-reference-t). |
| GNU callbacks deliver the original expansion or its exact prefix at a cut. After a successful rewrite, the child expands the accepted arguments at the native depth under the [reopen contract](io-model.md#response-files). | One [reference expansion](../proof/gnu_expansion.rs) follows the same group and child cuts as the [shared walk](../src/response/replay.rs). The [launch proof](../proof/response_walker.rs) binds staged images to the installed descriptors. | [Native tests](../src/response/tests.rs) stop at every callback in a nested expansion. [GNU](../verification/tests/response.py) checks the vendor attempt limit and replay through procfs. [Clang](../verification/tests/clang_config.py) checks its config syntax. |
| Report the failing operation, cause, word and emitted prefix. | [Read errors](../src/files/read_error.rs), [response diagnostics](../proof/response_diagnostic.rs) and [path formatting](../proof/quoted_path.rs). | [Native formatter](../src/files.rs) checks failure prefixes for a path with malformed UTF-8, multibyte characters and escapes. |

### Outputs and scratch space

| Law | Production and proof | Distinguishing evidence |
| --- | --- | --- |
| Direct edit requires a new or changed, singly linked regular file matching the sampled entry. Cleanup rechecks identity and preserves the primary error. | The [direct driver](../src/files/direct.rs) checks the exact result and cleanup prefix. [Native open and status](../proof/native_direct_output.rs) and the [producer proof](../proof/public_producer_direct.rs) carry the actual opened `File` through cleanup and release its open description. | Verus rejects admission on inode equality alone when the version changed. [Producer effects](../verification/tests/producer_effects.py) distinguish editor, unlink and late close errors. [Kani](../proof/direct_close.rs) checks close results. [Rust tests](../src/files/generated.rs) check typed errors and diagnostics. |
| Use the held descriptor for file status and preserve the directory, spelling and follow mode for pathname status. | [Installed metadata](../src/file_identity.rs) records both Rustix calls on the [shared native history](../proof/native_publication_io.rs). | Verus rejects changing the actual follow flag. [Kani direct status](../proof/native_direct.rs) rejects swapping device and inode and checks the other version fields. [Kani destination lookup](../proof/native_publication.rs) checks the directory, name, flags and distinct replies. |
| Preserve the borrowed descriptor across the metadata and flag checks. Reject a changed length before invoking the editor. | [Artifact admission](../src/artifact/admission.rs) composes actual metadata and [`F_GETFL`](../src/artifact/positioned_file.rs) on the same [descriptor history](../proof/native_publication_io.rs). | Verus rejects dropping the length check or testing a different status bit. [Rust tests](../src/tests.rs) distinguish a size change or a change to append mode through an alias. |
| Publish after producer and editor admission. Use the coordinates captured at reservation. Preserve the meaning of sync and rename replies, including uncertainty. | [Reservation](../src/output/reservation.rs) captures the coordinates. The [publication driver](../src/output/publication.rs) proves that the first rejecting effect determines the result. The [public proof](../proof/public_publication.rs) and [native owner history](../proof/native_publication_io.rs) derive lookup and rename operands from the admitted staged path. The owner proof derives the same open description at every native cut, including editor effects, and checks reverse-order retirement. | Verus rejects skipping parent close, substituting directory bytes for the basename, and checking the editor's descriptor identity only at entry and exit. [Native faults](../verification/tests/producer_effects.py) and [Kani](../proof/native_publication.rs) distinguish pre-rename failure, unknown rename and unknown durability. |
| Retire the reserved directory after the preceding publication or caller effects. Keep the original cleanup result and any partially removed subtree. | [Installed TempDir close](../src/output/directory.rs) consumes the real owner. [Reservation cleanup](../proof/native_reservation.rs) projects its returning observation onto the same native history, preserving prior slots. Implicit rollback uses the [pinned Drop contract](io-model.md#staged-output). | Verus rejects replacing a cleanup error with success. [Producer effects](../verification/tests/producer_effects.py) distinguish descriptor retirement before recursive removal. |
| A scratch lease binds the resolved path, lock and marker. Release rechecks the binding and reports the first removal failure. | [Acquisition](../src/scratch/acquire.rs), [native observation contracts](../proof/scratch_acquire.rs), [preparation](../src/scratch/prepare.rs), [release](../src/scratch/cleanup.rs), [lease proof](../proof/scratch_lease.rs) and [ID framing](../src/scratch/stable_id.rs). [Installed entry clearing](../src/scratch/cursor.rs) reads the returned entry's type and uses its same path for the selected removal. The ordered live-stream and retirement connection remains in the [ReadDirectory contract](../proof/scratch_acquire.rs). | Verus rejects a substituted removal path and a wrong removal branch. [Native preparation faults](../verification/tests/process_lifecycle.py) distinguish a successful unlink prefix before the returned recursive error. Verus and the [native permission handoff](../src/scratch.rs) reject reuse of the pre-lock sample. The native rebinding test distinguishes a symlink from the held description. Other lease cases distinguish unmarked contents and a competing holder. Stable IDs can collide. |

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
| Admit supported ELF metadata and visit matching sections in order, including empty matches. The first rejection precedes edits. | [Table driver](../src/artifact/table_driver.rs), [plan](../src/artifact/elf.rs), [editing](../src/artifact/sections.rs), [installed row observation](../src/artifact/object_row.rs) and [admission proof](../proof/elf_wire_admission.rs) under the [object contract](io-model.md#artifact-source-offsets). | The compiler checks the [shared wire coordinates](../src/artifact/object_layout.rs) against pinned `object` fields. [Kani](../proof/object_elf.rs) checks exact reads, retained errno and equal bytes at distinct offsets. The [allocation harness](../proof/elf_allocation.rs) checks failure before a read. [Compiled MIR](../verification/tests/editor-unwind.py) checks the mode gate and plan before editing. [Native ELF cases](../src/tests.rs) check diagnostics and first-terminator name matching. |
| Traverse headers in physical order through break or first error, tying each event to its actual reader and visitor state. Thin selection and normalization derive their plans from one admitted physical prefix. Thin delivery carries the source of each name loan into its callback. A second successful normalization needs no writes. | [Open and read](../src/archive/read.rs), [layout](../src/archive/layout.rs), [thin walk](../src/archive/thin.rs), [adapter](../proof/archive_thin_api.rs), [metadata edits](../src/artifact/metadata.rs) and [idempotence](../proof/archive_normal_form.rs). | [Kani](../proof/archive_fields.rs) runs the pinned reader through the production snapshot. [Borrow cases](../proof/kani_object.rs) distinguish equal bytes at different offsets and exercise date trimming. |
| Preserve untouched bytes, escape order and last matching prefix. Detect store hashes across read boundaries. Require a whole-component store prefix and reject later `..`. | [Splicing](../src/byte_edits.rs), [quoting](../src/quoting.rs) and [prefix maps](../proof/public_values.rs) check their byte laws. The [public scan](../src/nix_store.rs) and [block law](../src/nix_store/positioned.rs) partition one raw pread history on the borrowed description under the [pinned FileExt contract](io-model.md#artifact-source-offsets). [Store path and hash](../src/nix_store.rs) under the [Unix path contract](io-model.md#unix-path-coordinates) and [blanking](../src/nix_store/blank.rs). | Verus and the [native store tests](../src/nix_store.rs) reject restarting each block at zero. Native checks also exercise component spelling, truncation, early stop and seek preservation. |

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
distinguishes same-length corruption and comparison errors. A failed write
and failed cleanup leave a strict source prefix at the private name and
preserve the original public inode without reaching comparison. The fixture
also tests lost replies and process death around copy, sync and exchange
under the [installer effect contracts](io-model.md#installer-effects).

## Remaining proof obligations

### Open connections

Close a connection at the production call or return that supplies the
proof's premise. Carry the observed value, owned resource or effect through
that handoff. Check that changing the handoff can fail the composed proof.

| Boundary | What remains |
| --- | --- |
| Static shim | The [static proof](../proof/exec_runtime.rs) projects the public overlay under the [startup contract](io-model.md#startup). The reset, registered callback, libc and retirement observations must describe one task. The [image check](../verification/tests/linked-startup.rs) and [fault trace](../verification/tests/startup_hooks.py) connect selected linked instructions and the first failed descriptor mark. Attach the live callback and terminal observations to that same task. |
| Direct exec | Join actual callback dispatch, descriptor retirement and the replacement or returning lookup failure on one actor under the [in-place contract](io-model.md#in-place-command-admission). [Ordered process proof](../proof/supervised_command.rs) |
| CLI diagnostics | Join the [installed stderr lock](../src/diagnostic.rs) to the [returning write receipt](../proof/native_diagnostic.rs) for errors with effect-free spelling. Caller-supplied `Display` runs as an external effect during formatting. [Contract](io-model.md#reporting-and-completion) · [Native write faults](../verification/tests/startup_hooks.py) |
| Parent spawn | Join the actual fork to the descriptor actor that carries the raw probe replies and placeholder owners. Bind the registered closure's signal view to that same child's live state. The [native hook trace](../verification/tests/process_lifecycle.py) matches the fork PID, that child's hook calls and the parent's wait, including injected hook errors. [Installed handoff](../src/process/stdio.rs) · [Fork receipt](../proof/std_child.rs) · [Paired report](../proof/native_parent.rs) |
| Scratch acquisition | Join actual open, lock, cursor and no-follow marker observations and retirement to the [directory actor](../proof/native_dirstream.rs). One borrowed lease supplies the stream’s procfd spelling. The [admission receipt](../src/scratch/acquire.rs) ends after preparation retires the stream. Verus rejects returning the earlier lookup state. [Cursor adapter](../src/scratch/cursor.rs) |
| Unused output editor | Connect captured destructor effects on early publication and direct exits and in the generated-byte proof adapter. [Admission decision](../src/artifact/admission.rs) · [Direct rejection check](../src/files/generated.rs) |
| Publication filesystem | The returning staging-directory cleanup cut follows the open, status, sync, rename and retirement timeline. The dependency contract supplies recursive effects under a stable namespace and Rust drops lexical owners during rollback. The borrowed file supplies append status through the [same flag probe](../src/artifact/positioned_file.rs) as artifact admission. The [owner history](../proof/native_publication_io.rs) derives the live description at each cut. Verus rejects preserving it only at the editor's endpoints and rejects syncing the staged file in place of its parent. Kani checks lookup, rename, direct unlink and up to three interrupted sync attempts. [Filesystem contracts](io-model.md#staged-output) |
| Private response-stage owner | Join the [installed memfd and File retirement](../src/files/open.rs) to the traversal’s [owner history](../proof/response_walker.rs), including positioned writes, relocation and callback effects. The return law identifies each internal owner transferred or closed by the [production retirement loop](../src/files/staged.rs). [Callback import check](../proof/response_owners.rs) · [Reopen contract](io-model.md#response-files) |
| Staged command lifetime | Join the actual staged callback registration, flag restoration and ordered File retirement on one installed command. [Retirement proof](../proof/command_drop.rs) · [Rust drop contract](io-model.md#retiring-a-batch) · [Native descriptor trace](../verification/tests/descriptor_effects.py) |
| ELF dependency | [Installed slots](../src/artifact/metadata_cache/slot.rs) use one erased insertion authority. Tie every copied `ReadRef` at the `object` boundary to the same file and cache. Preserve cold-read order, original errors and the location of each returned slice. A successful cache hit can be omitted from the I/O history when it returns the same loan and changes no state. [Unbounded cache law](../proof/elf_wire_admission.rs) · [Bounded installed cache and origin checks](../proof/object_elf.rs) |
| Adjacent installer | Compose the [installation law](design.md#adjacent-installation) with Bash and utility effects for all admitted histories. Native faults cover selected histories. |
| Target check | All four [suites](#choice-of-verifier) passed locally on AArch64 at `37ad688cc7c5`. The x86-64 suite is deferred. |

### Producer report ownership

[Producer completion](../src/process/producer.rs) derives admission and the
callback and scratch retirement order from one complete report. The CLI then
consumes that report to select the error or status. Captured errors may have
user-defined destructors, so dropping fields early can change unwind effects.
The [direct producer](../proof/public_producer_direct.rs) derives preflight
from the actual first lookup. If that lookup rejects the output, the original
editor retires before the command and supervision never starts.

### Obligations by owner

| External owner | Assumptions used by these proofs |
| --- | --- |
| Linux and filesystem | [Syscalls, scheduling and signals](io-model.md#process-effects), [stable admitted descriptors and aliases](io-model.md#artifact-descriptors), procfs reopen and [stable sampled names and sync effects](io-model.md#staged-output). Publication assumes a durable parent name, a producer that reports write errors and storage that honors both syncs. |
| Rust std command and libc | [Unix command words](io-model.md#unix-command-words) assumes std byte conversion, sticky rejection and argument storage. [Ordinary spawn](io-model.md#supervised-command-admission) assumes an intact channel, ordered preparation, a wait after a received error packet, exact `Child` field projections and stdin descriptor retirement on drop. A failed close-on-exec change can delay EOF. Hard channel errors can panic. The nightly pidfd option needs a separate channel proof. Explicit supplementary groups, chroot and session creation need setup contracts. [In-place exec](io-model.md#in-place-command-admission) uses ordered preparation. [GNU or musl lookup](io-model.md#program-lookup-and-image-replacement) supplies default paths, buffer limits and the full retry set. |
| Compiler, runtime and CPU | Faithful compilation, valid pointer provenance, allocation, atomics and instruction effects. [Startup](io-model.md#startup) covers loader, TLS, stack and capture order. [Static shutdown](../proof/static_exit.rs) assumes ordered musl finalization and the exit-group ABI. |
| Rust std I/O and paths | [Stderr and formatting](../proof/native_diagnostic.rs) supply the write effects of the requested diagnostic, including fragment boundaries, descriptor identity, short writes and the returning error. [Path Debug](../proof/quoted_path.rs) supplies byte spelling and failure prefixes. [Unix coordinates](io-model.md#unix-path-coordinates) and the [directory cursor](io-model.md#directory-streams-during-recursive-removal) are dependency contracts. [Native probes](../verification/tests/contracts.rs) exercise unusual Unix path spellings. |
| Dependencies | [ELF borrows](io-model.md#artifact-source-offsets) depend on pinned `object`, vendor byte search and the standard cache and allocation APIs. [Archive lookup](../proof/archive_thin_api.rs) lends inline name prefixes at their original header address, checked by the [bounded object harness](../proof/archive_fields.rs). The set is assumed. Reservation preserves membership and supplies insertion space. Insertion adds the key and reports previous absence. Review evidence when [Cargo](../Cargo.lock) or [Nix](../flake.lock) pins change. |
| Application and tools | Returning laws require returning callbacks. Custom formatting, destructors and hooks supply their own effects. Static transfer assumes ordinary nonprivileged images and stable inherited state. [Installer effects](io-model.md#installer-effects) assume shell interpretation, utility effects, stable bindings and atomic exchange. |

### Consumers

Check consumer response grammars against the real compiler or linker.
A consumer accepting an additional ELF version supplies layout compatibility.
Cargo feature unification can select Rustix's libc backend. The descriptor
and process proofs use `linux_raw`, checked in the [build](../nix/package.nix).

### Redesign size

These counts compare the local redesign starting tree with the published
AArch64 checkpoint `37ad688cc7c5`.

| Scope | Start | Checkpoint | Change |
| --- | ---: | ---: | ---: |
| Compiler-expanded library, `publish` | 9,383 | 9,108 | −275 |
| Rust under `proof/` | 41,045 | 37,453 | −3,592 |
| Rust under `src/`, including annotations and tests | 29,569 | 31,584 | +2,015 |

The expansion excludes blank, comment and attribute lines and includes compiler
derives. The physical `src/` and `proof/` total decreased by 1,577 lines.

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

The callback proofs use explicit mutable state and returning effect receipts.
These receipts preserve effects that occurred before `Err`. Translating the
callbacks would still require the Linux and library contracts. Aeneas tracks
translation of the generic mutable callback shape. Anneal requires call
summaries for external effects.
[Aeneas callback issue](https://github.com/AeneasVerif/aeneas/issues/1575) · [Anneal trust model](https://github.com/google/anneal/blob/3f2abe53d96e922ccb60ebf45ceb226d3820ca2d/docs/trust-model.md#L508-L522)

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
