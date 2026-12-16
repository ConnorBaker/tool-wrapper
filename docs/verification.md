# Verification

Verus proves individual laws and their composition under stated contracts.
A whole-program proof of every supported path is still open on both Linux
targets.
For example, [producer completion](../proof/public_producer.rs) requires
a zero wait word **and** successful signal restoration before an edit.
The kernel determines whether restoration succeeds.

[Proof inventory](#work-status-and-next-steps) ·
[Production connections](production-connections.md) ·
[Remaining obligations](#remaining-proof-obligations) ·
[Run the checks](#choice-of-verifier)

## Work status and next steps

Start with the [public API index](public-coverage.md) to find a method,
the [design](design.md) for its meaning or the [Linux model](io-model.md)
for its assumptions. The [wrapper guide](wrappers.md) describes caller
responsibilities.

Each entry names a law and its evidence. Follow the [production connections](production-connections.md)
for the source projections, build gates and native fixtures. References to
rejected changes describe what a check rules out. The [assumptions](#obligations-by-owner)
apply across entries. The [open list](#open-connections) tracks work needed
for an end-to-end claim.

### Entry and execution

- **Library entry.** The [entry proof](../proof/library_entry.rs) derives
  the executable name, vendor location and launcher arguments from the
  [original Unix bytes](../proof/path_coordinates.rs). Rejecting `/bin/tool`
  or dropping the initial dot breaks the path law. On success, the
  callback supplies the low exit byte. On error the wrapper attempts one
  [diagnostic](../proof/native_diagnostic.rs) on the current stderr and returns 1.

- **Public entry.** The [macro check](../verification/projections/library-entry.sh) checks
  all invocation arms in order. An earlier matching arm or an early
  return from initialization fails the check.

- **Static shim.** The [image check](../verification/tests/linked-startup.rs)
  reads the shipped executable using symbols from the same link. The
  [startup contract](io-model.md#startup) gives the wrapper proof its
  initial state and includes CPU feature initialization.
  On AArch64 it also checks the call to `forward_main` and the loads and
  stores of `argc`, `argv` and the saved byte. A one-byte shift fails.
  The [table proof](../proof/initializer_table.rs) rejects a displaced
  capture or wrong extent. [Relocation](../proof/musl_startup.rs) writes
  every slot once and leaves the input records intact.
  The [entry proof](../proof/exec_runtime.rs) follows
  [`forward_main`](../src/process/invocation.rs) through exec or
  [shutdown](../proof/static_exit.rs). The shim uses the library's
  [command builder](../proof/command_materialization.rs) with empty inputs.
  Using a fresh [caller-state cell](../proof/native_invocation.rs) or dropping
  argument zero fails. The [source check](../verification/projections/native-diagnostic.sh)
  rejects a second lookup or a startup diagnostic on success.

- **Direct exec.** [Forwarding](../proof/public_exec.rs) and
  [command admission](../proof/supervised_command.rs) preserve the selected
  program, arguments, working directory, environment, streams and hook
  order through [libc lookup](../proof/execvp.rs). On returning failure,
  the wrapper copies the failed command's program before
  [release](../verification/projections/public-exec.sh), attempts to restore close-on-exec on
  staged files and yields 127. The [Linux test](../verification/tests/descriptor_effects.py)
  injects a failed restoration and checks which slot stays enabled.

### Process lifecycle

- **Launch.** [Parent setup](../proof/native_parent.rs) saves the signal
  state, selects the process group and registers the supervisor after the
  existing hooks and optional lease. [Registration](../verification/projections/native-parent.sh)
  rejects an extra environment change. The [stdio guard](../proof/native_stdio_guard.rs)
  reserves missing slots before spawning. The [source check](../verification/projections/native-pipes.sh)
  rejects a spawn outside the guard. [Launch](../proof/launch_channel.rs) ties the
  error packet or child to one fork. Filtering out [parent PID 1](../proof/pre_exec.rs)
  breaks the proof. A [traced stop](../proof/launch_channel.rs) distinguishes
  a returning wait from a terminal status. EOF permits supervision. If the
  hook's exit takes effect, status 127 prevents the success callback.

- **Signal state.** [Setup and restoration](../src/process/signals.rs)
  preserve the original error and each attempted recovery. The
  [native adapter](../proof/native_signals.rs) checks the saved action,
  rollback, pending samples and mask on the same thread. The [caller proof](../proof/primary.rs)
  carries a pending `SIGCHLD` from successful setup to the sample before
  restoring its disposition, unless a receive could have consumed it.
  Failed launch does not bypass this law. Restoring an ignored disposition
  can discard the bit.

- **Forwarding and stops.** [Routing](../proof/routing.rs) and
  [job control](../proof/job.rs) pair sends and suspension attempts with
  received signals and child stops. The proof rejects a wrong process group,
  a skipped suspension or forwarding a shared-group continue without a fresh poll.
  [Terminal tests](../verification/tests/supervision.py) exercise actual shell jobs.

- **Process-group selection.** [Terminal observations](../proof/native_group.rs)
  select the inherited group when the controlling terminal opens, the
  caller's group is positive, and either that group is foreground or
  `tcgetpgrp` reports a positive group for a standard stream. Otherwise
  the child leads its group.
  The [policy](../src/process/group.rs) stops when it has enough observations.
  [Complete adapter checks](../verification/projections/native-group.sh) bind the calls the
  observation proof substitutes and check the terminal flag on both ABIs.

- **Wait and recovery.** The [caller proof](../proof/primary.rs) orders
  polls, retries and cleanup on the spawned child. Once a wait samples a
  waitable child, no further signal service is allowed. At most one wait
  consumes its full terminal word. [Cleanup](../src/process/reap.rs) preserves
  the supervision error. A zero exit during cleanup cannot authorize an edit.
  [Linux tests](../verification/tests/process_lifecycle.py) exercise rejection of
  implicit output pipes and failed restoration.

- **Completion.** [RunReport](../src/process/launch.rs) keeps the primary
  outcome and restoration results separate. [CLI conversion](../proof/report_cli.rs)
  preserves the setup error even when rollback fails. Launch failure
  calls for a diagnostic and 127. Child exit 127 skips that diagnostic.
  [Exit handling](../src/process/completion.rs)
  attempts to re-raise a terminating signal. [Kani](../proof/exit_status.rs)
  checks the requests and the `128 + signal` fallback.

- **Producer.** [Completion](../proof/native_completion.rs) runs the
  supplied callback once on authorization and preserves its error. The
  [Kani harness](../proof/completion_kani.rs) checks that failed restoration
  withholds the callback. Output APIs return launch failures without issuing
  the CLI launch diagnostic.

- **Composition.** The [top-level lemmas](../proof/lib.rs) connect returning
  supervision to the CLI report and tie direct edit and publication effects
  to the observed child status and restoration. They use the drivers'
  postconditions. The [static-entry proof](../proof/exec_runtime.rs) connects
  startup, capture and forwarding under the packaged process contracts.

- **Progress.** Under the [caller requirements](wrappers.md#before-supervising)
  and [progress conditions](io-model.md#wait-and-delivery-effects), the
  [wake proof](../src/process/wake.rs) covers coalesced notifications.
  [Wait](../proof/native_wait.rs) and [receive](../proof/native_delivery.rs)
  retries need an eventual reply other than `EINTR`. A hard error can end
  supervision without a status.

### Strong owner lifetime

[Command construction](../proof/tool_values.rs) preserves prepared words
and repeated captures. [Reference counts](../proof/native_arc.rs) and
[destruction](../proof/command_drop.rs) keep a slot live until its last strong
owner drops. [Child setup](../proof/child_setup.rs) carries the selected
streams and enabled files to exec. Closing a repeated capture early or
confusing a lease duplicate with an argument owner fails. The
[hook harness](../proof/kani.rs) also exercises actual Rust drops. Later
hooks must preserve any binding the application relies on.

### Inputs and response files

- **Paths.** [Directory alias selection](../proof/public_files.rs) takes
  a map and checks the candidate's device and inode against `.`. The
  configured caller reads one [environment snapshot](../proof/public_values_environment.rs).
  A parse error skips cwd and metadata lookup. Two lookups cannot count as one.

- **Reads.** [Open](../proof/response_open.rs) returns the version from
  the new descriptor. Swapping device and inode breaks the proof.
  [Stable reads](../proof/response_take.rs) give the whole file on success
  and a prefix on failure. Under the [progress assumptions](io-model.md#file-reads),
  a file that exactly fits must reach [decoding](../proof/response_walker.rs).
  A larger one cannot reach rewind. Decoding failure keeps the charge.

- **Staging.** [Anonymous inputs](../proof/response_stage.rs) write the
  requested bytes. The [slot conversion](../proof/public_files.rs) used
  for relocation and procfs paths must preserve even descriptors below 3.
  Reserve keeps a distinct writer. Losing an existing directory binding
  or [leaking a candidate](../proof/response_storage.rs) fails verification.
  Rewrite resumes after the editor or its destructor.

- **Traversal.** [Visit and rewrite](../proof/response_walker.rs) check
  the reached callbacks in order, including repeated words, relative
  resolution, partial progress and early stop. Skipping a child or
  storing after the first refused word breaks the
  [occurrence law](../src/response/model.rs).

- **Replay.** Every GNU walk has a finite [reference expansion](../proof/gnu_expansion.rs).
  Callbacks give a prefix of each matching expansion and all words on
  completion. [Child replay](../proof/response_walker.rs) after a rewrite
  requires direct exec without shell fallback. Unchanged includes must reopen
  the same file with stable bytes. Staged includes use the retained slot.
  [GNU](../verification/tests/response.py)
  and [Clang](../verification/tests/clang_config.py) fixtures cover concrete invocations.

- **Failure reports.** [Input errors](../src/files/read_error.rs) and
  [response diagnostics](../proof/response_diagnostic.rs) preserve the
  operation, context, cause and successfully written prefix. Dropping an
  errno, changing a word index or formatting a cause twice fails.

### Outputs and scratch space

- **Editor input.** [Admission](../proof/native_publication_io.rs)
  ties the [callback](../proof/public_producer_direct.rs) to the approved
  device, inode, size, open description and flags. [Status](../proof/native_direct_output.rs)
  preserves the requested lookup and its errno. Substituting an equally
  long file in the same slot breaks the proof.

- **Direct edits.** [Generated files and producers](../proof/public_producer_direct.rs)
  require a new or changed, singly linked regular entry matching the open file.
  [Cleanup](../src/files/direct.rs) checks its identity again before
  unlinking on editor failure. The [Linux fixture](../verification/tests/producer_effects.py)
  distinguishes the editor's error, a failed unlink and a late close
  error. A version change alone cannot identify the writer.

- **Publication.** [Reservation](../proof/native_reservation.rs) chooses
  create-only or replacement. [Publication](../proof/public_publication.rs)
  checks the editor reply, file sync, rename and directory sync against
  [native calls](../proof/native_publication_io.rs). The
  [outcome law](../src/output/publication.rs) preserves what each
  [result](design.md#deriving-staged-publication) establishes. A rename
  error cannot establish that the old entry remains.

- **Scratch.** [Acquisition](../proof/scratch_acquire.rs) ties the directory,
  lock, owner and marker to one candidate. The [public constructor](../proof/scratch_public.rs)
  preserves the driver's answer and name. Unmarked contents prevent
  clearing. An empty directory can receive a marker. [Release](../proof/scratch_lease.rs)
  rechecks the lock and name. A competing holder prevents removal.
  Hiding a removal error fails verification. [Stable IDs](../src/scratch/stable_id.rs)
  can collide.

### Editor panic and descriptor scope

The [compiler check](../verification/tests/editor-unwind.py) follows the unwind paths
of direct and staged editors. The borrowed file drops before staging removal.
A panicking byte editor cannot reach the resize. Abort has no such cleanup
edge. The [staging tests](../src/output/tests.rs) retain an open handle to
show that unlink does not undo earlier writes. These guarantees require
Rust's drop semantics and completing cleanup.

### Recursive directory stream ownership

[Recursive removal](../proof/scratch_tree.rs) tracks each operation on its
[open directory](../proof/native_dirstream.rs). Swapping a directory
descriptor or losing a close on error breaks the proof. Acquisition needs
finitely many binding races and cooperating lockers. Removal needs a stable
finite tree and can leave a partial tree on failure.
[Cleanup tests](../verification/tests/directory-unwind.py) cover exceptional paths.

### Artifact layout and byte transforms

- **Files and slices.** Under the [transfer conditions](io-model.md#artifact-source-offsets),
  [reads](../proof/artifact_read.rs) and [writes](../proof/native_artifact.rs)
  must implement the requested range. A file rewrite must apply the editor's
  decision. Allowing zero progress or swallowing an editor error fails.
  A failed snapshot skips the editor. A later failure can leave a resize or
  a partial write. [Kani](../proof/positioned_io.rs) checks signed offsets.

- **ELF.** With [successful reads](io-model.md#artifact-source-offsets),
  [admission](../proof/elf_wire_admission.rs) succeeds exactly for the
  [supported metadata](design.md#elf-sections). Each [64-byte row](../proof/elf_wire_tables.rs)
  keeps its position even on rejected inputs. Repeating row zero would
  make admission impossible and fails this proof. [Indexing](../proof/slice.rs)
  keeps the original input or [cache](../proof/once/index.rs) allocation.
  [Cache adapters](../verification/projections/elf-editor.sh) bind the empty initializer, retained
  slot lookup and insertion, and conversion to the native borrowed slice.
  [Kani](../proof/object_elf.rs) checks equal bytes at distinct offsets.

- **ELF edits.** The original bytes, name, version policy and storage
  limits determine the [plan](../src/artifact/elf.rs). Under the [I/O assumptions](io-model.md#artifact-source-offsets),
  [rejection](../proof/elf_wire_admission.rs) returns the first error with
  no edits. Success visits [all matches](../src/artifact/sections.rs) in order
  with [original bytes](../proof/elf_callbacks.rs). Skipping an empty match
  or swallowing a write error breaks the proof. The [adapters](../verification/projections/elf-editor.sh)
  must preserve the caller’s name and version policy.

- **Byte search.** The [pinned loops](../verification/projections/memchr-search.sh) return
  the first matching index or no match. The [proof](../proof/archive_search.rs)
  rejects a wrong alignment mask or an offset from a different allocation.

- **Archives.** [Physical headers](../proof/archive_api.rs) stop at a break.
  The pinned reader’s [decimal loop](../proof/archive_leaves.rs) rejects
  overflow. Its [inline names](../proof/archive_names.rs) give slash
  precedence over space. Kani checks bounded [fields](../proof/archive_fields.rs)
  and [equal names at different offsets](../proof/kani_object.rs). After
  [layout validation](../proof/archive_thin_api.rs), each [thin visit](../src/archive/thin.rs)
  borrows the matching header field or table slice. Skipping later
  [member lookups](../proof/archive_admission.rs) fails verification.
  With successful I/O and allocation,
  [normalization](../proof/archive_metadata.rs) must implement the plan or
  report malformed input exactly when no plan exists. A second pass
  [needs no writes](../proof/archive_normal_form.rs).

- **Byte operations.** [Splices](../src/byte_edits.rs) preserve untouched
  gaps, [quoting](../src/quoting.rs) preserves escape order, and
  [prefix maps](../proof/public_values.rs) select the last matching rule.
  [Store scanning](../proof/store_scan.rs) checks matches across block
  boundaries. [Blanking](../src/nix_store/blank.rs) leaves no candidate,
  so a second pass changes nothing.

### Index and arithmetic safety

[File ranges](../src/file_bytes.rs) and the [archive index](../src/archive/index.rs)
check mathematical ends and slice origins before narrowing. The
[layout proof](../src/archive/layout.rs) checks decimal sizes and physical
padding. [Kani](../proof/kani.rs) compares member ends against widened
arithmetic. [Option bounds](../src/response/option.rs) reject missing
words. These checks give no global memory, stack or runtime bound.

### Adjacent installation

The [hook](../nix/install-adjacent-wrapper.sh) compares the staged shim
before the exchange that switches the public and hidden names. The
[comparison proof](../proof/installer_compare.rs) catches same-length
corruption. [Shell control-flow checks](../verification/tests/installer-proof.py)
enumerate a finite model of name bindings and replies. [CBMC](../verification/check-kani.sh)
checks selected utility branches. The [Linux fixture](../verification/tests/install-adjacent-wrapper.sh)
exercises failed copy, sync and exchange.

## Remaining proof obligations

### Checked adapter bodies

At `506cc67`, the AArch64 Verus gate accepted conditional early returns in
the group and descriptor adapters, an ELF cache constructor with an already
pending error, skipped file rewrite operations or admission checks, and
discarded scratch path and directory observations. The table records the
production connections that now reject those changes. It also records checks
of the packaged build's inputs.

| Production obligation | Rejected change |
| --- | --- |
| [Group selection](../src/process/linux.rs) uses the observed policy before spawn. | Returning child-led before running the policy. [Source check](../verification/projections/native-group.sh) |
| [Terminal open](../src/process/linux.rs) opens `/dev/tty` read-only with `O_NOCTTY` and reports the result. | Returning `None` before the open. [Source check](../verification/projections/native-group.sh) |
| [Current group](../src/process/linux.rs) supplies the observed group, including zero. | Returning zero without calling `getpgrp`. [Source check](../verification/projections/native-group.sh) |
| [Foreground group](../src/process/linux.rs) probes the opened terminal and maps its reply. | Returning `None` without the probe. [Source check](../verification/projections/native-group.sh) |
| [Descriptor flags](../src/process/invocation.rs) performs the requested `F_GETFD` or `F_SETFD` and returns its reply. | Reporting success before calling `fcntl`. [Source check](../verification/projections/native-invocation.sh) |
| [ELF cache initialization](../src/artifact/object_elf.rs) starts with vacant slots and no pending error. | Preloading an error or a slot. [Source check](../verification/projections/elf-editor.sh) |
| [ELF cache slot adapters](../src/artifact/metadata_cache.rs) retain the observed record and expose its borrowed bytes. | Hiding a hit, changing the stored offset, or substituting an empty borrow. [Source check](../verification/projections/elf-editor.sh) |
| [File rewrite](../src/artifact.rs) snapshots, resizes and writes through the opened file. | Returning before snapshot, resize or write violates the proof's effect law. [Complete projected bodies](../verification/projections/artifact-mutation.sh) |
| [Artifact admission](../src/artifact.rs) checks append mode and hands the inspected file and length to its editor. | Skipping the flag read or shortening the editor's reported length. [Source check](../verification/projections/artifact-mutation.sh) |
| [Scratch acquisition](../src/scratch.rs) keeps the resolved path and the iterator's observed entry. | Changing the resolved path after success or discarding a returned entry. [Source projection and check](../verification/projections/scratch-lease.sh) |
| [Path diagnostics](../src/files.rs) use the original path's quoted byte spelling. | Panicking on an empty path before constructing its display value. [Source check](../verification/projections/native-diagnostic.sh) |
| The packaged shim and Rust gates use the Rustix backend checked by the descriptor and process proofs. | Enabling Rustix's `use-libc` Cargo feature. [Build check](../flake.nix) |
| The installer gate takes its shell function from the packaged hook and checks the programs invoked by name. | A shadow function that returns success without installing the shim. [Process gate](../verification/check-process.sh) |

### Open connections

| Open work | What closes it |
| --- | --- |
| **Library and static executable composition.** The [production map](production-connections.md) lists the maintained paths and evidence. | Audit each listed route against its law, including dispatch, error paths, cleanup and build selection. Account for each source substitution with a refinement or a named contract. Then establish the entry-point claims from those connected parts. |
| **Adjacent installation, tracked alongside the library and shim.** The byte comparison has a proof. The installed shell flow is finite-model checked and selected utility branches are bounded. The [process gate](../verification/check-process.sh) checks that the package and proof select the same shell source and utilities. | A whole-program claim for the installer also needs the shell interpretation and each utility's full effect connected to the [installation law](design.md#adjacent-installation) for all admitted histories. |
| **Two-target gates.** The [gate command](#choice-of-verifier) is shared by AArch64 and x86-64. | Record the four package test results on the final revision for each target. The current x86-64 run is outstanding. |

The [build checks](production-connections.md#build-selection) bind the
Rustix Linux backend assumed by the process and descriptor proofs. The
[startup contract](io-model.md#startup) is assumed. The linked-image
check attests to selected instructions and bindings. Other compiled Rust
bodies rely on compiler correctness.

### Obligations by owner

These contracts apply on `aarch64-linux` and `x86_64-linux`.

- **Linux.** The [process model](io-model.md#process-effects) takes syscall
  replies, errno, fork isolation, process identity, signal delivery,
  descriptor allocation and exec effects as given. The ordinary spawn proof
  requires an intact private channel. A failed close-on-exec update can
  delay EOF. Hard channel errors can panic. The unstable pidfd option is
  outside the ordinary spawn proof. Supporting it within the verified
  scope requires a separate launch-channel proof.

- **Runtime and CPU.** The [startup contract](io-model.md#startup) covers
  the loader, entry storage, stack, TLS and capture order. The proof assumes
  faithful Rust compilation, valid pointer provenance, and the specified
  allocation, atomics and instruction effects. Byte search needs accurate
  feature detection, same-cell loads and function-pointer round trips.

- **Filesystem.** Under the [file contracts](io-model.md#artifact-descriptors),
  keep file bytes, lengths and flags stable outside the
  specified edits. A checked name can change before unlink or rename.
  Keep bindings stable over that interval. Procfs must reopen the intended
  file. Publication assumes the parent already has a durable name, the
  producer reports write errors and storage honors both syncs.
  Recovery after interruption before the last sync is filesystem-specific.

- **Application.** Callbacks, custom formatters and destructors supply
  their own effects and may diverge or panic. Hooks may change process state
  before exec. Static transfer assumes ordinary nonprivileged images and no
  independent changes to the inherited state. The [editor and directory
  unwind checks](#editor-panic-and-descriptor-scope) cover selected Rust panic
  paths. The returning callback laws assume the callback returns. Native
  delivery and retry progress depend on the [scheduler and reply conditions](io-model.md#wait-and-delivery-effects).

- **Dependencies.** Rust supplies live pointers. A [typed borrow](../proof/elf_typed_reads.rs)
  needs the pinned POD layout and contiguous initialized bytes.
  [Deduplication](../proof/archive_hash_provider.rs) needs equal hashes for
  equal seeded inputs. Review changed source,
  configuration and ABI when [pins](../verification/rust-sources.sha256) move.
  The [installer contract](io-model.md#installer-effects) assumes shell
  interpretation, utility effects, stable bindings and atomic exchange.

### Consumers

Recheck each consumer's pin with its own tools. A compiler or linker can
interpret quotes, backslashes, list separators or response paths differently
from the configured grammar. Cargo feature unification in a consumer can
select Rustix's libc backend. The descriptor and process proofs require
`linux_raw`, as checked in the repository's own builds. A consumer accepting
a nonstandard ELF version must establish layout compatibility. A native
comparison covers the tested inputs and versions.

## Choice of verifier

- **[Verus](../proof/lib.rs)** checks the production Rust functions and
  source-derived adapters under their contracts. The [verification command](../verification/check.sh)
  runs with `--no-cheating`. Its counts refer to functions and lemmas.

- **Kani** checks Rust within each harness’s input and loop bounds,
  using the specified stubs. The [result check](../verification/kani-results.jq) requires every
  [listed harness and cover](../verification/kani-cases.json), including witnesses
  for error paths.

- **[Rust and Linux checks](../flake.nix)** compile feature configurations,
  inspect compiler output and the release image, and exercise actual Linux
  calls. A passing run establishes those cases only.

The default `nix develop` puts `verus` and `kani` on PATH and supplies
the pinned inputs. These commands run the repository suites and accept an
optional output directory for their reports.

```bash
verification/check.sh verus
verification/check.sh kani
```

Nix exposes the same commands and the Rust and process suites as
`tool-wrapper.passthru.tests`. Request them separately from the release build.
Formatting and pre-commit checks remain available through `nix flake check`.

```bash
nix build --option builders "" --no-link --keep-going -L \
  .#tool-wrapper.tests.{verus,kani,rust,process}
```
