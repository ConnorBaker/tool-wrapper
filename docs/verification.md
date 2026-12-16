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
for the shared Rust, adapter contracts, build gates and native fixtures. References to
rejected changes describe what a check rules out. The [assumptions](#obligations-by-owner)
apply across entries. The [open list](#open-connections) tracks work needed
for an end-to-end claim.

The [Verus entry point](../proof/lib.rs) imports the production Rust directly
and composes it with the model under named platform and dependency contracts.
The runner invokes Verus on that crate without generating executable sources.
The [production map](production-connections.md) records the evidence for each
route and the [open list](#open-connections) tracks the remaining composition claim.

### Entry and execution

- **Library entry.** The [entry proof](../proof/library_entry.rs) derives
  the executable name, vendor location and launcher arguments from the
  [original Unix bytes](../proof/path_coordinates.rs). Rejecting `/bin/tool`
  or dropping the initial dot breaks the path law. On success, the
  callback supplies the low exit byte. On error the wrapper attempts one
  [diagnostic](../proof/native_diagnostic.rs) on the current stderr and returns 1.

- **Public entry.** Verus checks the shared [invocation selection](../src/process/command_words.rs)
  and [entry driver](../src/process/entry.rs) under the [entry contracts](io-model.md#library-entry).
  A [compiled launcher](../verification/tests/launcher-entry.rs) exercises the public
  macro with a caller-provided argument zero, a raw non-UTF-8 operand, pathname
  rejection, adapter error and an initially absent standard descriptor.
  The compiled [standalone and pass-through fixtures](../verification/tests/startup_hooks.py)
  check constructor effects across exec.

- **Static shim.** The [image check](../verification/tests/linked-startup.rs)
  reads the shipped executable using symbols from the same link. The
  [startup contract](io-model.md#startup) covers successful relocation,
  libc and Rust initialization, including CPU feature initialization, and
  the handoff to the wrapper.
  The image check validates the initializer targets. On AArch64 it also
  checks the call to `forward_main` and the loads and stores of `argc`,
  `argv` and the saved byte. A one-byte shift fails. On x86-64 the check
  validates the linked relative relocation records for aligned, distinct
  writable destinations outside the records themselves.
  The [table proof](../proof/initializer_table.rs) rejects a displaced
  capture or wrong extent.
  The [entry proof](../proof/exec_runtime.rs) follows
  [`forward_main`](../src/process/invocation.rs) through exec or
  [shutdown](../proof/static_exit.rs) under this contract. It distinguishes
  lookup failure (status 1), overlay failure (status 127) and image
  replacement. Failures before the runtime reaches the wrapper lie
  outside this claim. The shim uses the library's
  [command builder](../proof/command_materialization.rs) with empty inputs.
  Using a fresh [caller-state cell](../proof/native_invocation.rs) or dropping
  argument zero fails. The [shared forwarding plan](../src/process/command_words.rs)
  diagnoses lookup failure or a missing filename. The [native startup fixture](../verification/tests/startup_hooks.py)
  checks lookup, transfer, exit status and diagnostic writes in the packaged shim.

- **Direct exec.** [Forwarding](../proof/public_exec.rs) and
  [command admission](../proof/supervised_command.rs) preserve the selected
  program, arguments, working directory, environment, streams and hook
  order through [libc lookup](../proof/execvp.rs). On returning failure,
  the wrapper copies the failed command's program before
  [release](io-model.md#in-place-command-admission), attempts to restore close-on-exec on
  staged files and yields 127. The [Linux test](../verification/tests/descriptor_effects.py)
  injects a failed restoration and checks which slot stays enabled.

### Process lifecycle

- **Launch.** [Parent setup](../proof/native_parent.rs) saves the signal
  state, selects the process group and registers the supervisor after the
  existing hooks and optional lease. The [Command registration contract](io-model.md#supervised-command-admission)
  preserves the other command fields. The [stdio guard](../proof/native_stdio_guard.rs)
  uses the [production driver](../src/process/stdio.rs) to reserve missing slots
  across the [command spawn contract](../proof/native_pipes.rs).
  The [lifecycle fixture](../verification/tests/process_lifecycle.py) checks spawn
  after closing standard slots. [Launch](../proof/launch_channel.rs) ties the
  error packet or child to one fork under the std spawn channel contract.
  The [shared child hook](../src/process/launch.rs) uses the returned parent,
  including PID 1. A [traced stop](../proof/launch_channel.rs) distinguishes
  a returning wait from a terminal status. EOF permits supervision. If the
  hook's exit takes effect, status 127 prevents the success callback.
  [Credential setup](../proof/command_setup.rs) and [environment capture](../proof/supervised_command.rs)
  use named Rust command contracts. The proof checks their composition
  with the wrapper. The [native lifecycle](../verification/tests/process_lifecycle.py)
  and [credential fixture](../verification/tests/credential_setup.py)
  exercise the corresponding effects of the built launcher.

- **Signal state.** [Setup and restoration](../src/process/signals.rs)
  preserve the original error and each attempted recovery. The
  [native model](../proof/native_signals.rs) composes the saved action,
  rollback, pending samples and mask on the same thread under the
  [libc and Linux contracts](io-model.md#signal-abi-and-fork).
  The [fork proof](../proof/fork_mask.rs) establishes continuous protection
  of the notification after successful libc mask saves, including when a
  later restore fails. A final mask sample cannot establish that the saves
  succeeded. The [native fixture](../verification/tests/process_lifecycle.py)
  checks the GNU and musl birth scopes on both success and rejection.
  The [caller proof](../proof/primary.rs)
  carries a pending `SIGCHLD` from successful setup to the sample before
  restoring its disposition, unless a receive could have consumed it.
  Failed launch does not bypass this law. Restoring an ignored disposition
  can discard the bit.

- **Forwarding and stops.** [Routing](../proof/routing.rs) and
  [job control](../proof/job.rs) pair sends and suspension attempts with
  received signals and child stops. The proof rejects a wrong process group,
  a skipped suspension or forwarding a shared-group continue without a fresh poll.
  The [production stop driver and reporting](../src/process/signals.rs) preserve
  the first operation error and separately record a failed disposition restoration.
  [Stop contracts](../proof/native_stop.rs) describe the ordered ABI effects.
  [Kani](../proof/signal_stop.rs) checks the production adapter against modeled
  calls with symbolic process and thread IDs and a possible prior restoration report.
  The libc implementation and Linux's scheduling and delivery are external contracts.
  [Terminal tests](../verification/tests/supervision.py) exercise actual shell jobs.

- **Process-group selection.** The [shared production driver](../src/process/group.rs)
  queries the controlling terminal, reads the current group when that open
  succeeds, and closes the temporary descriptor before any fallback probes.
  The fallback visits stderr, stdin and stdout through the first positive
  group. The [native proof](../proof/native_group.rs) instantiates the same driver,
  preserves the descriptor table and connects selection to the command's group
  argument. It uses the [terminal and command contracts](io-model.md#supervised-command-admission).
  The [native background job](../verification/tests/process_lifecycle.py)
  detects a probe of stderr before the temporary descriptor occupying it closes.

- **Wait and recovery.** The [caller proof](../proof/primary.rs) orders
  polls, retries and cleanup on the spawned child. Once a wait samples a
  waitable child, no further signal service is allowed. At most one wait
  consumes its full terminal word. [Cleanup](../src/process/reap.rs) preserves
  the supervision error. A zero exit during cleanup cannot authorize an edit.
  Verus checks the [production reaper](../src/process/waiting.rs) and
  [forwarding dispatcher](../src/process/forwarding.rs) under the
  [Rustix and Linux contracts](io-model.md#wait-and-delivery-effects).
  [Linux tests](../verification/tests/process_lifecycle.py) observe
  delivery to the selected recipient, check wait flags and inject both
  retryable and terminal errors.

- **Synchronous receipt.** The [shared receipt decoder](../src/process/wake.rs)
  distinguishes an interruption, another wait error, a child change and a
  forwardable signal. The [native refinement](../proof/native_delivery.rs)
  relates each result to the ordered receive and errno observations. The
  [libc and Rustix contracts](io-model.md#wait-and-delivery-effects) cover the
  native receipt and watched signal representation.

- **Completion.** [RunReport](../src/process/launch.rs) keeps the primary
  outcome and restoration results separate. [CLI conversion](../proof/report_cli.rs)
  preserves the setup error even when rollback fails. Launch failure
  calls for a diagnostic and 127. Child exit 127 skips that diagnostic.
  [Exit handling](../src/process/completion.rs)
  attempts to re-raise a terminating signal. The same driver orders
  ordinary returns and [terminal receipts](../proof/native_exit_signal.rs)
  under the [libc contracts](io-model.md#reporting-and-completion).
  [Kani](../proof/exit_status.rs) checks the requests and `128 + signal`.

- **Producer.** The [shared producer driver](../src/process/producer.rs)
  authorizes the callback, releases the lease in the selected order and
  preserves the callback error. [Native composition](../proof/public_producer.rs)
  connects that driver to command retirement and signal propagation. The
  [Kani harness](../proof/completion_kani.rs) checks that failed restoration
  withholds the callback. The [direct output driver](../src/files/direct.rs)
  runs its editor only after admission. Output APIs return launch failures
  without issuing the CLI launch diagnostic.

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
[destruction](../proof/command_drop.rs) derive that a slot remains live until
its last strong owner drops under the [Rust drop contract](io-model.md#strong-owner-occurrences).
[Child admission](../proof/launch_channel.rs) derives the installed streams and
enabled files from the [returning preparation receipt](../proof/child_setup.rs)
and the executed hook trace. The [hook harness](../proof/kani.rs) exercises actual
Rust drops. A [native test](../src/process/tests.rs) drops the tool and a
sibling command before launching the remaining command twice and checks
that the slot is retired on its final drop. Later hooks must preserve any
binding the application relies on.

### Inputs and response files

- **Paths.** [Directory alias selection](../proof/public_files.rs) takes
  a map and checks the candidate's device and inode against `.`. The
  configured caller reads one [environment snapshot](../proof/public_values_environment.rs).
  A parse error skips cwd and metadata lookup. Two lookups cannot count as one.

- **Reads.** [Open](../proof/response_open.rs) returns the version from
  the new descriptor. Swapping device and inode breaks the proof.
  Verus runs the [shared admission and read drivers](../src/files/read_budget.rs)
  with the [Linux adapter contract](io-model.md#file-reads). The
  [native fixture](../verification/tests/response.py) checks production
  dispatch, open flags and retries, and descriptor sampling and release.
  [Stable reads](../proof/response_take.rs) consume a prefix and return the
  whole file when the admitted measurement agrees. The std contracts cover seek, capped
  collection, allocation failure, and publicly observable error fields.
  The native fixture checks the cap per request, positive-count EOF, retry,
  and failure after consuming a prefix. Under the [progress assumptions](io-model.md#file-reads),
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
  [occurrence law](../src/response/model.rs). The shared production
  [traversal](../src/response/replay.rs), [loader](../src/response/load.rs)
  and [failure reporting selection](../src/response/issue.rs) carry the
  proof. The [native cases](../src/response/tests.rs) check the public
  entry points and [adapter contracts](io-model.md#response-files).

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
  error cannot establish that the old entry remains. The proof calls the
  [production reservation and publication drivers](../src/output/reservation.rs).
  The [returning dependency contracts](io-model.md#staged-output) carry the
  file effects. Native fault injection checks selected calls in the built
  public adapters, and Rust tests check their diagnostics and error sources.

- **Scratch.** [Acquisition](../proof/scratch_acquire.rs) composes the
  [production drivers](../src/scratch/acquire.rs) with the
  [Linux and Rust filesystem contracts](io-model.md#scratch-directory-contents).
  The constructor uses the shared result projection for its lease or
  original error and attempted name. Unmarked contents prevent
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

The MIR check establishes selected calls and cleanup edges in this crate.
It checks that supervision unwinds through the signal guard's destructor.
The [native signal regression](../src/process/linux/tests.rs) raises a panic
after the real guard is armed and checks the restored thread mask and
`SIGCHLD` disposition. Dropping a standard-library file relies on the
[descriptor contracts](io-model.md#file-descriptors-and-ownership).

The [generated-file core](../src/files/generated_state.rs) preserves the
original name, the sampled version and the primary edit error. Native
[`Display` tests](../src/files/generated.rs) exercise the formatted diagnostic.
Exact formatter fragments and interruption of nested formatting remain
outside that proof.

### Recursive directory stream ownership

The [recursive removal boundary](../proof/scratch_tree.rs) specifies
confinement in a stable finite tree and the allowed partial tree on
failure. Verus composes the returning library effect with the production
lease and publication drivers. The library's internal traversal and
descriptor retirement are assumed. The
[native probes](../nix/directory-unwind.nix) exercise retirement order,
returned errors, unwind and abort against GNU and musl std. Those cases
support the library contract. They cover selected executions.

### Artifact layout and byte transforms

- **Files and slices.** Under the [transfer conditions](io-model.md#artifact-source-offsets),
  [reads](../proof/artifact_read.rs) and [writes](../proof/native_artifact.rs)
  must implement the requested range. A file rewrite must apply the editor's
  decision. Allowing zero progress or swallowing an editor error fails.
  A failed snapshot skips the editor. A later failure can leave a resize or
  a partial write. The [pinned FileExt contracts](io-model.md#artifact-source-offsets)
  supply the transfer trace and its physical effects. [Kani](../proof/positioned_io.rs)
  checks signed offsets and errno sampling for single attempts. The
  [native staging fixture](../verification/tests/response.py) checks retry
  and a short successful write followed by a failed suffix.

- **ELF.** With [successful reads](io-model.md#artifact-source-offsets),
  [admission](../proof/elf_wire_admission.rs) succeeds exactly for the
  [supported metadata](design.md#elf-sections). Each [64-byte row](../proof/elf_wire_tables.rs)
  keeps its position even on rejected inputs. Repeating row zero would
  make admission impossible and fails this proof. [Indexing](../proof/slice.rs)
  keeps the original input or [cache](../src/artifact/metadata_cache.rs) allocation.
  The [ELF adapter contracts](production-connections.md#elf-adapter-contracts)
  bind vacant initialization, retained slot lookup and insertion, and the native
  reborrow. [Kani](../proof/object_elf.rs) checks equal bytes at distinct offsets.

- **ELF edits.** The original bytes, name, version policy and storage
  limits determine the [plan](../src/artifact/elf.rs). Under the [I/O assumptions](io-model.md#artifact-source-offsets),
  [rejection](../proof/elf_wire_admission.rs) returns the first error with
  no edits. Success visits [all matches](../src/artifact/sections.rs) in order
  with [original bytes](../proof/elf_callbacks.rs). Skipping an empty match
  or swallowing a write error breaks the proof. The [shared edit sequence](../src/artifact/sections.rs)
  checks the mode before planning with the caller's name and version policy,
  then executes the resulting plan.

- **Byte search.** The [ELF slice model](../proof/elf_wire_rows.rs) derives
  the prefix at the first delimiter from the [index law](../src/bytes.rs).
  The pinned vendor search follows the [slice contract](io-model.md#artifact-source-offsets).
  A [public ELF regression](../src/tests.rs) edits the same payload in
  memory and on disk when a long byte name has a second terminator after it.

- **Archives.** The [opener](../src/archive/read.rs) recognizes the caller’s
  bytes at offset zero. [Physical traversal](../src/archive/layout.rs) accounts
  for each positioned read and stops at the visitor’s break or first failure.
  [Thin traversal](../src/archive/thin.rs) completes layout validation before
  callbacks. It delivers the selected paths in order up to the first invalid
  name, and each delivered slice comes from its header or name-table offset.
  The [adapter contract](../proof/archive_thin_api.rs) supplies object’s
  snapshot admission and member lookup, and the standard set’s reservation
  and insertion behavior. [Kani](../proof/archive_fields.rs) checks the
  pinned parser through the production snapshot, including complete inline
  name and size fields and a bounded GNU name table.
  [Borrow checks](../proof/kani_object.rs) exercise equal bytes at distinct
  offsets and date trimming. With successful I/O and allocation, [metadata
  normalization](../src/artifact/metadata.rs) applies its plan in physical
  order and a [second pass requires no writes](../proof/archive_normal_form.rs).

- **Byte operations.** [Splices](../src/byte_edits.rs) preserve untouched
  gaps, [quoting](../src/quoting.rs) preserves escape order, and
  [prefix maps](../proof/public_values.rs) select the last matching rule.
  [Store scanning](../proof/store_scan.rs) composes the [production block driver](../src/nix_store/positioned.rs)
  with positioned reads and checks matches across block boundaries. The
  [public tests](../src/nix_store.rs) exercise early termination, file truncation
  and seek preservation. [Blanking](../src/nix_store/blank.rs) leaves no candidate,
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
before the exchange that switches the public and hidden names.
[Linux fixture](../verification/tests/install-adjacent-wrapper.sh)
checks refusal after a same-length byte change or comparison error and
exercises failures, lost replies and process death around copy, sync and
exchange. The [effect contracts](io-model.md#installer-effects) state the
premises for a proof over all admitted histories.

## Remaining proof obligations

### Checked adapter bodies

At `506cc67`, the AArch64 Verus gate accepted conditional early returns in
the group and descriptor adapters, an ELF cache constructor with an already
pending error, skipped file rewrite operations or admission checks, and
discarded scratch path and directory observations. The table records the
production connections that now reject those changes. It also records checks
of the packaged build's inputs. Group selection now uses the shared driver
and documented Linux terminal adapter contracts.

| Production obligation | Rejected change |
| --- | --- |
| [Response read](../src/files.rs) leaves room for a positive EOF probe after the measured number of bytes. | Reducing the cap by one can produce the same archive while skipping that probe. The [GNU response fixture](../verification/tests/response.py) rejects it. |
| [Forwarding](../src/process/forwarding.rs) issues exactly the requested direct or group attempt, except for the reserved group address. | Sending to the group for a direct request also reaches a peer. Skipping the PID 1 guard violates the verified address law. [Native forwarding cases](../verification/tests/process_lifecycle.py) |
| [Cleanup](../src/process/waiting.rs) keeps the owned PID and stops at the first terminal result or permanent error. | Retrying an interrupted probe permits a kill the original observation did not authorize. Returning an interrupted blocking wait gives up after an otherwise recoverable error. [Native wait fault injection](../verification/tests/process_lifecycle.py) |
| [Caller-state descriptor flags](../src/process/invocation.rs) perform the requested `F_GETFD` or `F_SETFD` and return its reply. | Reporting success before calling `fcntl`, changing the descriptor or flag, or hiding a terminal error. [Native constructor and restoration traces](../verification/tests/startup_hooks.py) |
| [ELF cache initialization](../src/artifact/object_elf.rs) starts with vacant slots and no pending error. | A successful first native read checks that an empty cache admits a load and returns its allocation. [Kani](../proof/object_elf.rs) |
| [ELF cache slot adapters](../src/artifact/metadata_cache.rs) retain the observed record and expose its borrowed bytes. | Hiding a hit, changing the stored offset, or substituting an empty borrow fails the [native allocation and offset harnesses](../proof/object_elf.rs). |
| [File rewrite](../src/artifact.rs) snapshots, resizes and writes through the opened file. | Returning before snapshot, resize or write violates the [shared rewrite law](../src/artifact/storage.rs). The [native tests](../src/tests.rs) exercise the recorded length after a partial rewrite. |
| [Artifact admission](../src/artifact.rs) checks append mode and hands the inspected file and length to its editor. | Skipping the flag read or shortening the editor's reported length violates the [shared admission law](../src/artifact/admission.rs). [Descriptor effect model](../proof/native_artifact.rs). |
| [Scratch acquisition](../src/scratch.rs) keeps the resolved path and the iterator's observed entry. | The [shared driver](../src/scratch/prepare.rs) cannot discard an entry in its admitted cursor model. The [native regressions](../src/scratch.rs) exercise real binding changes and recovery of nonempty leased directories. The Rust filesystem adapter implements the [cursor contract](io-model.md#directory-streams-during-recursive-removal). |
| [Path diagnostics](../src/files.rs) use the original path's quoted byte spelling. | Losing non-UTF-8 bytes, changing their escape spelling, or accepting more than the formatter's requested prefix. [Native formatter fixture](../src/files.rs) |
| The packaged shim and Rust gates use the Rustix backend checked by the descriptor and process proofs. | Enabling Rustix's `use-libc` Cargo feature. [Build check](../flake.nix) |
| The installer gate takes its shell function from the packaged hook and checks the programs invoked by name. | A shadow function that returns success without installing the shim. [Process gate](../verification/check-process.sh) |

### Open connections

| Open work | What closes it |
| --- | --- |
| **Library and static executable composition.** The [production map](production-connections.md) lists the maintained paths and evidence. | Establish the entry-point claims from the connected parts. Check that each compiled adapter satisfies its named contract through dispatch, error paths, cleanup and build selection. |
| **Adjacent installation, tracked alongside the library and shim.** The [process gate](../verification/check-process.sh) runs the packaged hook with the pinned utility bindings. Its injected faults cover selected histories. | Compose the [installation law](design.md#adjacent-installation) with the Bash and command effect contracts for all admitted histories. |
| **Two-target gates.** The [gate command](#choice-of-verifier) is shared by AArch64 and x86-64. | Record the four package test results on the final revision for each target. The current x86-64 run is outstanding. |

The [build checks](production-connections.md#build-selection) bind the
Rustix Linux backend assumed by the process and descriptor proofs. The
[startup contract](io-model.md#startup) is assumed. The linked-image
check attests to selected instructions and bindings. Other compiled Rust
bodies rely on compiler correctness.

### Proof consolidation

- The [launch proofs](../proof/launch_channel.rs) use the returning
  [child preparation receipt](../proof/child_setup.rs) and pinned error
  packet contract. They derive the installed image for response replay and
  relate the child's error or packetless exit to the parent report.
  [Native traces](../verification/tests/process_lifecycle.py) exercise the
  private channel and reaping. The [parent handoff](../proof/native_parent.rs)
  assumes that a successful spawn's child and live parent endpoints belong to
  the same fork receipt as the restored calling-thread mask and owed or
  pending `SIGCHLD`. Connect that receipt to the actual child passed to
  supervision's first wait.
- The [ELF proofs](../proof/elf_wire_admission.rs) take pinned `object`
  observations under the [ELF contracts](production-connections.md#elf-adapter-contracts).
  The wrapper still checks ranges, borrows, and edit order against the
  independent byte equations. [Kani](../proof/object_elf.rs) compares the
  actual `object` observations with the underlying bytes within its bounds.
- The [publication journal](../proof/native_publication_io.rs) records the
  driver's events with their native syscall and descriptor evidence. The
  same journal supports the caller report and subsequent cleanup.
- The [response recursion](../src/response/replay.rs) is shared. Connect the
  Unix adapter's [edit and owner handoff](../src/response.rs) directly to
  that proof, including disposal after a rejected edit and the final owner
  transfer. The [adapter proof](../proof/response_walker.rs) derives final
  delivery or retirement of a private stage given that proposal owners
  stay live and cannot capture its slot. Establish that
  premise from the public ownership API and the native descriptor contract.

### Obligations by owner

These contracts apply on `aarch64-linux` and `x86_64-linux`.

- **Linux.** The [process model](io-model.md#process-effects) takes syscall
  replies, errno, fork isolation, process identity, signal delivery,
  descriptor allocation and exec effects as given. The ordinary spawn proof
  requires an intact private channel. A failed close-on-exec update can
  delay EOF. Hard channel errors can panic. The unstable pidfd option is
  outside the ordinary spawn proof. Supporting it within the verified
  scope requires a separate launch-channel proof.

- **Rust std command.** The [command contracts](io-model.md#supervised-command-admission)
  assume the stdio and fork snapshot, ordered pre-exec hooks, packet delivery
  and the wait that follows a received error packet. In-place exec assumes command
  admission and the [ordered preparation effects](io-model.md#in-place-command-admission).
  Native fixtures cover [launch and packet failures](../verification/tests/process_lifecycle.py),
  [credential changes](../verification/tests/credential_setup.py), and
  [environment handling](../verification/tests/inherited-environment.py).

- **Runtime and CPU.** The [startup contract](io-model.md#startup) covers
  the loader, entry storage, stack, TLS and capture order. The proof assumes
  faithful Rust compilation, valid pointer provenance, and the specified
  allocation, atomics and instruction effects. Vendor byte search supplies
  the documented slice result after its own dispatch.
  [Static shutdown](../proof/static_exit.rs) assumes runtime cleanup and
  claims, ordered musl finalization, and the exit-group ABI. The image check
  validates selected handoff instructions. The program proof uses the
  contract's phase prefix and normal wait word.

- **Rust std diagnostics.** The [stderr contract](../proof/native_diagnostic.rs)
  supplies the accepted bytes and descriptor identity of returning writes.
  It assumes the pinned std formatter's ordered fragments, short-write
  behavior, observable error and handling of interruptions and closed
  descriptors. The [path formatter contract](../proof/quoted_path.rs)
  supplies Rust's Unix Path Debug spelling and failure prefix.
  The [native startup fixture](../verification/tests/startup_hooks.py)
  injects `EINTR`, `EBADF` and `EIO` into actual stderr writes. The
  [native path fixture](../src/files.rs) checks every failure prefix for a
  path with malformed UTF-8, a multibyte character and escapes.

- **Rust filesystem adapters.** The [scratch contracts](io-model.md#scratch-directory-contents)
  assume that pathname and descriptor status refer to the requested object,
  that directory cursors enumerate stable bindings, and that a returning
  recursive deletion prunes only the admitted subtree. The proof needs the
  caller's live slots restored after a cursor closes. The library's internal
  `opendir`, `fdopendir`, `readdir` and `closedir` schedules are outside
  this proof. The [unwind gate](../nix/directory-unwind.nix) observes the
  externally visible effects of selected failures in the shipped standard library.

- **Libc lookup.** The [lookup contract](../proof/execvp.rs) supplies the
  ordered syscall attempts and returning errno from the pinned GNU or musl
  `execvp`. The [native fixture](../verification/tests/exec-lookup.py)
  checks candidate order, a current-directory PATH field, denied-candidate
  precedence, literal slash paths and GNU shell fallback. Default paths,
  buffer limits and the full retry sets remain dependency assumptions.

- **Unix paths.** The [coordinate contracts](io-model.md#unix-path-coordinates)
  capture the lexical behavior of Rust's `absolute`, `Path::file_name` and
  `Path::parent`. The admitted publication path's coordinate and staged
  basename laws are proved under those contracts. The
  [native probe](../verification/tests/contracts.rs) exercises the actual
  APIs for rooted and relative paths, dot components, double slashes and
  non-UTF-8 bytes.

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

- **Dependencies.** Rust supplies live pointers. A [typed borrow](../proof/elf_wire_tables.rs)
  needs the pinned POD layout and contiguous initialized bytes.
  The [object ELF contract](io-model.md#artifact-source-offsets) supplies
  header and table requests, typed row casts and the name observation.
  Archive deduplication uses the standard set contract. Successful
  reservation preserves membership and supplies space for insertion.
  Insertion adds the key and reports whether it was absent. Verus assumes
  these operations and object’s archive lookup at the adapter boundary.
  Review the contracts and their evidence when the [Cargo](../Cargo.lock) or
  [Nix](../flake.lock) pins change.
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

- **[Verus](../proof/lib.rs)** checks shared production Rust and composes
  domain laws under the adapter contracts. The gate invokes Verus directly
  with `--no-cheating`. Its counts refer to functions and lemmas.

- **Kani** checks Rust within each harness’s input and loop bounds,
  using the specified stubs. The [result check](../verification/kani-results.jq)
  requires fresh, nonempty results from each invocation and a witness for
  every reported cover. Removing a Rust harness or cover is a coverage change
  reviewed against this inventory.

- **[Rust and Linux checks](../flake.nix)** compile feature configurations,
  inspect compiler output and the release image, and exercise actual Linux
  calls. A passing run establishes those cases only.

The default `nix develop` supplies the pinned tools, including `cargo kani`.
Ordinary Rust tests use Cargo. The native Rust probes are Cargo example
targets backed by the files in `verification/tests`. The package process gate
supplies the shipped shim, its pre-strip symbol image, GNU and musl probes
and the external utilities.
Its Python fixtures drive child processes, terminal sessions and injected
Linux syscall failures. The installer fixture exercises the actual Bash hook.

```bash
verus --crate-type lib --edition 2024 --no-cheating proof/lib.rs
verification/check-kani.sh
```

`cargo kani --lib --features publish -Z stubbing --cbmc-args --unwindset memcmp.0:9`
runs the library harnesses. The [full Kani runner](../verification/check-kani.sh)
also links the ABI models separately and checks every reported cover.
It accepts an optional report directory.

Nix exposes the full suites as `tool-wrapper.passthru.tests`. Request them
separately from the release build.
Formatting and pre-commit checks remain available through `nix flake check`.

```bash
nix build --option builders "" --no-link --keep-going -L \
  .#tool-wrapper.tests.{verus,kani,rust,process}
```
