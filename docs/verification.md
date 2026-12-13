# Verification

Verus proves individual laws and their composition under stated contracts.
A whole-program proof of every supported path is still open on both Linux
targets.
For example, [producer completion](../proof/public_producer.rs) requires
a zero wait word **and** successful signal restoration before an edit.
The kernel determines whether restoration succeeds.

[Proof inventory](#work-status-and-next-steps) ·
[Remaining obligations](#remaining-proof-obligations) ·
[Run the checks](#choice-of-verifier)

## Work status and next steps

Start with the [public API index](public-coverage.md) to find a method,
the [design](design.md) for its meaning or the [Linux model](io-model.md)
for its assumptions. The [wrapper guide](wrappers.md) describes caller
responsibilities.

Each entry links a production refinement or a check that distinguishes
an incorrect result. References to rejected changes describe what a proof
rules out. The [assumptions](#obligations-by-owner) apply across entries.

### Entry and execution

- **Library entry.** The [entry proof](../proof/library_entry.rs) derives
  the executable name, vendor location and launcher arguments from the
  [original Unix bytes](../proof/path_coordinates.rs). Rejecting `/bin/tool`
  or dropping the initial dot breaks the path law. On success, the
  callback supplies the low exit byte. On error the wrapper attempts one
  [diagnostic](../proof/native_diagnostic.rs) on the current stderr and returns 1.

- **Public entry.** The [macro check](../nix/library-entry.nix) checks
  all invocation arms in order. An earlier matching arm or an early
  return from initialization fails the check.

- **Static shim.** The [image check](../nix/tests/linked-startup.rs)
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
  argument zero fails. The [source check](../nix/native-diagnostic.nix)
  rejects a second lookup or a startup diagnostic on success.

- **Direct exec.** [Forwarding](../proof/public_exec.rs) and
  [command admission](../proof/supervised_command.rs) preserve the selected
  program, arguments, working directory, environment, streams and hook
  order through [libc lookup](../proof/execvp.rs). On returning failure,
  the wrapper copies the failed command's program before
  [release](../nix/public-exec.nix), attempts to restore close-on-exec on
  staged files and yields 127. The [Linux test](../nix/tests/descriptor_effects.py)
  injects a failed restoration and checks which slot stays enabled.

### Process lifecycle

- **Launch.** [Parent setup](../proof/native_parent.rs) saves the signal
  state, selects the process group and registers the supervisor after the
  existing hooks and optional lease. [Registration](../nix/native-parent.nix)
  rejects an extra environment change. The [stdio guard](../proof/native_stdio_guard.rs)
  reserves missing slots before spawning. The [source check](../nix/native-pipes.nix)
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
  [Terminal tests](../nix/tests/supervision.py) exercise actual shell jobs.

- **Wait and recovery.** The [caller proof](../proof/primary.rs) orders
  polls, retries and cleanup on the spawned child. Once a wait samples a
  waitable child, no further signal service is allowed. At most one wait
  consumes its full terminal word. [Cleanup](../src/process/reap.rs) preserves
  the supervision error. A zero exit during cleanup cannot authorize an edit.
  [Linux tests](../nix/tests/process_lifecycle.py) exercise rejection of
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
  [GNU](../nix/tests/response.py)
  and [Clang](../nix/tests/clang_config.py) fixtures cover concrete invocations.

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
  unlinking on editor failure. The [Linux fixture](../nix/tests/producer_effects.py)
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

The [compiler check](../nix/tests/editor-unwind.py) follows the unwind paths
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
[Cleanup tests](../nix/tests/directory-unwind.py) cover exceptional paths.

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
  [Kani](../proof/object_elf.rs) checks equal bytes at distinct offsets.

- **ELF edits.** The original bytes, name, version policy and storage
  limits determine the [plan](../src/artifact/elf.rs). Under the [I/O assumptions](io-model.md#artifact-source-offsets),
  [rejection](../proof/elf_wire_admission.rs) returns the first error with
  no edits. Success visits [all matches](../src/artifact/sections.rs) in order
  with [original bytes](../proof/elf_callbacks.rs). Skipping an empty match
  or swallowing a write error breaks the proof. The [adapters](../nix/elf-editor.nix)
  must preserve the caller’s name and version policy.

- **Byte search.** The [pinned loops](../nix/memchr-search.nix) return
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
corruption. [Shell control-flow checks](../nix/tests/installer-proof.py)
enumerate a finite model of name bindings and replies. [CBMC](../nix/proof.nix)
checks selected utility branches. The [Linux fixture](../nix/tests/install-adjacent-wrapper.sh)
exercises failed copy, sync and exchange.

## Remaining proof obligations

### Open connections

- Connect the remaining source projections and build configuration to the
  production entry points. The linked-image check covers selected
  instructions. The compiled Rust body relies on compiler correctness.
- Run the maintained gates for the current revision on `x86_64-linux`.

### Obligations by owner

These contracts apply on `aarch64-linux` and `x86_64-linux`.

- **Linux.** The [process model](io-model.md#process-effects) takes syscall
  replies, errno, fork isolation, process identity, signal delivery,
  descriptor allocation and exec effects as given. The ordinary spawn proof
  requires an intact private channel. A failed close-on-exec update can
  delay EOF. Hard channel errors can panic. The unstable pidfd option needs
  a separate proof.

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
  independent changes to the inherited state. Returning callback proofs do
  not cover arbitrary panic or abort.

- **Dependencies.** Rust supplies live pointers. A [typed borrow](../proof/elf_typed_reads.rs)
  needs the pinned POD layout and contiguous initialized bytes.
  [Deduplication](../proof/archive_hash_provider.rs) needs equal hashes for
  equal seeded inputs. Review changed source,
  configuration and ABI when [pins](../nix/rust-sources.sha256) move.
  Installation assumes shell expansion, utility behavior outside the
  model, stable bindings and atomic exchange.

### Consumers

Recheck each consumer's pin with its own tools. A compiler or linker can
interpret quotes, backslashes, list separators or response paths differently
from the configured grammar. A consumer accepting a nonstandard ELF version
must establish layout compatibility. A native comparison covers the tested
inputs and versions.

## Choice of verifier

- **[Verus](../proof/lib.rs)** checks the production Rust functions and
  source-derived adapters under their contracts. The [proof build](../nix/proof.nix)
  runs with `--no-cheating`. Its counts refer to functions and lemmas.

- **Kani** checks Rust within each harness’s input and loop bounds,
  using the specified stubs. The [result check](../nix/kani-results.jq) requires every
  [listed harness and cover](../nix/kani-cases.json), including witnesses
  for error paths.

- **[Rust and Linux checks](../flake.nix)** compile feature configurations,
  inspect compiler output and the release image, and exercise actual Linux
  calls. A passing run establishes those cases only.

Run the six gates on the current host from Bash.

```bash
system=$(nix eval --impure --raw --expr builtins.currentSystem)
nix build --option builders "" --no-link --keep-going -L \
  ".#checks.$system."{verus,kani,rust,process,treefmt,pre-commit}
```
