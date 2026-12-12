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

- **Static shim.** The [packaged path](../proof/exec_runtime.rs) follows
  [musl startup](../proof/musl_startup.rs) to image replacement or
  [shutdown](../proof/static_exit.rs). The [image check](../nix/tests/linked-startup.rs)
  inspects capture and handoff before Rust initializes standard streams.
  With a stable installation and successful queries, transfer preserves
  argument bytes, environment, streams, mask and `SIGPIPE` at vendor entry.
  Skipping a required flag operation breaks the proof. When shutdown
  completes, failed path lookup yields 1 and failed exec yields 127.

- **Direct exec.** [Forwarding](../proof/public_exec.rs) and
  [command admission](../proof/supervised_command.rs) preserve the selected
  program, arguments, working directory, environment, streams and hook
  order through [libc lookup](../proof/execvp.rs). On returning failure,
  the wrapper releases temporary owners, attempts to restore close-on-exec
  on staged files and yields 127. The [Linux test](../nix/tests/descriptor_effects.py)
  injects a failed restoration and checks which slot stays enabled.

### Process lifecycle

- **Launch.** [Parent setup](../proof/native_parent.rs) saves the signal
  state, selects the process group and registers the supervisor after the
  existing hooks and optional lease. The [stdio guard](../proof/native_stdio_guard.rs)
  reserves missing standard slots. [Launch](../proof/launch_channel.rs)
  ties the private error packet or the supervised child to one fork.
  Substituting a PID or errno breaks this proof. EOF admits supervision
  even if the child died before exec.

- **Signal state.** [Setup and restoration](../src/process/signals.rs)
  preserve the original error and each attempted recovery. The
  [native adapter](../proof/native_signals.rs) checks the saved action,
  rollback, pending samples and mask on the same thread. Reusing the original
  mask after a failed restore can violate this law. Installing the temporary
  action can clear a pending `SIGCHLD`, even on launch failure.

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
  attempts a diagnostic for a launch error and returns 127. A child exit
  of 127 needs no such diagnostic. [Exit handling](../src/process/completion.rs)
  attempts to re-raise a terminating signal. [Kani](../proof/exit_status.rs)
  checks the requests and the `128 + signal` fallback.

- **Producer.** [Completion](../proof/native_completion.rs) runs the
  supplied callback once on authorization and preserves its error. The
  [Kani harness](../proof/completion_kani.rs) checks that failed restoration
  withholds the callback. Output APIs return launch failures without issuing
  the CLI launch diagnostic.

### Lifecycle proof boundary

Supervision needs a single-threaded caller that owns reaping and blocked
`SIGCHLD` consumption. Other children can lose notifications and still
need reaping. Group delivery acts on current membership. Descendants may
outlive the direct child. Unblocking a pending signal during restoration
can prevent the wrapper from returning.

The [wake proof](../src/process/wake.rs) covers coalesced notifications.
It assumes eventual waitability and notification, fair service, returning
effects and resumption after stops. [Wait](../proof/native_wait.rs) and
[receive](../proof/native_delivery.rs) retries need an eventual reply other
than `EINTR` on each retry stream. A hard error can end the wait without a
status. No deadline follows.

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

- **Paths.** [Directory alias selection](../proof/public_files.rs) uses
  the supplied rules on one working-directory observation. A candidate
  must be absolute. Comparing metadata to itself instead of checking both
  device and inode against `.` fails the proof.
  [Environment lookup](../proof/public_values_environment.rs) checks the
  selected bytes under one read guard.

- **Reads.** [Regular input](../proof/response_input.rs) uses one slot
  for measurement, rewind and read, then releases it. A failed read keeps
  the accepted byte prefix in the model and leaves the budget unchanged.

- **Staging.** [Anonymous inputs](../proof/response_stage.rs) write the
  requested bytes and retain the exact slot named by the procfs path.
  [Storage checks](../proof/response_storage.rs) catch leaking a candidate
  after a partial write. The [rewrite proof](../proof/public_files.rs)
  resumes with the state left by the editor or its destructor.

- **Traversal.** [Visit and rewrite](../proof/response_walker.rs) check
  the reached callbacks in order, including repeated words, relative
  resolution, partial progress and early stop. Skipping a child or
  storing after the first refused word breaks the
  [occurrence law](../src/response/model.rs).

- **Replay.** [GNU expansion](../proof/gnu_expansion.rs) gives the reached
  prefix on failure or stop and the full word sequence on completion for
  matching C-locale expansions. In the installed child, changed includes
  must read their retained images and unchanged includes must reopen the
  same bytes. [GNU](../nix/tests/response.py) and [Clang](../nix/tests/clang_config.py)
  fixtures cover concrete invocations.

- **Failure reports.** [Input errors](../src/files/read_error.rs) and
  [response diagnostics](../proof/response_diagnostic.rs) preserve the
  operation, context, cause and successfully written prefix. Dropping an
  errno, changing a word index or formatting a cause twice fails.

### Outputs and scratch space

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
  [outcome law](../src/output/publication.rs) distinguishes no installation,
  an uncertain rename, visible installation with uncertain durability,
  and durable installation. Cleanup has its own result. A rename error
  cannot establish that the old entry remains.

- **Scratch.** [Acquisition](../proof/scratch_acquire.rs) ties the directory,
  lock, owner and marker to one candidate. Unmarked contents prevent
  clearing. An empty directory can receive a marker. [Release](../proof/scratch_lease.rs)
  checks the lock and pathname identity again. A competing holder prevents
  removal. [Stable IDs](../src/scratch/stable_id.rs) can collide.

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

- **Files and slices.** [Artifact I/O](../proof/native_artifact.rs) rejects
  append mode and checks reads, writes and whole-file rewrites against the
  admitted size. A failed snapshot cannot call the editor. A later failure
  may leave a resize in place. A failed buffered write can leave a changed
  prefix. [Kani](../proof/positioned_io.rs) checks signed offsets and short
  transfers.

- **ELF.** The [pinned `object` reader](../proof/elf_wire_admission.rs)
  supplies little-endian ELF64 rows. [Admission](../src/artifact/table_driver.rs)
  rejects object version zero and needs approval for nonstandard versions.
  The [plan](../src/artifact/elf.rs) rejects overlaps involving a selected
  section before any edit. [Callbacks](../proof/elf_callbacks.rs) see the
  original selected bytes in table order. [Kani](../proof/object_elf.rs)
  checks actual typed windows, including equal byte strings at distinct offsets.

- **Archives.** [Physical headers](../proof/archive_api.rs) stop at a break.
  [Thin visits](../proof/archive_thin_api.rs) validate layout first and
  visit distinct raw name fields in first occurrence order. Returning an
  equal slice from the wrong location fails. A nested member offset gets
  a syntax check only. [Metadata normalization](../proof/archive_metadata.rs)
  scans before patching. [Idempotence](../proof/archive_normal_form.rs)
  applies after success.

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

- Connect the environment read to the same map used during alias lookup.
  Show that one recorded metadata observation cannot hide two native calls.
- Derive CLI error priority from the original command report. A failing
  rollback must leave the setup error primary.
- Show that the file supplied to an editor came from the same admission
  history. A matching descriptor number and size alone are insufficient.
- Carry complete slot bindings through anonymous input creation,
  duplication, write failure and cleanup.
- Check the remaining correspondence between the pinned source projections,
  build configuration and actual instructions of the static executable.
  The [linked image check](../nix/tests/linked-startup.rs) inspects selected instructions.

### Obligations by owner

Run the checks separately on `aarch64-linux` and `x86_64-linux`.
These assumptions limit what either run establishes.

- **Linux.** The model takes syscall replies, errno, fork isolation,
  process identity, signal delivery, descriptor allocation and exec
  effects as given. The ordinary spawn proof requires an intact private
  channel. A failed close-on-exec update can delay EOF. Hard channel
  errors can panic. The unstable pidfd option needs a separate proof.

- **Runtime and CPU.** The loader, compiler, stack and TLS layout, live
  buffers, pointer provenance, allocation, atomics and instruction effects
  remain trusted. The [archive search](../proof/archive_search.rs) also
  depends on accurate feature detection. Source extraction and image checks
  cover selected branches and instructions. A proof of the complete linked
  program would need to connect the rest.

- **Filesystem.** Keep file bytes, lengths and flags stable outside the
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

- **Dependencies.** The checks cover pinned branches under their primitive
  contracts. Review changed source, configuration and ABI when a pin moves.
  The [manifest](../nix/rust-sources.sha256) pins the shared Rust sources.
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
