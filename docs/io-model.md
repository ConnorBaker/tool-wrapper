# Linux I/O and process model

A write error can leave a changed prefix. A rename error can leave the new
file installed. To explain what the caller knows, the model records each
request, its reply and the state at that step. If execution stops, only the
effects up to that point count.

The [domain laws](design.md#domain-laws) describe the public
results. This guide gives the Linux assumptions behind them. The
[verification inventory](verification.md#work-status-and-next-steps)
identifies the proofs and checks for each operation.

## Artifact descriptors

[`Artifact::file`](../src/artifact.rs) takes type and length from `fstat` on
the borrowed descriptor. `F_GETFL` can fail independently. Admission requires
a regular file without `O_APPEND`. Linux can append even a positioned write if
an alias sets this flag.

Use an ordinary byte-addressable file with a meaningful size. Keep the
descriptor, status flags, length and contents stable outside the edit,
including through aliases. Rechecking flags before resize or write cannot
exclude a concurrent change. The [native adapter](../proof/native_artifact.rs)
keeps the open description, seek position and close-on-exec bit intact.

The editor borrows the approved file. Admission checks its length again
and samples the flags of that open description. The
[callback contract](../proof/public_producer_direct.rs) relates the input,
the final file backing if any and the exact reply. The editor must
accept any admitted file argument. It can replace the artifact with a byte
slice. It must respect the original descriptor borrow. Its own effects can
survive an error.

## File reads

1. [Check the path](../proof/response_open.rs), open it read-only with
   `O_NOCTTY | O_NONBLOCK | O_CLOEXEC`, then check the descriptor itself. Both
   samples must report regular files. The pathname can change between them.
   An embedded NUL fails before lookup. A successful standalone open transfers
   the fresh slot and its sampled version.
2. [Measure](../src/files/read_budget.rs) by seeking to the end. Reject
   an over-budget length before rewind. Otherwise rewind the same file and
   [collect](../proof/response_take.rs) at most the measurement plus one.
   A short positive read continues. Finishing below the cap requires EOF,
   even at exactly the expected length.
3. Accept only the measured count and debit exactly that amount. A failed
   read can consume bytes but returns no partial buffer and spends no budget.
   The read helper releases its slot on return. A late close failure cannot
   replace a read error.

A [stable stream](../proof/response_take.rs) returns consecutive bytes
and reports zero for a positive request only at EOF. Assume regular
metadata, successful seeks and allocation, and a correct end measurement.
Open and read attempts may fail only with `EINTR`, with finitely many
interruptions per request. The [reader](../proof/response_open.rs) then returns
the whole file if it fits, or reports the size after one seek and no reads.
Concurrent edits can preserve the byte count and invalidate the result.

[`ReadError`](../src/files/read_error.rs) distinguishes the two type checks,
excessive size, length mismatch and the I/O operation that failed. Rewind and
collection errors retain the admitted measurement. A raw `ENOMEM` and a failed
vector reservation differ. Only the kernel error carries an errno. Open and
read can retry `EINTR`. A seek error propagates.

### Response files

Each include has its own [resolution and read](../proof/response_walker.rs),
even for a repeated name. A file-relative field uses its including file's
lexical parent. A nonempty relative name still needing a base gets a fresh
working-directory observation. Resolution failure prevents reading. A
successful read spends its measured length even if decoding later fails.

Callbacks see words in traversal order. Validation stops at the first refusal.
A changed child is encoded once after its words pass validation, then
stored on the descriptor table left by the encoder. A rewrite break reports
unchanged even if earlier callbacks had effects. Failures retain the cause and
reached path or word position where applicable. Custom syntax, callbacks and
destructors may change unrelated slots.

For GNU syntax the callback words match each finite C-locale
[expansion](../proof/gnu_expansion.rs) that agrees with successful reads.
A stop or error gives a prefix. One such expansion uses only the recorded
reads and leaves all other includes literal. For a completed rewrite the
child must read the same stable files at unchanged occurrences and reopen
each retained stage through procfs. Other vendor grammars need their own
correspondence.

### Working directory aliases

[`mapped_working_directory`](../proof/public_files.rs) applies the supplied
map to one cwd result. An absolute candidate qualifies only if the followed
lookups of `.` and then the candidate agree on device and inode. An error
yields no alias. Relying on that identity later requires stable bindings. A
caller using `PathPrefixMap::from_environment` needs cooperating writers during
the guarded read. If decoding fails, stopping there skips both cwd and lookup.

## File descriptors and ownership

A descriptor number names a slot in one process at one time. The slot holds
an open file description and its own `FD_CLOEXEC` bit. Duplicates share the
description's offset and status flags. We assume a live description reports
a stable device and inode through [`fstat`](../proof/native_metadata.rs).
The scratch marker also requires exclusive access to keep its other checked
fields stable.

Linux releases a live slot on close even if it reports a late error.
Retrying can close a new owner's descriptor.
A path such as `/proc/self/fd/4` resolves in the opening process and keeps
nothing alive.

### Anonymous input failures

[`InputFiles::stage`](../src/files.rs) writes the supplied bytes to a new
close-on-exec memfd at offset zero. If it occupies a standard slot, the
wrapper duplicates it above stderr and releases the low slot. `reserve`
always retains a duplicate above stderr and returns the empty original writer.
Positioned writes preserve the shared cursor. Every existing slot keeps
its binding throughout storage, including on failure.

[`StoreError`](../src/files/staged.rs) names `Create`, `Write` or `Duplicate`
and keeps the original cause. [Failure](../proof/response_stage.rs) releases
any candidate and restores the table at storage entry. In `stage_rewrite` this
includes changes made by the editor. A failed read drops the unused editor.
A declined replacement skips storage.

### Retained owners and command hooks

A staged argument carries its owners into each prepared command. The
[inheritance hook](../src/files/hook.rs) arms cleanup before clearing
close-on-exec in order. Setup stops at the first failure. Dropping an armed
hook tries to set the bit on every captured slot, even after partial setup.
Fork gives the child its own table. Failed in-place execution can leave
changed flags until command drop. A caller using raw `CommandExt::exec` still
owns that command on failure.

### Strong owner occurrences

Each captured `Arc<File>` counts, including repeats. The response
walker transfers offered owners on replacement before validation
and releases unaccepted ones. A sibling owner keeps the file live.
Only the last strong drop closes its slot. When a scratch lease is
supplied, the command holds a separate duplicate. This assumes Rust
ownership, valid atomic operations and no wrap while an overflow
abort is pending. See [strong counts](../proof/native_arc.rs) and
[command destruction](../proof/command_drop.rs).

## Artifact source offsets

For a given byte image, a checked range selects the same bytes on a borrowed
slice and a stable file. [Exact reads](../proof/elf_exact_read.rs) and
[writes](../proof/artifact_exact_write.rs) advance on positive transfers and
retry an interruption at the same offset. Zero progress with bytes left means
unexpected EOF or `WriteZero`. A failed owned read returns no buffer.
An internal read into borrowed storage can leave a prefix. A failed buffered
write can change a prefix. Direct I/O can damage the final attempted interval.

For progress, assume requests fit the address space, allocation succeeds
and each transfer advances after finitely many interruptions. Flag checks
must succeed with append clear. Any requested resize must fit a signed file
offset and succeed after finitely many interruptions. These conditions apply
only to attempts in the current call.

A [rewrite](../src/artifact/rewrite.rs) takes a complete snapshot before
calling the byte editor. A slice replacement must fit exactly. A file
replacement can resize before writing. Shrinking retains a prefix and growth
zero-fills. A successful resize survives a later write failure. Conversion or
truncate failure leaves the old length in place.

- For [ELF edits](../src/artifact/elf.rs), `object` supplies section names
  and file ranges. A caller can accept an extra ELF version before table
  validation. Planning counts successful reservations separately for regions
  and selected ranges. Both vectors only grow and planning stops at the first
  failure. After isolation checks, each approval writes the same number of
  bytes at the original offset. Earlier edits can survive a later failure.
- For [thin archives](../src/archive.rs), the opener captures magic and size.
  The caller must provide consistent physical reads from byte eight onward.
  [Borrowing](../src/archive/index.rs) relies on Rust exposing each header
  field in place and preserving the table allocation across mutable and
  shared borrows. A nested offset gets a syntax check only. The visitor
  never reads the nested archive.
- [Archive normalization](../proof/archive_metadata.rs) completes its scan
  and reservations before writing fields. A write error stops the sequence and
  preserves completed fields.

## Scratch directory contents

[Acquisition](../proof/scratch_acquire.rs) validates the marker name and
directory spelling before mutation. The candidate must have the caller's
effective UID and permissions `0700` both before and after the exclusive
lock. A missing or changed binding at the locked identity check releases the
candidate before retry. A valid marker is empty, regular, singly linked and
owned by the caller. Only an empty unmarked directory qualifies for marker
creation. Failed preparation can leave a created marker or a partially cleared
directory.

[`release`](../src/scratch/cleanup.rs) reopens `.` relative to the held
directory and retires the original slot even if reopening fails. It tries
a nonblocking exclusive lock on the independent description. A conflicting
holder, including a descendant, can yield `InUse`. An open, lock or
inspection error yields `Unexamined`. A missing or mismatched no-follow path
yields `Detached`. Only a match permits removal. The result is `Removed` or
`RemovalFailed` with the original error. The reopened owner retires on return.
Drop uses the same attempt once and warns only on removal failure.

### Directory streams during recursive removal

[Traversal](../proof/scratch_remove.rs) uses each open directory and the
copied name it just read. It skips dot entries and can continue after a
child is already absent. A read failure stops that level before removing
its own name. Exhaustion closes the stream first. A close error other than
interruption triggers panic after consuming the stream. Unwinding then
releases enclosing streams from the inside out.

[Confinement](../proof/scratch_tree.rs) concerns reachable names. It assumes
cooperating holders, working procfs, local exclusive creation and locking,
stable bindings, disjoint subtrees and complete finite enumeration despite
removals. Hard-link metadata and aliases through mounts need separate
reasoning. Acquisition progress also needs lock service and finitely many
lost-binding retries.

## Publication

### Staged output

[Reservation](../src/output/reservation.rs) checks the destination before
creating a private sibling directory. It requests mode `0700` and uses
bounded name retries. A trailing slash or final `.` or `..` is invalid. The
staged child has the destination's basename. Initial absence selects atomic
`RENAME_NOREPLACE`. An existing regular file allows replacement. In that mode
another writer can still win the race between the final check and rename.

On a create-only reservation, seeing a regular file at the final check yields
`DestinationExists` before rename.

A reservation failure skips the builder. Otherwise `publish_output` calls it
once. A failed builder can already have changed files and descriptors. Only a
successful producer with restored signals permits publication. A declined run
retains its report in `ProducerReturned`.

The [publisher](../src/output/publication.rs) opens the staged file, checks it
is regular and singly linked, admits the file artifact and calls the editor.
On success it syncs the file, rechecks its name against the opened identity,
then opens the destination parent. The final destination lookup, rename into
that basename and directory sync all use that parent descriptor.

The [publication result](design.md#deriving-staged-publication) records
whether rename was attempted, acknowledged and made durable.

[Descriptor retirement](../proof/native_publication_io.rs)
releases the parent and then the staged file, if acquired.
[Cleanup](../proof/public_publication.rs) reports `NoOwner` or `Attempted`
independently of publication. It resolves the retained directory name again
and can leave a partial tree. An `InvalidDestination` refusal can arise either
at preflight or at the final lookup. Check the cleanup field to tell these
cases apart.

Keep the directory and staged entry bound to their intended objects. Writers
must finish and report their own failures. A later open and sync can miss
earlier writeback errors. Durability assumes the filesystem and device honor
successful syncs. It says nothing about later writers.

### Direct edits

[`edit_output`](../src/process.rs) anchors a nonempty relative output
at the command's configured directory when present. A failed preflight
prevents launch. Only a zero wait word with successful restoration permits
[editing](../src/files/direct.rs). The wrapper requires a new or changed
version, then a matching open descriptor. The samples compare device, inode,
size, modification time and change time. Each accepted file must be regular
and singly linked.

An editor failure keeps its original error and a separate cleanup result.
While the descriptor is live the wrapper checks the name again, and attempts
unlink only for the same singly linked regular file. Even a failed snapshot
read in `rewrite_text` triggers this check. The binding must stay stable until
unlink. A failed unlink leaves the effect uncertain. An open alias can still
observe earlier writes. After editor success an interrupted close counts as
released. Any other close failure gives `CloseFailed` and leaves the name
alone. Direct success promises no sync.

### Editor panic and owned resources

An editor panic keeps earlier writes. During unwinding a direct edit drops
the file and skips the cleanup lookup and unlink. Staged publication drops
the file and attempts to remove the private directory without renaming. These
[cleanup paths](../verification/tests/editor-unwind.py) require Rust unwinding and
returning destructors. Abort can leave the stage in place.

## Process effects

### Startup

Ordinary startup of the [static shim](../proof/musl_startup.rs) assumes a
nonprivileged image, equal real and effective user and group IDs, and
`AT_SECURE=0`. The loader and runtime supply a valid entry stack, TLS and
live argument and environment storage. They preserve the original argument
bytes and ordered environment, including duplicates, as well as the
working directory and signal mask.

The runtime calls the [capture hook](../proof/native_invocation.rs) once
before filling missing standard descriptors or ignoring `SIGPIPE`. The
hook probes slots 0, 1 and 2 and the signal disposition. It retries
interruptions. Any other descriptor probe failure records a closed slot. A
failed signal query leaves the ignored bit clear. Exact preservation requires
accurate probes.

After capture, runtime initialization, including CPU feature initialization,
preserves the snapshot and inherited state except for the standard slot
and `SIGPIPE` changes above. It completes and calls the wrapper entry with
valid arguments. The shim reads the saved byte when it builds the command
after resolving the executable. A startup rejection skips that read.
The [linked-image check](../verification/tests/linked-startup.rs) checks the packaged
initializer binding and selected entry instructions.

The exec hook marks each captured closed slot close-on-exec, tolerates an
absent slot and stops on other errors. Earlier changes remain. It restores
an observed ignored `SIGPIPE` when reached. Secure startup, privileged image
replacement and runtime initialization failure have different effects.

A standalone lookup retries a full `/proc/self/exe` buffer with greater
capacity. It needs a stable, absolute, NUL-free target and successful allocation.
The [installed path](../proof/startup_path.rs) selects the adjacent
`.<name>-wrapped`. Launcher mode uses its operand instead. Standalone
forwarding keeps argument bytes and the ordered raw environment, including
duplicates. An ordinary returning shim passes the same exit byte through
[runtime shutdown](../proof/static_exit.rs) to `exit_group`. This requires
returning locks and finalizers, kernel acceptance and no competing
termination.

### Supervised command admission

Use a single-threaded supervisor with exclusive control of reaping, watched
signals, relevant dispositions and the parent descriptor table. It watches
HUP, INT, QUIT, USR1, USR2, TERM, CHLD, CONT, TSTP, TTIN and TTOU. A caller
must also account for sibling processes.

1. [Setup](../src/process/signals.rs) blocks the watched set and installs
   default `SIGCHLD`. Failed installation triggers a mask rollback. Even
   a rejected launch can discard a pending sibling notification. A sibling
   exiting under the temporary disposition can need reaping after an
   automatic-reaping policy is restored.
2. [Group selection](../proof/native_group.rs) needs a controlling terminal
   and a positive local group to share the job. It shares if that group is
   foreground or a standard stream reports a positive group. The latter probes
   use slots 2, 0, 1 in order after closing the temporary terminal. Otherwise
   the child leads a new group. Hooks or the vendor can subsequently change
   membership.
3. The [spawn guard](../proof/native_stdio_guard.rs) reserves missing standard
   slots so stream setup allocates above them. The parent releases these
   placeholders on return. After fork the child inherits the prepared table
   and hooks. The supervisor hook requests `SIGKILL` on death of the creating
   thread, checks the parent again and exits 127 on mismatch. A match leads to
   restoration of the saved disposition and then the mask before exec. Forked
   descendants do not inherit the parent-death setting.
4. A [private channel](../proof/launch_channel.rs) separates a received setup
   error from child status. An intact error packet followed by a successful
   wait gives a launch error. The wait proves termination when it consumes
   a terminal status. A traced child's stop can also satisfy Rust's wait
   test. A hook error without an errno maps to `EINVAL` here. EOF permits
   supervision even if the child exited before exec. If the hook's
   `_exit(127)` determines termination, any reported status preserves
   the full word `127 << 8` and the success callback cannot run.
   A retained writer can delay EOF. Hard receive or wait failures can panic.
   The channel assumes isolated endpoints and truthful packet delivery on
   successful reads. A successful send alone cannot establish receipt.
   See the [Linux wait and exit encodings](https://man7.org/linux/man-pages/man2/waitpid.2.html).

### Wait and delivery effects

[Supervision](../src/process/supervision.rs) owns one forked child through its
final wait or loss of authority. PID reuse cannot authorize another request.
The parent closes an implicit stdin writer. Implicit stdout or stderr pipes
trigger a supervision failure and direct-child cleanup.

- Poll that child with `WNOHANG | WUNTRACED | WCONTINUED`. Retry
  ordinary interrupted waits on the same child. A consuming
  terminal wait supplies the full status word. For a live child, a
  [signal receipt](../proof/native_delivery.rs) can trigger forwarding.
  A `SIGCHLD`, even for a sibling, only prompts another poll. GNU returns
  an interrupted receive to the supervisor. Musl retries the same request
  internally.
- [Routing](../proof/routing.rs) makes at most one forward attempt per
  receipt. Separate jobs target the child-led group. Shared jobs target the
  child, relying on group delivery for kernel-originated `SIGINT`, `SIGQUIT`,
  `SIGTSTP`, `SIGTTIN` and `SIGTTOU`. A shared `SIGCONT` requires a fresh
  poll. Skip a user continue without an outstanding stop. A failed send does
  not stop supervision. A child can receive a signal both directly and through
  the wrapper.
- A [matching requested stop](../proof/job.rs) requires an attempt to suspend
  the wrapper. After installing the default action the wrapper queues that
  signal to its own thread and unblocks it if queued. On return it tries to
  reblock and restore the action. The report preserves a failed restoration
  with its signal and any earlier error.
- A fatal wait, receive or stop error keeps its original cause.
  [Cleanup](../src/process/reap.rs) stops immediately on primary `ECHILD`.
  Otherwise it probes once. Even `EINTR` here gives `ProbeFailed`. A terminal
  result ends cleanup. Only an outstanding child permits direct `SIGKILL`.
  Success or `ESRCH` leads to a blocking wait that retries interruptions
  and skips nonterminal states. A failed cleanup can leave a live or
  unreaped child.

The [wake argument](../src/process/wake.rs) needs an eventually waitable
child, eventual notification, fair service, returning calls, finite
consecutive interruptions and resumption after any stop. Sibling and
target notifications can coalesce. If the shared bit is consumed after the
target becomes waitable, the next successful poll sees the terminal word.
[Wait ordering](../proof/primary.rs) excludes further signal service once
a wait samples that state. Progress permits a reported failure and gives
no time bound.

### Parent signal restoration during unwinding

Every ordinary return after successful setup attempts to restore the
saved `SIGCHLD` disposition, then the mask, even if the first fails.
The [report](../src/process/launch.rs) keeps both results separately from
the primary outcome. Unmasking can deliver pending signals before return.
Restoration does not undo arrivals, consumption or discarded notifications.

During [unwinding](../verification/tests/editor-unwind.py), an owned child handle drops
before the armed guard. Dropping the handle neither kills nor waits. An armed
guard attempts the saved pair from the beginning, discards errors and supplies
no report. A panic before arming can leave setup effects. A second panic
escaping cleanup aborts the process.

### In-place command admission

[`Tool::exec`](../proof/public_exec.rs) can replace the caller at the same
PID. A NUL in a command word, cwd or serialized environment entry fails
before stream preparation. After preparation, stream remaps, credentials, cwd,
process group, `SIGPIPE` reset and hooks run in order as configured. The first
terminal failure stops later steps. Completed effects can remain. In-place
setup can allocate closed standard slots. For example, `dup2(1, 1)` leaves
close-on-exec unchanged.

On failure the wrapper keeps the Rust error and copies the program
from the command before dropping it. The [diagnostic](../proof/diagnostic_exit.rs)
needs a successful `SIGPIPE` guard. A normal failure returns 127.
A hook panic follows Rust's panic mode.

### Program lookup and image replacement

[Lookup](../proof/execvp.rs) runs after hooks. An environment override
installs the captured rows and restores the displaced pointer on failure.
Otherwise lookup sees the live environment. An empty program name yields
`ENOENT`. A slash selects a literal path. Other nonempty names use the first
`PATH=` row or the linked libc's default. An empty field selects the current
directory. Retry rules and oversized fields depend on the pinned libc. GNU can
try `/bin/sh` on `ENOEXEC`. Musl propagates that error.

[Successful transfer](../proof/exec_runtime.rs) ends the trace with the
submitted path, argv and environment. Linux supplies path resolution,
permissions, interpreter selection, exec-time descriptor closure and signal
effects. A vendor's later actions are outside this model.

### Reporting and completion

[`run_command`](../src/process.rs) and the output helpers leave launch
diagnostics to the caller. `run_then` diagnoses launch failure before
command destruction. Only the exact zero wait word and successful restoration
authorize its callback. The command and scratch lease retire before the
callback runs. On setup or supervision failure, or a restoration error after
exact zero, the unused callback drops before scratch release. Other declines
release scratch first. [Completion](../proof/public_producer.rs) drops an
unused callback before status propagation.

The [CLI projection](../src/process/completion.rs) keeps setup and supervision
errors. Restoration errors take priority only over exact child success.
A diagnosed launch failure becomes 127. A child can also exit 127. The full
report distinguishes them.

A normal exit propagates its code. For signal death, the wrapper tries
to reset that disposition. If libc rejects the signal for the singleton
mask, the wrapper skips both unblock and raise. Otherwise it attempts
unblock and, if control returns, raise even after an unblock error.
[Delivery](../proof/native_exit_signal.rs) can terminate the caller before
the next step. If execution continues, the fallback is `128 + signal`. An
unrecognized status gives 1.

On success [wrapper entry](../proof/library_entry.rs) uses the low byte
of the adapter's code. On error it attempts a line on the current stderr
and gives 1. [Diagnostic writes](../proof/native_diagnostic.rs) can stop
after a prefix. Rust can suppress `EBADF` on a fragment and continue
with later text. An unblocked default `SIGPIPE` on a broken pipe can
[end execution](../proof/diagnostic_exit.rs) before a write returns, so
subsequent cleanup and reporting need not happen.

## Installer effects

The [installation law](design.md#adjacent-installation) assumes a stable
working directory and no outside changes to the program, source shim or
private names. Bash evaluates the checked expansions, patterns and status
tests with the [modeled utilities](production-connections.md#adjacent-installer).
Other installers may compete to claim the hidden name. Claim is exclusive,
and a failed claim supplies no authority to unlink a competing entry.

| Operation | Effect used by the shell model |
| --- | --- |
| Allocate and capture | Any created file is private and has the generated name. A partial output or failed reply can leave the file behind. Only a complete name passes the guard. |
| Copy, compare and file sync | The copy targets the private file. Even a successful copy may have wrong bytes. A successful comparison establishes equality to the stable shim. A successful file sync persists the verified contents and mode. |
| Claim and unlink | A successful hard link retains the staged inode under the hidden name without replacement. Unlink affects only its named entry. Cleanup can fail or lose its reply. |
| Directory sync and exchange | A successful sync persists the reached bindings. Exchange atomically swaps the public and hidden entries. An unsuccessful or lost reply may follow a completed exchange. |

The [shell model](../verification/tests/installer-proof.py) checks the possible
prefixes under these effects. The [utility checks](../nix/verification.nix) cover
selected source branches. The remaining [installer obligation](verification.md#open-connections)
is to establish these contracts for the other admitted Bash and utility paths.

## Connecting the model to Linux

Verus checks the specified Rust paths and pinned source projections for all
observations admitted by their contracts. This scope assumes valid Linux ABI
layouts and replies on AArch64 and x86-64, stable errno through each failed
call's conversion, and valid pointer lifetimes. The CPU, allocator, atomics,
runtime and caller must honor the contracts at their boundaries. Returning
paths require any necessary allocations, lock acquisitions, callbacks and
destructors to finish. Unbounded retries need an eventual reply other than the
retried error.

See [verification methods and checks](verification.md#choice-of-verifier).
