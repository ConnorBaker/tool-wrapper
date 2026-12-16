# Linux I/O and process model

The contracts below specify what each native observation establishes and
which effects can precede a failure. See the [domain laws](design.md#domain-laws)
for caller-visible results and the [verification inventory](verification.md#work-status-and-next-steps)
for proof coverage.

## Artifact descriptors

[`Artifact::file`](../src/artifact.rs) takes type and length from `fstat` on
the borrowed descriptor.
`F_GETFL` can fail separately. Use a byte-addressable regular file with a
meaningful size. Keep its description, flags, length and contents stable
through aliases outside the requested edit. An alias can set `O_APPEND` after
a check and make a positioned Linux write append.
[Artifact law](design.md#public-positioned-reads) · [Native adapter](../proof/native_artifact.rs)

The direct editor receives the file after fresh length and flag checks. Its contract
accepts any admitted file, respects the descriptor borrow and relates its
reply and any final file backing. It may substitute a byte slice, and its
effects can survive an error. The wrapper preserves the open description,
seek position and close-on-exec bit.
[Callback contract](../proof/public_producer_direct.rs)

## File reads

- Follow the path, open read-only with `O_NOCTTY | O_NONBLOCK | O_CLOEXEC`
  and sample the resulting slot. Both observations must report regular files,
  even if the path changed. Embedded NUL fails before lookup. Rustix retries
  interrupted opens, transfers a fresh owner to `File` on success and
  preserves errno through `io::Error`. A standalone open returns the owner
  and sampled version. [Open contract](../proof/response_open.rs)
- `File` makes one seek per measurement or rewind and preserves the kernel
  error. `take(measured + 1).read_to_end` uses the same file. A positive request
  fits the remaining cap. A short positive read continues, `EINTR` can retry,
  and zero from a positive request ends collection. Success below the cap needs
  that EOF observation, even at the expected count.
  [Collection contract](../proof/response_take.rs) · [Rust Seek](https://doc.rust-lang.org/std/io/trait.Seek.html#method.rewind) · [Rust Read](https://doc.rust-lang.org/std/io/trait.Read.html#method.read_to_end) · [Rust Take](https://doc.rust-lang.org/std/io/struct.Take.html)
- Pinned std maps failed vector reservation to `OutOfMemory` without errno,
  distinct from kernel `ENOMEM`. Rewind and collection errors retain the
  measurement. Failure can consume a prefix without transferring a buffer
  or spending budget. The helper releases its slot and a late close failure
  preserves the read error.
  [Read outcomes](design.md#regular-inputs) · [Error type](../src/files/read_error.rs) · [Reservation test](../src/files.rs)

With stable consecutive bytes, zero on a positive request only at EOF, a correct
measurement, successful metadata checks, seeks and allocation, and finitely
many `EINTR` replies per open or read as the only transient failures, a fitting
file returns whole. An oversized file reports its length after one seek and no
read. Concurrent edits can keep the length and change the image.
[Read driver](../src/files/read_budget.rs)

The GNU fixture checks flags, observation order, interrupted and hard open
errors, release after a failed descriptor sample, the request cap, the EOF
probe, and interrupted and hard reads before and after a prefix.
[Native fixture](../verification/tests/response.py)

The diagnostic boundary assumes `io::Error` keeps its category or OS code,
exposes custom payloads by type, and preserves literal message bytes and their
static or owned representation.
[Diagnostic proof](../proof/response_diagnostic.rs) · [Rust Error](https://doc.rust-lang.org/std/io/struct.Error.html)

### Response files

Each include resolves and reads separately. File-relative fields use the lexical
parent, and a nonempty relative field still needing a base samples
[cwd](#working-directory-aliases) afresh.
Pinned Unix `Path::absolute` rejects an empty path with static `InvalidInput`
before sampling cwd. The frame adapter passes exact bytes and context to the
grammar, starts each editor call with empty staging and releases unused owners
before the next operation. `Cow` keeps borrowed argv unchanged until mutation,
then clones words in order. `OsStr` and `Path` preserve all Unix bytes.
[Response law](design.md#response-file-reuse) · [Walk](../src/response/replay.rs) · [Loader](../src/response/load.rs) · [Rust Cow](https://doc.rust-lang.org/std/borrow/enum.Cow.html) · [Unix OsStrExt](https://doc.rust-lang.org/std/os/unix/ffi/trait.OsStrExt.html)

Store an encoded child on the descriptor table left by the encoder. Custom
syntax, callbacks and destructors can change unrelated slots. Returning
`PreparedArgs` transfers changed argv and retained owners. The formatter selects
its cause before formatting and delegates only after the path prefix succeeds.
It assumes standard borrowed error upcast, decimal display and formatter error
propagation.
[Traversal proof](../proof/response_walker.rs) · [Owner release and formatter cuts](../src/response/tests.rs) · [Rust Display](https://doc.rust-lang.org/std/fmt/trait.Display.html)

For the C-locale GNU grammar, callback words match the logical expansion
agreeing with observed reads, up to the reached prefix on stop or failure.
That expansion leaves unobserved includes literal. Agreement with libiberty
requires fewer than 2,000 attempts, counting each word beginning with `@`
before lookup. Bare `@`, missing files and repeated empty files all count.
The walker limits nesting and bytes read. It can stage and launch an
invocation that the vendor rejects at its attempt limit. Replay also requires
stable files at unchanged occurrences and procfs reopening of each retained
stage. Other grammars need their own correspondence.
[GNU expansion](../proof/gnu_expansion.rs) · [libiberty counter](https://codebrowser.dev/gcc/libiberty/argv.c.html#367) · [Native boundary case](../verification/tests/response.py)

### Working directory aliases

Use one absolute-byte cwd sample or its error. `current_dir` retires its
temporary descriptors and preserves live slots. Buffer growth, the libc
ancestor walk and intermediate calls sit within this boundary. Compare
followed device and inode for `.` and then the absolute mapped candidate.
A later use of the match needs stable bindings.
[Alias proof](../proof/public_files.rs) · [Matched, mismatched and missing aliases](../src/path_prefix_map.rs) · [Rust current_dir](https://doc.rust-lang.org/std/env/fn.current_dir.html)

A guarded environment read requires cooperating writers. Use the first
matching row in one snapshot and retain its bytes up to the terminator.
Decode failure skips cwd and metadata lookup.
[Unset, non-UTF-8 and malformed environment tests](../src/path_prefix_map.rs)

`Path::components` supplies the normalized Unix stream. Root, initial dot
and parent are distinct tokens. Normal components retain their bytes. The
matcher checks prefix, hash-name and parent rules on that stream.
[Store matcher](../src/nix_store.rs) · [Rust path components](https://doc.rust-lang.org/std/path/struct.Path.html#method.components)

## File descriptors and ownership

A slot belongs to one process at one time and holds its own `FD_CLOEXEC`
bit. Duplicates share the description's offset and status flags. `fstat`
gives a stable device and inode for a live description. The scratch marker's
other observed fields require exclusive access.
[Metadata contract](../proof/native_metadata.rs)

Linux retires a live slot even after a late close error. Retrying can close
a new owner's slot. A procfs spelling such as `/proc/self/fd/4` resolves in the
opening process and keeps no owner alive.

### Anonymous input failures

`memfd_create(MFD_CLOEXEC)` and `F_DUPFD_CLOEXEC` with minimum slot 3
transfer the reported slot or preserve the original errno in `io::Error`.
Stage duplicates a new standard slot above stderr and releases the low slot.
`reserve` always retains the duplicate and returns the empty original writer.
Stage writes at offset zero using the positioned-write contract, including the
zero-write error, and preserves the shared cursor. Release consumes the
candidate. Storage preserves every binding present at entry, including editor
changes for `stage_rewrite`, on either outcome. Argument predicates run in
order and encoding needs every acceptance.
[Retention law](design.md#retaining-an-input) · [Staging driver](../src/files/staged.rs) · [Storage proof](../proof/response_stage.rs) · [Native bindings, failures and flags](../verification/tests/descriptor_effects.py)

### Retained owners and command hooks

Each prepared command carries its staged owners. The hook arms cleanup before
clearing close-on-exec in order. The first setup failure stops clearing, and
armed drop tries to set the bit for every capture even after partial setup.
A fork has its own table. Failed in-place exec can leave changed flags until
command drop, and raw `CommandExt::exec` leaves the command with its caller
on failure.
[Inheritance law](design.md#deriving-command-descriptor-inheritance) · [Hook](../src/files/hook.rs)

### Strong owner occurrences

Count each captured `Arc<File>`, including repeats. Successful clone adds a
strong owner of the same file. Release consumes one and runs the destructor
at prior count one, closing the slot under the
[Linux contract](#file-descriptors-and-ownership). A scratch lease uses a separate
command-owned slot. The response walker transfers offered owners on replacement
before validation and releases the rest.
[Strong counts](../proof/native_arc.rs) · [Command destruction](../proof/command_drop.rs)

Pinned std drops initialized callbacks in order, then owned stdin, stdout and
stderr in order. Response input vectors drop initialized elements in order.
These contracts require sound ownership and exclusive control of close and
reassignment for wrapper-owned slots.

## Artifact source offsets

Given the same byte image, a checked range selects the same bytes on a
stable file and a borrowed slice. Pinned `FileExt::read_exact_at` and
`write_all_at` use absolute offsets on the same descriptor. Positive
transfers advance, and interruption retries the same suffix at the same
offset. Unfinished zero progress yields unexpected EOF or
`WriteZero`. The raw reply law accounts for Rust's libc request cap and errno.
A failed owned read returns no buffer. The pinned borrowed read keeps its
acknowledged prefix on failure. Rust's public API leaves the failed
destination unspecified. A buffered write can change a prefix, and direct
I/O can damage the final attempted interval.
[Read](../proof/elf_exact_read.rs) · [Write](../proof/artifact_exact_write.rs) · [Raw replies](../proof/transfers.rs) · [Rust FileExt](https://doc.rust-lang.org/std/os/unix/fs/trait.FileExt.html) · [Linux positioned I/O](https://man7.org/linux/man-pages/man2/pread.2.html) · [Linux write effects](https://man7.org/linux/man-pages/man2/write.2.html)

Progress for this call requires fitting request sizes, successful allocation
and flag checks with append clear, and returning syscalls that advance after
finite interruptions. A resize must fit a signed offset and succeed after
finite interruptions. Eventual return from the pinned `FileExt` operation
under these conditions is a dependency assumption.
[Failed-read prefix](../src/artifact.rs) · [Native ELF offsets and interruptions](../verification/tests/producer_effects.py) · [Staging retries and a short write before EFBIG](../verification/tests/response.py)

Pinned `object` reads the ELF64 header at zero, validates magic, class,
encoding and identification version, and uses the adapter's little-endian
layout. Extended section and program counts and the name-table index come
from section zero when selected. Tables and names use declared offsets and
extents. A typed read preserves its byte address and partitions initialized
bytes into rows of the checked width. `memchr` returns the first delimiter
index relative to its slice or none. Names borrow the prefix before that
delimiter, and lookup fails if it is absent. The proof uses normalized
adapter errors. The mapping to `io::Error` kinds and messages is trusted.
[Native adapter and layout assertions](../src/artifact/object_elf.rs) · [Name slice proof](../proof/elf_wire_rows.rs) · [First-index law](../src/bytes.rs) · [Native diagnostics](../src/tests.rs)

The retention and offset proofs compose the following library contracts.

| Boundary | Contract |
| --- | --- |
| `Vec::try_reserve_exact`, `Vec::resize`, and mutable slice | Reservation gives sufficient capacity and an in-capacity resize keeps the allocation. The initialized slice exposes that storage to the read. [Owned read](../src/artifact/owned_read.rs) · [Allocation failure before I/O](../proof/elf_allocation.rs) |
| `OnceCell` and `Cell` | Slots start vacant and the error cell empty. `get` observes the retained block and `get_or_init` installs the supplied block in a vacant slot. Its borrow survives visits to other slots. `Cell::take` and `set` carry the pending error through a returning, non-reentrant read. [Cache prefix and first containing block](../src/artifact/metadata_cache.rs) · [Slot witness](../proof/elf_cache_witness.rs) |
| `Vec::as_slice` and shared windows | Each valid range keeps the allocation and lifetime and starts at the requested offset, including an empty range. [Checked arithmetic](../src/file_bytes.rs) · [Borrow contract](../proof/slice.rs) |

Kani checks admission before table I/O, cold cache initialization, extended
counts and the original positioned read error. It compares native borrow
pointers with the allocation base plus the file displacement.
[Native object and cache harnesses](../proof/object_elf.rs)

A successful shrink keeps its prefix, growth zero-fills, and failed size
conversion or truncate keeps the old length. A successful resize can survive
later write failure.
[Rewrite law](design.md#artifact-file-mutation) · [Shared rewrite](../src/artifact/rewrite.rs)

ELF planning counts successful reservations separately for regions and ranges.
Both vectors only grow, and the first failure ends planning. Thin archive
admission observes magic and size. The caller supplies consistent physical
reads from byte eight. Rust exposes each header field in place and retains
the table allocation across mutable and shared borrows. A nested offset gets
a syntax check without opening the nested archive. Normalization completes
scanning and reservations before writing. A write failure stops later writes
and preserves completed fields.
[ELF law](design.md#elf-sections) · [Archive law](design.md#archives) · [Archive borrowing](../src/archive/index.rs) · [Normalization proof](../proof/archive_metadata.rs)

## Scratch directory contents

`acquire` validates the directory spelling and marker name before mutation.
It requires ownership by the effective UID and mode `0700` in samples
before and after the exclusive lock. A missing or changed binding at the
locked identity check retires the candidate before retry. Rustix retries
open with the same arguments on `EINTR`, preserves the terminal errno and returns a fresh
close-on-exec description on success. [Scratch lease law](design.md#scratch-leases)
[Acquisition](../src/scratch/acquire.rs) · [Adapter model](../proof/scratch_acquire.rs)
· [Linux open](https://man7.org/linux/man-pages/man2/open.2.html)
· [Linux flock](https://man7.org/linux/man-pages/man2/flock.2.html)

`release` reopens `.` on the same directory with an independent lock identity.
It retires the original slot even when reopening fails. Each result comes
from a distinct observation before retiring any reopened slot.

| Observation | Report |
| --- | --- |
| Competing lock at the nonblocking exclusive attempt, including one held by a descendant | `InUse` |
| Open, lock or inspection error | `Unexamined(error)` |
| Missing or changed final binding at a no-follow lookup | `Detached` |
| Matching binding, then remove attempt | `Removed` or `RemovalFailed(error)` |

Drop attempts release once and warns only on removal failure. The native
cases distinguish permission changes during locking, competing owners,
failed reopen and pathname replacement. [Release](../src/scratch/cleanup.rs)
· [Scratch cases](../src/scratch.rs)

File drop attempts one close of the owned slot and discards its status.
Linux retires the slot even on interrupted close. Explicit close observes
libc's result. GNU reports the interrupt and musl treats it as released.
[File drop contract](../proof/native_dirstream_close.rs)
· [Linux close](https://man7.org/linux/man-pages/man2/close.2.html)

Each status observation records its subject and the corresponding metadata
fields or errno. Path and directory-entry status leave the final symlink
unresolved. GNU uses the live directory descriptor and entry name. Musl
uses the directory spelling and entry name, so the directory spelling must
retain its binding.
`File::metadata` samples the open description even after pathname rebinding.
This contract covers internal `statx` probes, caches and fallbacks.
[Metadata contracts](../proof/native_path_status.rs)
[Path metadata](https://doc.rust-lang.org/std/fs/fn.symlink_metadata.html)
[Directory entry metadata](https://doc.rust-lang.org/std/fs/struct.DirEntry.html#method.metadata)
[Descriptor metadata](https://doc.rust-lang.org/std/fs/struct.File.html#method.metadata)

### Directory streams during recursive removal

Preparation enumerates the held directory via procfs. A successful cursor
returns all remaining entries in a finite enumeration despite removals.
Iteration can fail. Each entry supplies the same copied name for selection
and removal. Drop retires the transient descriptor and allocations.
Create-new creates the marker in that directory, releases its handle and
reports its metadata. [Preparation driver](../src/scratch/prepare.rs)
[Rust ReadDir](https://doc.rust-lang.org/std/fs/struct.ReadDir.html)
[Rust DirEntry](https://doc.rust-lang.org/std/fs/struct.DirEntry.html)

Recursive removal starts from a no-follow root sample. Success leaves the
root absent, and failure can leave a partially pruned tree. Other names
and caller descriptors stay intact. The standard library owns traversal and
transient cleanup. The contract covers returning calls. Confinement requires
working procfs, cooperating holders, local exclusive creation and locks,
stable bindings, disjoint subtrees and
complete finite enumeration despite removals. Hard-link metadata and mount
aliases are outside this result. Progress requires lock service and finitely
many lost-binding retries. [Tree contracts](../proof/scratch_tree.rs)
· [Native release cases](../verification/tests/process_lifecycle.py)
[Rust remove_dir_all](https://doc.rust-lang.org/std/fs/fn.remove_dir_all.html)

Unlink preserves errno and open descriptors. Success removes exactly the
resolved final name. Under stable bindings a failure preserves the namespace,
and an absent-name reply establishes absence at the selected coordinate.
`remove_file` rejects embedded NUL before libc. Native cases distinguish
rebinding, symlink removal without target removal, and the order and
error propagation of lookup, unlink and close after direct-edit failure.
[Unlink contracts](../proof/native_unlink.rs) · [Native scratch tests](../src/scratch.rs)
· [Producer trace](../verification/tests/producer_effects.py)
· [Linux unlink](https://man7.org/linux/man-pages/man2/unlink.2.html)

## Publication

### Unix path coordinates

Lexical resolution works on Unix bytes. It keeps ordinary components,
`..`, a trailing separator and exactly two initial slashes, skipping
redundant separators and `.`. A relative path samples cwd once and
propagates its error. Empty input fails first. Basename and parent use the
original bytes. Basename requires a final ordinary component after lexical
trimming. Parent removes the last significant component (possibly `..`)
and preserves the root. The shim and response loader also use the name or
parent operation. [Path contracts](../proof/path_coordinates.rs)
· [Rust absolute](https://doc.rust-lang.org/std/path/fn.absolute.html)
· [Rust Path](https://doc.rust-lang.org/std/path/struct.Path.html#method.parent)

### Staged output

Preflight rejects a trailing slash or final `.` or `..` before creating
the private sibling directory in mode `0700`. Tempfile attempts at most
65,536 nonrecursive creates with the supplied prefix and six ASCII
alphanumeric bytes. Only collision or address-in-use permits retry. Other
errors retain the attempted name and underlying error. Success creates one
cleanup owner. Drop attempts recursive removal. Explicit close returns the
cleanup result and disarms drop. [Reservation](../src/output/reservation.rs)
· [Tempfile contract](../proof/native_reservation.rs)

Reservation failure skips the builder. Otherwise `publish_output` calls it
once. A failed builder may already have changed files and descriptors.
Publication requires a successful producer with restored signals. For a
create-only reservation, a regular file at the final lookup yields
`DestinationExists` before rename. The subsequent no-replace rename is
atomic. Replacement permits a binding race between final lookup and rename.
[Publication law](design.md#deriving-staged-publication)

The publisher admits the staged file, calls the editor, syncs the file and
rechecks the staged name against its opened identity before opening the
destination parent. The final lookup, rename and directory sync use that
parent descriptor. Rustix preserves ordered pathname bytes, live descriptor
operands and errno. Open and `sync_all` retry only `EINTR` with the same
arguments. Open owns a fresh slot, status leaves the descriptor table intact
and rename supplies one reply. [Publisher](../src/output/publication.rs)
· [Linux adapter](../proof/native_commit.rs)

Retire the parent before the staged file when acquired. Cleanup resolves
the private directory again and can leave a partial tree. `NoOwner` versus
`Attempted` distinguishes preflight and final-lookup `InvalidDestination`.
Keep the parent and staged entry bound to their intended objects. Durability
assumes a preexisting durable parent and storage that honors successful
syncs. Writers must report their own errors, which a later open and sync can
miss. Later writers can replace the result.
[Descriptor retirement](../proof/native_publication_io.rs)
· [Cleanup report](../proof/public_publication.rs)

The native fixture distinguishes candidate spelling, mode, retries,
cleanup, syscall order and operands, interrupted syncs and failed edits,
renames, closes and syncs. [Producer effects](../verification/tests/producer_effects.py)

### Direct edits

Failed preflight prevents launch. Only a zero wait word with successful
restoration permits editing. The version samples compare device, inode,
size, modification time and change time. A failed `rewrite_text` snapshot
still triggers the cleanup lookup while the file is open. The matched name
must remain stable until unlink. Failed unlink leaves its effect uncertain.
Direct success promises no sync. [Direct editing law](design.md#direct-editing)
· [Process entry](../src/process.rs) · [Direct editor](../src/files/direct.rs)

### Editor panic and owned resources

With unwinding and returning destructors, a panic drops the file first.
The direct editor skips the cleanup lookup and unlink. The staged editor
attempts private-directory removal without attempting rename. Earlier writes
can survive and abort can leave the stage. [Unwind fixture](../verification/tests/editor-unwind.py)

## Process effects

### Startup

The [static shim contract](../proof/musl_startup.rs) assumes a nonprivileged
image, equal real and effective UIDs and GIDs, and `AT_SECURE=0`. The
loader and runtime supply relocations, TLS, a valid entry stack and live
argument and environment storage. They preserve the argument bytes, ordered
environment including duplicates, working directory and signal mask.

The runtime calls the capture hook once before filling standard slots or
ignoring `SIGPIPE`. It then may fill missing slots without close-on-exec,
ignores `SIGPIPE`, and passes the same argument count and vector address to
the entry point. Successful initialization, including CPU feature setup,
preserves the capture and other inherited state. Capture and restoration use
one initially zero invocation byte. The command builder reads it after a
successful executable lookup. [Capture contract](../proof/native_invocation.rs)
[Shared state](../src/process/caller.rs) [Linked image check](../verification/tests/linked-startup.rs)

The capture retries interrupted probes of slots 0, 1 and 2 and the signal
disposition. Other descriptor errors count as closed slots. A failed signal
probe leaves the ignored bit clear. Exact preservation depends on accurate
probes. The adapter uses the returned flags, the handler on successful
`sigaction`, and the immediate thread errno on failure. On LP64, GNU's
pointer-sized variadic argument and musl's unsigned long carry the same
descriptor bits. Libc passes through the signed `fcntl` success value or
returns `-1` with its errno. Compile checks bind the ABI constants to
`libc`. [ABI contract](../proof/native_fcntl.rs) [Native startup fixture](../verification/tests/startup_hooks.py)

The [entry law](design.md#entry-and-transfer) uses a complete
`/proc/self/exe` target or its errno. The lookup contract permits increasing
buffers for one stable target and needs successful allocation. The target
must be absolute, NUL-free and have a filename. The [exec hook law](design.md#deriving-command-descriptor-inheritance)
retains earlier slot changes after failure. Secure startup, privileged exec
and runtime initialization failure have distinct effects. [Read-link contract](../proof/startup_path.rs)

Normal shutdown passes the chosen byte to `exit_group`. The reaper gets the
wait word `byte << 8`. Rust stdout cleanup and the
Rust and musl exit claims precede musl's exit handlers, finalizers and stdio.
A blocked or aborted phase can leave an observable prefix. A normal exit
receipt requires returning cleanup, kernel acceptance and no competing
termination. [Shutdown contract](../proof/static_exit.rs)
[Linked exit path](../verification/tests/linked-startup.rs)

### Library entry

The [entry law](design.md#entry-and-transfer) selects the original Unix
words, standalone lookup or admitted launcher path, and exit result. The
callback starts with an empty input owner. A launcher path first supplies the
diagnostic name after admission. The adapter needs byte-preserving `OsStr`
and `OsString` conversions, the standard pathname components, and the
lookup and stderr contracts. The compiler and loader expand the selected
macro arm, retain its initializer and run it as required by the
[startup contract](#startup). [Entry refinement](../proof/library_entry.rs)
[Entry driver](../src/process/entry.rs) [Path coordinates](../proof/path_coordinates.rs)
[Launcher fixture](../verification/tests/launcher-entry.rs)
[Standalone fixture](../verification/tests/startup_hooks.py)

### Supervised command admission

A single-threaded supervisor controls child reaping, the parent descriptor
table, and the dispositions and receipt of HUP, INT, QUIT, USR1, USR2, TERM,
CHLD, CONT, TSTP, TTIN and TTOU. It must account for siblings. Even a
rejected launch can discard a pending sibling notification. A sibling
exiting under the temporary waitable disposition can need reaping after
automatic reaping resumes. Failed default `SIGCHLD` setup attempts mask
rollback. [Setup driver](../src/process/signals.rs)

- **Group.** Use a read-only `/dev/tty` open with `O_NOCTTY`, libc's
  current-group result including zero, and Rustix's foreground-group query.
  Drop the terminal owner after the query or on a nonpositive group.
  A controlling terminal and positive local group permit sharing if that
  group is foreground or a stream reports a positive group. Probe slots
  2, 0, 1 after closing the terminal. Otherwise the child leads a new
  group. Rust records the group and applies `setpgid(0, group)` before
  the supervisor hook. Failure leaves the child's group unchanged and stops
  launch. Later hooks or the vendor can change membership. [Group contract](../proof/native_group.rs)
- **Standard slots.** Probe in order with `F_GETFD`. On `EBADF`, open
  `/` with `O_PATH | O_CLOEXEC`. Another probe error stops before open.
  Exclusive table access gives the lowest vacant slot. An unexpected slot
  is rejected and dropped. Retain placeholders through spawn and drop them
  in reverse order on every ordinary return, including reservation failure.
  Libc preserves errno, Rustix transfers the fresh owner, and `OwnedFd`
  drop retires the slot after a late close error. Checked Rust builds may
  probe it first. [Shared guard](../src/process/stdio.rs)
  [Guard contract](../proof/native_stdio_guard.rs)
- **Child setup.** Appending the supervisor callback preserves command
  fields and earlier callbacks. Rust validates words, prepares stream
  owners in standard descriptor order and keeps their identities and
  cleanup in the parent fork receipt. Child preparation and hooks use
  that fork's child snapshot, which also determines the reported child or
  error packet. The returning prefix remaps streams with ordered `dup2`
  calls, then applies credentials, cwd and group. Each `dup2` retries
  `EINTR` for the same pair. Any other failure stops the prefix. Success
  installs the requested standard streams, including closed inherited slots, and
  preserves high slots including the launch writer. [Command contract](../proof/native_pipes.rs)
  [Preparation receipt](../proof/child_setup.rs)
- **Parent death.** The hook requests `SIGKILL` on death of the creating
  thread and preserves a failed request's errno. `getppid` zero means
  absent and PID 1 is valid. Parent mismatch calls `_exit(127)`. A match
  restores the saved disposition, then the mask, before exec. Forked
  descendants lose the parent-death setting. [Shared hook](../src/process/launch.rs)

The private channel assumes isolated endpoints and truthful successful reads.
Rust owns the error packet, endpoint closure and any wait preceding a launch
error. A returning child error attempt reports a big-endian errno with the
`NOEX` footer on the existing writer, using `EINVAL` for a hook error
without an errno. An intact packet and successful wait give a launch error.
A terminal wait establishes termination. A traced stop can satisfy Rust's
wait test. EOF permits supervision even when the child exited before exec.
If the hook's exit determines termination, any reported status preserves
`127 << 8` and the success callback stays withheld. A retained writer may
delay EOF. A hard receive or wait failure can panic. A successful parent read
establishes delivery. [Channel contract](../proof/launch_channel.rs)
[Wait encodings](https://man7.org/linux/man-pages/man2/waitpid.2.html)

Native checks cover closed slots, placeholder failures, descriptor disposal,
stdin EOF, output pipes, allocation and fork failures, interrupted receipt
and wait, packet bytes, endpoint closure and fork-time masks. Injecting
`EMFILE` on the second pipe allocation checks retirement of the first
pair before fork. The std and libc fallback paths and untested interleavings
remain dependencies. [Lifecycle fixture](../verification/tests/process_lifecycle.py)
[Supervision fixture](../verification/tests/supervision.py)

### Signal ABI and fork

The calling thread's `sigprocmask` and `sigaction` return zero on success
and expose the same call's errno on failure. Success fills any requested
old-state output. For valid, disjoint buffers, failure preserves the mask
or disposition. GNU filters reserved signals from input. Musl filters the
saved output and may unblock its thread signals before the first caught
action. Linux excludes `SIGKILL` and `SIGSTOP` from masks. Ignoring a
signal may discard a pending notification even if the application restores
the action. Each effect records the reply, native state and signal sample.
[Shared signal drivers](../src/process/signals.rs) [Linux adapter](../src/process/linux.rs)
[Mask contract](../proof/raw_signals.rs) [Action contract](../proof/raw_sigaction.rs)

Libc encloses each returning parent birth in a raw mask save and restore.
GNU has one scope. Musl adds an outer scope blocking its application set.
Successful saves preserve an entry `SIGCHLD` block throughout birth or
rejection. A failed restore can leave extra signals blocked. A final mask
sample describes only its own instant. Native tests check scope order,
exact saved-mask reuse, birth flags, mask width and
failures of application setup and restoration on both libc variants.
The returning contracts supply other replies and pending samples.
[Fork contract](../proof/fork_mask.rs) [Returning calls](../proof/native_signals.rs)
[Lifecycle fixture](../verification/tests/process_lifecycle.py)

### Wait and delivery effects

[Supervision](../src/process/supervision.rs) uses the fork receipt to own one
child until a terminal wait or loss of authority. PID reuse cannot renew that
authority. The parent closes an implicit stdin writer. Implicit stdout or
stderr pipes cause `InvalidInput` before direct-child cleanup. The [child
adapter](../proof/native_child.rs) requires Linux catchable stop events and
exact `ECHILD` and `ESRCH` classification.

| Effect | Native contract and evidence |
| --- | --- |
| [Wait](../proof/native_wait.rs) | Rustix's pinned Linux backend retains the positive child ID in `Pid::from_child`. `waitpid(Some(pid), flags)` waits on that child without a resource-usage buffer. Poll uses `WNOHANG`, `WUNTRACED` and `WCONTINUED`. Success returns the full status word, a zero poll returns no status, and `io::Error` retains the errno. `retry_on_intr` repeats the same call until the first result other than `EINTR`. The [reaper](../src/process/waiting.rs) skips nonterminal results. [Linux wait contract](https://man7.org/linux/man-pages/man2/wait.2.html) |
| [Receive](../proof/native_delivery.rs) | Libc passes the requested mask to `rt_sigtimedwait` and returns a positive watched signal with initialized `siginfo` or its final errno. GNU makes one attempt. Musl repeats `EINTR`. A negative return samples errno once. Rustix recognizes watched numbers and libc preserves `SI_KERNEL` for [decoding](../src/process/wake.rs). A `SIGCHLD`, including a sibling's, prompts another poll. |
| [Forward](../proof/native_forward.rs) | Rustix sends the original signal once and preserves errno. The [driver](../src/process/forwarding.rs) selects a positive PID or group address below `-1`, skipping a group request for PID 1 because `kill(-1, signal)` broadcasts. [Linux signal addressing](https://man7.org/linux/man-pages/man2/kill.2.html) |

[Routing](../proof/routing.rs) makes at most one forwarding attempt per
receipt under the [job law](./design.md#deriving-process-completion). A send
failure allows supervision to continue. Signals can reach the child directly
and through forwarding. A [matching requested stop](../proof/job.rs) attempts
to install the default action, queue the signal to the wrapper's thread and
unblock it if queued. On return it attempts to reblock and restore the action.
A failed restoration keeps its signal and any earlier error.

[Cleanup](../src/process/reap.rs) preserves the fatal wait, receive or stop
error. Primary `ECHILD` ends it. Otherwise a single probe classifies even
`EINTR` as `ProbeFailed`. A terminal result ends cleanup. Only an outstanding
child authorizes direct `SIGKILL`. Success or `ESRCH` permits a blocking
wait that retries interruptions and skips nonterminal results. Cleanup can
leave a live or unreaped child. The [native lifecycle fixtures](../verification/tests/process_lifecycle.py)
check wait PID and flags, distinguish the probe from the blocking wait, check
the receive mask and GNU/musl interruption paths, and observe failed sends and
successful delivery to a child and peer.

[Progress](../src/process/wake.rs) assumes an eventually waitable child and
notification, fair service, returning calls, finite consecutive interruptions
and resumption after a stop. Sibling and target notifications can coalesce.
After the target becomes waitable, consuming their shared bit prompts a
poll that sees the terminal word if it succeeds. Once sampled, [wait ordering](../proof/primary.rs)
allows no further signal service. Progress permits a reported failure and
gives no time bound.

### Parent signal restoration during unwinding

After successful setup, the [ordinary return path](../src/process/launch.rs)
attempts the saved `SIGCHLD` disposition and then the mask, even if the
first fails. The report keeps both results. Unmasking can deliver pending
signals before return. Earlier arrivals, consumption and discarded
notifications keep their effects.

During unwind, an owned child handle drops before the armed guard. The
handle's drop leaves killing and waiting to explicit operations. The armed
guard attempts the saved pair from the beginning and returns no report.
A panic before arming can leave setup effects. A second panic escaping
cleanup aborts. The [compiled drop edges](../verification/tests/editor-unwind.py)
check the order. The [native unwind fixture](../src/process/linux/tests.rs)
checks the restored disposition and mask.

### In-place command admission

The [entry law](./design.md#entry-and-transfer) gives the public outcome
of [`Tool::exec`](../proof/public_exec.rs). A NUL in a command word, cwd or
serialized environment entry fails before stream preparation. The ordered
native effects are stream remaps, credentials, cwd, process group, `SIGPIPE`
reset and hooks as configured. Failure stops later steps and can leave
completed effects. In-place setup can allocate closed standard slots.
`dup2(1, 1)` preserves close-on-exec.

- [Credentials](../proof/command_setup.rs) set the configured effective
  group, clear supplementary groups before a configured effective user
  change, then set that user. `EPERM` from clearing groups permits the next
  step. Other errors stop setup. [Native credential fixture](../verification/tests/credential_setup.py)
- [Environment capture](../proof/supervised_command.rs) preserves unchanged
  rows in order, including duplicate keys. A command-specific rebuild uses
  an ordered key/value result and checks embedded NULs. The fixture exercises
  unchanged, edited, cleared and rejected environments in both entry paths.
  [Native environment fixture](../verification/tests/inherited-environment.py)
- The [command builder](../src/process/command_words.rs) samples caller state
  before converting the iterator and registers restoration before the
  owned-input hook. [Prepared arguments](../src/process/tool.rs) retain
  old and new owners in order. On failure retain the Rust error and copy
  `Command::get_program` as bytes before dropping the command, callbacks and
  stdio under the [ownership contract](#strong-owner-occurrences). Reporting
  requires a successful [`SIGPIPE` guard](../proof/diagnostic_exit.rs).
  Hook panics follow Rust's panic mode. [Native invocation cases](../src/process/invocation.rs),
  [failed exec and flag restoration](../verification/tests/descriptor_effects.py)

### Program lookup and image replacement

The pinned libc's [`execvp` contract](../proof/execvp.rs) runs after hooks.
An environment override installs captured rows and restores the displaced
pointer on failure. Otherwise lookup uses the live environment. An empty
name yields `ENOENT`. A slash selects a literal path. Other names use the
first `PATH=` row or libc's default, with empty fields selecting cwd.
Retries and oversized fields depend on libc. GNU can try `/bin/sh` on
`ENOEXEC` with the rejected path and original argument tail. Musl returns
`ENOEXEC`. Both continue after a denied candidate and return `EACCES` if
search exhausts after a denial. [GNU and musl lookup fixture](../verification/tests/exec-lookup.py)

[Successful transfer](../proof/exec_runtime.rs) ends the trace with path,
argv and environment. Linux supplies path resolution, permissions,
interpreter selection, exec-time descriptor closure and signal effects.
The vendor then determines its own behavior.

### Reporting and completion

The [completion law](./design.md#deriving-process-completion) defines
diagnostics, callback eligibility and the [CLI projection](../src/process/completion.rs).
[`run_command`](../src/process.rs) and the output helpers leave launch
diagnostics to the caller. `run_then` diagnoses launch failure before command
destruction. Setup or supervision failure, and restoration failure after an
exact zero wait word, drop the unused callback before scratch release. Other
declines release scratch first. An accepted callback follows command
retirement and scratch release. An unused callback drops before status
propagation.
[Completion proof](../proof/public_producer.rs)

The [signal-exit contract](../proof/native_exit_signal.rs) attempts a
default disposition, singleton mask unblock and send to the calling
thread, stopping at the first terminal receipt. Failure of reset or
unblock leaves the old disposition or mask respectively. Rejection of
the singleton mask skips unblock and send. If unblock returns an error,
the send still follows. GNU sends with `tgkill`. Musl uses `tkill` in a
temporary mask and may deliver during restoration. `SIGABRT` reset can
itself expose a pending signal during restoration. [Native probes](../verification/tests/process_lifecycle.py)
exercise delivery during unblock, a refused signal and fallback after
an injected mask error.

[Entry reporting](../proof/library_entry.rs) writes to the current stderr
under the [entry law](./design.md#entry-and-transfer). The [write contract](../proof/native_diagnostic.rs)
records accepted fragments against the live description in order. A
visible write error ends the accepted prefix. An absorbed `EBADF` marks an
unaccepted fragment and permits later writes. Rust std supplies its retry
rules, fragment handling and OS error spelling. The [native shim fixture](../verification/tests/startup_hooks.py)
injects interruption, absorbed `EBADF` and visible errors. An unblocked default
`SIGPIPE` on a broken pipe can [end execution](../proof/diagnostic_exit.rs)
before the write returns, leaving cleanup and reporting incomplete.

The [quoted Path formatter](../proof/quoted_path.rs) assumes Rust's Debug
spelling of the original Unix path bytes, with hexadecimal escapes for
malformed UTF-8 and an accepted prefix on formatter error. [Formatter fixture](../src/files.rs)

## Installer effects

The installer assumes stable cwd and unchanged program, shim and private
names during the operation. Other installers may compete for the exclusive
claim. A failed claim confers no right to unlink the competing entry. Bash
must honor the script's expansions, patterns and status tests.
[Installation law](design.md#adjacent-installation)

| Utility operation | Contract |
| --- | --- |
| Allocate | `mktemp` creates a private entry with the generated name. Partial output or a failed reply can leave it behind. Only a complete name passes the guard. |
| Copy and sync file | Copy targets the private file and may report success with wrong bytes. Successful sync persists the verified bytes and mode. |
| Compare bytes | Given stable regular operands, `cmp -s -- "$wrapper" "$staged"` leaves bindings and bytes intact. Exit 0 establishes complete equality, 1 establishes difference, and 2 reports trouble. A nonzero or lost reply blocks progress. Pass a literal source `-` as `./-`. [GNU Diffutils manual](https://www.gnu.org/s/diffutils/manual/diffutils.pdf#page=65) |
| Claim and unlink | A successful hard link gives the hidden name to the staged inode without replacement. Unlink affects only the named entry. Cleanup can fail or lose its reply. |
| Sync directory and exchange | Successful sync persists the reached bindings. Exchange atomically swaps the entries. A failed or lost reply can follow a completed exchange. |

The native fixture exercises selected prefixes with the packaged utilities.
Composition across all admitted prefixes remains open.
[Native installer fixture](../verification/tests/install-adjacent-wrapper.sh)
[Installer verification](verification.md#adjacent-installation)

## Connecting the model to Linux

Verus checks the shared production Rust over observations admitted by these
contracts. Assume valid Linux ABI layouts and replies on AArch64 and x86-64,
stable errno through conversion, valid pointer lifetimes and the CPU,
allocator, atomic, runtime
and caller contracts. On returning paths, required allocations, locks,
callbacks and destructors finish. Unbounded retries eventually receive a
reply outside the retry condition. [Verification methods](verification.md#choice-of-verifier)
