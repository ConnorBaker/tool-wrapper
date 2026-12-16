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

The [shared reader](../src/files/read_budget.rs) composes those effects.
Its [Linux adapter](../src/files.rs) relies on followed pathname status,
read-only nonblocking open that retries `EINTR`, descriptor status for the
opened slot, ownership transfer from Rustix to `File`, and `File` drop.
Converting a Rustix error to `io::Error` preserves its errno. The
[native GNU fixture](../verification/tests/response.py) checks the flags
and observation order, an interrupted and retried open, a hard open
failure, and release after a failed descriptor sample.

The Linux `File` boundary assumes one seek per measurement or rewind and
preserves the kernel's error. Collection calls `Read::take(limit).read_to_end`
on the same file. Every positive-count request stays within the cap left
after preceding successful reads. An interrupted read can retry. Positive-count
EOF or another error ends collection. The capped read returns the collected
bytes on success. A fallible vector reservation that returns an error reports
`OutOfMemory` without an errno in the pinned std library. The native fixture also checks
the cap, positive-count EOF, and interrupted and hard read failures both at
the first request and after a prefix. The [reserve error test](../src/files.rs)
checks the actual conversion of a vector reservation failure and distinguishes
it from `ENOMEM`. [Rust `Seek` contract](https://doc.rust-lang.org/std/io/trait.Seek.html#method.rewind),
[Rust `Read` contract](https://doc.rust-lang.org/std/io/trait.Read.html#method.read_to_end),
[Rust `Take` contract](https://doc.rust-lang.org/std/io/struct.Take.html)

[`ReadError`](../src/files/read_error.rs) distinguishes the two type checks,
excessive size, length mismatch and the I/O operation that failed. Rewind and
collection errors retain the admitted measurement. A raw `ENOMEM` and a failed
vector reservation differ. Only the kernel error carries an errno. Open and
read can retry `EINTR`. A seek error propagates.

The [diagnostic boundary](../proof/response_diagnostic.rs) assumes that
`std::io::Error` reports the supplied category, exposes a supplied custom
payload by type and keeps a supplied OS code. Literal errors preserve their
message bytes and the distinction between a static message and an owned
payload. [Rust `Error` contract](https://doc.rust-lang.org/std/io/struct.Error.html)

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

The [shared walk](../src/response/replay.rs) and [loader](../src/response/load.rs)
establish this law for a frame adapter that passes the exact bytes and source
context to the selected grammar, gives each editor call an empty staging
collection, and releases unused owners before the next operation. The Unix
adapter relies on `Cow` keeping the borrowed argv's words unchanged until
mutation and cloning them in order into the owned buffer. Conversions between
Unix bytes, `OsStr` and `Path` preserve all bytes, including non-UTF-8 bytes.
The [cwd contract](#working-directory-aliases) supplies each sampled directory.
The pinned Unix `Path::absolute` rejects an empty spelling before consulting
the cwd and returns its static InvalidInput error.
On return, moving the changed argv and retained owners into `PreparedArgs`
transfers them to the caller. The [native response tests](../src/response/tests.rs)
exercise the public entry points, owner release and arbitrary formatter cuts.

For reporting, the response failure selects the message, original error,
read failure or argument index before formatting. The formatter first
writes any response path and delegates the source only after that prefix
succeeds. The boundary assumes the standard borrowed error upcast,
decimal display, and propagation of formatter failure. [Rust `Cow`](https://doc.rust-lang.org/std/borrow/enum.Cow.html), [Unix `OsStrExt`](https://doc.rust-lang.org/std/os/unix/ffi/trait.OsStrExt.html), [Rust `fmt::Display`](https://doc.rust-lang.org/std/fmt/trait.Display.html)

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

The environment contract observes one snapshot and takes the first matching
row. The returned Unix value retains every byte up to the terminator.
The [public test](../src/path_prefix_map.rs) invokes a subprocess with the
variable unset, with a non-UTF-8 value, and with a malformed rule.

On return, `std::env::current_dir` reports an absolute byte path sampled from
the caller's working directory or returns an error. Its temporary descriptors
are gone and the caller's live slots are preserved. The proof records one
such sample. Buffer growth, libc's ancestor walk and intermediate syscalls
are part of this [standard-library contract](https://doc.rust-lang.org/std/env/fn.current_dir.html).
Native [alias tests](../src/path_prefix_map.rs) exercise the use of that sample
with matching, mismatched and missing directory bindings.

The [store path matcher](../src/nix_store.rs) receives the normalized Unix
component stream documented by [`Path::components`](https://doc.rust-lang.org/std/path/struct.Path.html#method.components).
Root, initial dot and parent are distinct tokens. A normal component retains
its bytes. The shared matcher proves the prefix, hash-name and parent
conditions over that stream.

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

The [staging driver](../src/files/staged.rs) orders visits to the argument
predicate and encodes only after every visit succeeds. The Linux adapter
uses `memfd_create` with `MFD_CLOEXEC` and `F_DUPFD_CLOEXEC` with minimum
descriptor 3. On success each API hands over its reported slot. On failure
the original errno survives conversion to `io::Error`. The adapter relies on
the positioned-write contract and the standard zero-write error, consuming
the owned file on release. [Descriptor traces](../verification/tests/descriptor_effects.py)
exercise the packaged bindings, failures and retained slot flags.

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
When a scratch lease is supplied, the command holds a separate
descriptor slot. See [strong counts](../proof/native_arc.rs) and
[command destruction](../proof/command_drop.rs).

The Rust boundary supplies the following effects on returning execution.
Each successful clone adds one strong owner for the same file. Each
release consumes one owner, and only the release observing a prior
strong count of one runs the file destructor. That destructor closes
the slot under the [Linux close contract](#file-descriptors-and-ownership).
For a command, the pinned standard library drops the initialized
callback slice in order before its owned stdin, stdout and stderr,
in that order. A response input vector releases its initialized elements
in order. These contracts assume sound Rust ownership and no external
close or reassignment of wrapper-owned slots.

## Artifact source offsets

For a given byte image, a checked range selects the same bytes on a borrowed
slice and a stable file. [Exact reads](../proof/elf_exact_read.rs) and
[writes](../proof/artifact_exact_write.rs) advance on positive transfers and
retry an interruption at the same offset. Zero progress with bytes left means
unexpected EOF or `WriteZero`. A failed owned read returns no buffer.
An internal read into borrowed storage can leave a prefix. A failed buffered
write can change a prefix. Direct I/O can damage the final attempted interval.

The proof takes the returning `FileExt::read_exact_at` and `write_all_at`
effects as contracts on the pinned Rust and Linux combination. Each attempt
uses the same descriptor and an absolute offset. An interrupted attempt
keeps its offset and suffix. Both proofs derive progress and the terminal
result from the [same raw reply law](../proof/transfers.rs), including
Rust's libc request cap and errno. Under the pinned read contract, a later
failure leaves the acknowledged prefix in the destination. Rust's public API
leaves the failed destination unspecified. The [native EOF test](../src/artifact.rs)
exercises the pinned prefix. The [native ELF fixture](../verification/tests/producer_effects.py)
checks positioned reads, offsets and interruptions. The
[staging fixture](../verification/tests/response.py) checks interrupted
writes and a real short write followed by `EFBIG`. [Rust `FileExt` contract](https://doc.rust-lang.org/std/os/unix/fs/trait.FileExt.html),
[Linux positioned I/O](https://man7.org/linux/man-pages/man2/pread.2.html),
[Linux write effects](https://man7.org/linux/man-pages/man2/write.2.html)

For progress, assume requests fit the address space, allocation succeeds
and each transfer advances after finitely many interruptions. Flag checks
must succeed with append clear. Any requested resize must fit a signed file
offset and succeed after finitely many interruptions. These conditions apply
only to attempts in the current call. Returning success follows from these
conditions and the recorded result. Eventual return of the pinned FileExt
operation under returning syscalls and finite retries is an environmental
assumption.

The pinned `object` ELF64 reader supplies positioned byte requests for the
header at zero, table rows at their ELF coordinates, and the selected name
table at its declared range. It validates ELF magic, class, encoding and
identification version. With the little-endian layout selected by the
adapter, it obtains extended section counts, program counts and name-table
indices from section zero when the corresponding header fields designate
that form. A successful typed read retains the requested byte address and
partitions those initialized bytes into rows of the checked width. This is
the vendor API contract used to derive the request and borrow laws. The
[layout assertions](../src/artifact/object_elf.rs) check the concrete field
offsets, widths and alignments. The [object harnesses](../proof/object_elf.rs)
exercise the actual API on bounded requests.

The pinned `object` reader's delimiter search uses `memchr` on the
requested slice. Its first-match contract returns the least matching
index relative to that slice, or no index if the whole slice lacks a
match. ELF name reads borrow the prefix before that byte, and a missing
terminator fails name lookup. The proof assumes that the selected vendor
search path has that behavior. The [ELF adapter](../proof/elf_wire_rows.rs)
derives the prefix using the [first-index law](../src/bytes.rs).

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

[Acquisition](../src/scratch/acquire.rs) validates the marker name and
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

The [adapter model](../proof/scratch_acquire.rs) connects the
production admission order to directory creation, the returned file
description, two status samples and an intervening lock. The returning
Rustix open contract retries on `EINTR` with the same arguments and
preserves the last errno. On success it returns a fresh directory
description with close-on-exec. Reopening `.` relative to the lease
keeps the directory object but has an independent lock identity.
The [native scratch cases](../src/scratch.rs) exercise permission
changes during lock acquisition, competing owners, failed reopen and
pathname replacement. [Linux open](https://man7.org/linux/man-pages/man2/open.2.html)
[Linux flock](https://man7.org/linux/man-pages/man2/flock.2.html)

[File drop](../proof/native_dirstream_close.rs) attempts one close for a
live owned slot and discards the return status. Linux retires the slot
even after an interrupted close. The explicit direct-editor close reports
the libc result. GNU retains an interrupted status and musl treats it as
released. [Linux close](https://man7.org/linux/man-pages/man2/close.2.html)

The [metadata contracts](../proof/native_path_status.rs) sample one named
object or one open description. `Path::symlink_metadata` and
`DirEntry::metadata` leave the final symlink unresolved. GNU directory-entry
status uses the live directory descriptor and the entry name. The musl
route uses the directory spelling and entry name, so it requires that
spelling to retain its binding. `File::metadata` samples the open descriptor
even if the pathname is rebound. One receipt records the subject and
returned status or errno. The proof assumes the library publishes the
corresponding metadata fields. Internal `statx` probes, cache transitions and
legacy fallbacks sit inside this contract.
[Path metadata](https://doc.rust-lang.org/std/fs/fn.symlink_metadata.html)
[Directory entry metadata](https://doc.rust-lang.org/std/fs/struct.DirEntry.html#method.metadata)
[Descriptor metadata](https://doc.rust-lang.org/std/fs/struct.File.html#method.metadata)

### Directory streams during recursive removal

The [preparation driver](../src/scratch/prepare.rs) uses a cursor over
the held directory's procfs path. Its `ReadDir` contract requires
complete finite enumeration of the remaining entries under the stable
binding. Each returned `DirEntry` supplies the same copied component for
selection and removal. Iteration may report an error. The final drop
retires the cursor and restores its transient descriptor and allocation
effects. Marker creation uses create-new within that same directory,
and reports the created file's metadata after relinquishing its handle.
[Rust ReadDir](https://doc.rust-lang.org/std/fs/struct.ReadDir.html)
[Rust DirEntry](https://doc.rust-lang.org/std/fs/struct.DirEntry.html)

The [returning remove-directory contract](../proof/scratch_tree.rs)
uses a no-follow root sample. Removal may delete only names under the
admitted root and leaves the rest of the namespace and the caller's
descriptors intact. Success leaves the root absent. Errors may leave a
partially pruned tree. Traversal and transient resource cleanup within
`std::fs::remove_dir_all` are library obligations. The
[native fault probes](../nix/directory-unwind.nix) check selected exceptional
paths in the pinned GNU and musl standard libraries.
[Rust remove_dir_all](https://doc.rust-lang.org/std/fs/fn.remove_dir_all.html)

The [unlink contracts](../proof/native_unlink.rs) assume returning libc
operations preserve the attempt's errno and leave open descriptors alone.
Success removes exactly the resolved final name. Under a stable namespace,
a failed attempt leaves the bindings unchanged and an absent-name reply
establishes absence when there is a selected binding coordinate.
`std::fs::remove_file` rejects embedded NUL before reaching libc. The
[native cleanup tests](../src/scratch.rs) exercise rebinding and removal of
a symlink without touching the target. The
[producer trace](../verification/tests/producer_effects.py) checks the
failed direct-edit lookup, unlink and close order, including propagation
of an unlink error.
[Linux unlink contract](https://man7.org/linux/man-pages/man2/unlink.2.html)

[Confinement](../proof/scratch_tree.rs) concerns reachable names. It assumes
cooperating holders, working procfs, local exclusive creation and locking,
stable bindings, disjoint subtrees and complete finite enumeration despite
removals. Hard-link metadata and aliases through mounts need separate
reasoning. Acquisition progress also needs lock service and finitely many
lost-binding retries.

## Publication

### Unix path coordinates

[Lexical resolution](../proof/path_coordinates.rs) treats paths as Unix
bytes. It preserves ordinary components, `..`, and a trailing separator
while skipping redundant separators and `.`. Exactly two initial slashes
are preserved. Relative paths use one current-directory observation and
propagate its error. Empty input fails before that observation.
[Rust absolute paths](https://doc.rust-lang.org/std/path/fn.absolute.html)

The basename and parent contracts use the original bytes. The basename
requires a final ordinary component after lexical trimming. The parent
is the prefix left after removing the final significant component, which
may be `..`. Any parent returned for a rooted path stays rooted.
Publication uses these coordinates after rejecting terminal directory
spellings. The shim and the response loader also use the standard-library
name or parent operation.
[Rust path operations](https://doc.rust-lang.org/std/path/struct.Path.html#method.parent)

### Staged output

[Reservation](../src/output/reservation.rs) checks the destination before
creating a private sibling directory. It requests mode `0700` and uses
bounded name retries. A trailing slash or final `.` or `..` is invalid. The
staged child has the destination's basename. Initial absence selects atomic
`RENAME_NOREPLACE`. An existing regular file allows replacement. In that mode
another writer can still win the race between the final check and rename.

The returning [Tempfile creation contract](../proof/native_reservation.rs)
allows up to 65,536 nonrecursive directory creation attempts from the pinned
builder. Each name has the supplied prefix and six ASCII alphanumeric bytes.
A name collision or address-in-use reply permits the next attempt. A
different failure retains the candidate and underlying error. Success
returns one owner with cleanup enabled. Dropping the owner attempts recursive
removal. Explicit close returns that attempt's result and disarms the
destructor. The [native fixture](../verification/tests/producer_effects.py)
checks creation mode, candidate spelling, retries and cleanup.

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

The [Linux adapter contracts](../proof/native_commit.rs) assume Rustix
preserves the ordered pathname bytes and live descriptor operands. An open
or `File::sync_all` repeats only after `EINTR` with the same arguments until
a terminal reply. An open returns the fresh owning slot. Pathname and
descriptor status leave the descriptor table intact. The chosen rename
operation returns one reply. Errno conversion preserves the original number.
[Native injection](../verification/tests/producer_effects.py) checks syscall
order and operands, interrupted syncs, and failed edits, renames, descriptor
closes and syncs.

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
`AT_SECURE=0`. The loader and runtime establish the executable's
relocations, TLS, a valid entry stack, and live argument and environment
storage. They preserve the original argument bytes and ordered environment,
including duplicates, as well as the working directory and signal mask.

The runtime calls the [capture hook](../proof/native_invocation.rs) once
before filling missing standard descriptors or ignoring `SIGPIPE`. The
hook probes slots 0, 1 and 2 and the signal disposition. It retries
interruptions. Any other descriptor probe failure records a closed slot. A
failed signal query leaves the ignored bit clear. Exact preservation requires
accurate probes.

The [shared capture and restoration](../src/process/caller.rs) use one
initially zero invocation byte. Native execution stores and reads it in the
startup and command-construction order above. The [Linux adapter contract](../proof/native_invocation.rs)
uses the returned descriptor flags, initialized handler only on successful
`sigaction`, and the calling thread's immediate errno only on failure.
On the supported LP64 targets, GNU libc's pointer-sized variadic argument and
musl's unsigned long transmit the same descriptor operand bits. The
[fcntl contract](../proof/native_fcntl.rs) uses Linux's signed syscall reply.
The libc success value is unchanged, and failure returns `-1` with its
corresponding errno. The production compile checks bind the ABI constants to
`libc`. The [native startup fixture](../verification/tests/startup_hooks.py)
checks query order, retries, restoration and errno on actual calls.

Successful runtime initialization, including CPU feature initialization,
preserves the snapshot and inherited state. It may fill a missing standard
descriptor with a non-close-on-exec descriptor and it sets `SIGPIPE` to
ignored. It calls the wrapper entry with the same argument count and vector
address. The shim reads the saved byte when it builds the command after
resolving the executable. A wrapper lookup failure skips that read.
The [linked-image check](../verification/tests/linked-startup.rs) checks
the initializer table and selected entry instructions in the packaged ELF.
The startup proof assumes successful runtime execution of this handoff.

The exec hook marks each captured closed slot close-on-exec, tolerates an
absent slot and stops on other errors. Earlier changes remain. It restores
an observed ignored `SIGPIPE` when reached. Secure startup, privileged image
replacement and runtime initialization failure have different effects.

A standalone lookup relies on [the returning read-link contract](../proof/startup_path.rs)
for the complete `/proc/self/exe` target or the observed errno. The contract
allows successive reads of the same stable target with increasing capacity
when a buffer fills. It requires successful allocation. A successful lookup
needs an absolute, NUL-free target with a filename to find the vendor.
The [installed path](../proof/startup_path.rs) selects the adjacent
`.<name>-wrapped`. Launcher mode uses its operand instead. Standalone
forwarding keeps argument bytes and the ordered raw environment, including
duplicates. An ordinary returning shim passes the same exit byte through
[runtime shutdown](../proof/static_exit.rs) to `exit_group`. The runtime
contract orders Rust stdout cleanup and the Rust and musl exit claims before
musl's exit-handler, finalizer and stdio phases. A blocked or aborted phase
can leave a prefix without a normal exit receipt. A normal receipt requires
returning cleanup, kernel acceptance and no competing termination. Its
wait word is the original byte shifted into the high eight status bits.
The [linked-image check](../verification/tests/linked-startup.rs) checks
the selected musl exit path and its status handoff to the syscall.

### Library entry

The [entry driver](../src/process/entry.rs) consumes the original Unix
argument words. Standalone mode samples the installed path through
`read_link("/proc/self/exe")`. Launcher mode consumes the leading private
options and one absolute, named path without sampling the installed path.
The callback receives the selected argument zero, remaining arguments, path
names and an empty input owner. A returning callback supplies the low exit
byte. A rejected path or returning callback error attempts one stderr
diagnostic and returns 1. The launcher path supplies the diagnostic name
only after admission.

The Unix `OsStr` and `OsString` conversions preserve bytes and the
`Path::file_name` and `Path::parent` observations follow the [component law](../proof/path_coordinates.rs).
The compiler and loader must expand the selected macro arm and retain and run
its initializer under the [startup contract](#startup). The [compiled launcher](../verification/tests/launcher-entry.rs)
and [standalone and pass-through fixtures](../verification/tests/startup_hooks.py)
exercise these connections for concrete inputs. The [entry refinement](../proof/library_entry.rs)
relies on the file lookup, byte conversion and stderr contracts at those calls.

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
   membership. The Linux adapter's boundary contracts cover the read-only
   `/dev/tty` open with `O_NOCTTY`, libc's current-group reply including zero,
   Rustix's foreground-group query on the selected descriptor, and disposal of
   the single owner after the query or on the nonpositive-group branch. The
   command contract assumes Rust records the selected group and applies
   `setpgid(0, group)` in the child before the supervisor hook. A failed
   assignment leaves the child's group unchanged and stops launch.
3. The [shared spawn guard](../src/process/stdio.rs) probes standard slots
   in order with `F_GETFD`. A reported `EBADF` requests an owner of `/` with
   `O_PATH | O_CLOEXEC`. Another probe error stops before opening. Under
   exclusive descriptor-table access, Linux opens the lowest vacant slot.
   Production also rejects an unexpected slot and drops that owner. The
   parent keeps its placeholders through spawn and drops them in reverse
   order on every ordinary return, including a later reservation failure.
   The [native contracts](../proof/native_stdio_guard.rs) assume returning
   libc queries preserve errno, Rustix opens transfer ownership, and an
   `OwnedFd` drop retires its live Linux slot even after a late close error.
   A checked Rust build may probe the owned slot before closing it. The
   [lifecycle fixture](../verification/tests/process_lifecycle.py) observes
   the requests and injects errors into the second probe or open.
   After fork the child inherits the prepared table and hooks. The
   supervisor hook requests `SIGKILL` on death of the creating
   thread, checks the parent again and exits 127 on mismatch. A match leads to
   restoration of the saved disposition and then the mask before exec. Forked
   descendants do not inherit the parent-death setting.
   The [command dependency contract](../proof/native_pipes.rs) assumes Rust
   validates command words, prepares stream owners in standard descriptor
   order and preserves the identities and cleanup reported by the parent
   fork receipt. The child remap contract assumes ordered `dup2` operations
   with `EINTR` retried for the same pair and other failures stopping remap.
   The [child preparation receipt](../proof/child_setup.rs) also assumes the
   returning effects of that prefix in the same child. It records remapping,
   credentials, working directory, then process group, stopping at the first
   error. On success the child's standard streams identify the requested
   descriptions at exec, including closed inherited slots. The prefix
   preserves the high descriptor bindings, including the launch writer.
   The [lifecycle](../verification/tests/process_lifecycle.py) and
   [supervision](../verification/tests/supervision.py) fixtures exercise the
   closed-slot launch, descriptor disposal, stdin EOF and returned output
   pipes through compiled binaries. The lifecycle fixture injects `EMFILE`
   on the second pipe allocation and checks that the first pair is retired
   before any fork. The detailed libc fallback paths and untested replies
   or interleavings remain assumptions.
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

The [Command launch contracts](../proof/native_pipes.rs) bind the shared
guard and launcher to the Unix API. Installing the supervisor appends one
owned callback and preserves the command fields and earlier callbacks.
The stdio setup and ordered hooks act on the child snapshot of the same
fork. A registration failure from the parent-death request returns its
errno, and `getppid` returning zero means absent while PID 1 is valid.
The [shared hook](../src/process/launch.rs) checks the captured parent
before restoring the signal state. The Linux adapter invokes `_exit` on a
parent mismatch. Rust's channel owns the child error packet, endpoint
closure and any wait preceding launch failure. The helper proofs use
these effects as premises. The [native lifecycle tests](../verification/tests/process_lifecycle.py)
observe socket allocation and fork failures, receipt and wait interruption,
packet bytes, endpoint closure and fork-time signal changes.
The contract also assumes that Rust runs the child setup against the
same snapshot it used to create the reported child or to send the error
packet. The proof connects that observation to the shared hook and to the
caller-visible result. Rust's private fork and transport implementation
is a dependency assumption. In particular, a returning child error attempt
reports one big-endian errno with the `NOEX` footer on the existing writer.
The proof checks the parent's interpretation of the observed bytes and
successful wait separately from packet creation and delivery.

### Signal ABI and fork

The [signal drivers](../src/process/signals.rs) use the [Linux adapter](../src/process/linux.rs)
on the calling thread. The boundary assumes that libc `sigprocmask` and
`sigaction` return zero on success and otherwise expose the same call's
errno. A successful call requesting the old value fills that argument. For
valid, disjoint buffers, a failed mask or disposition change leaves its
target value intact. GNU libc filters its reserved signals on mask input.
Musl filters them from the saved output and may unblock its own thread
signals before installing the first caught action. The kernel removes
`SIGKILL` and `SIGSTOP` from attempted masks. Setting a disposition to
ignore may discard its pending notification even though the application
later restores the action. The [mask](../proof/raw_signals.rs) and
[action](../proof/raw_sigaction.rs) contracts pair each result with its
native observation, its mask or action state, and the signal sample at
the effect.

The [fork contract](../proof/fork_mask.rs) assumes that each returning
parent birth is enclosed by libc's raw mask save and restore. GNU libc
has one scope. Musl adds an outer scope that blocks its application set.
If the saves succeeded, an entry mask containing `SIGCHLD` keeps it blocked
through the scopes on both birth success and rejection. A failed restore
can leave extra signals blocked. A failed save falls outside the guarantee.
The final mask alone cannot establish that the guard held throughout.
The [native lifecycle fixture](../verification/tests/process_lifecycle.py)
checks the scope order, exact saved-mask reuse, birth flags and mask width
for successful and rejected calls with both libraries. It also injects
failures into application signal setup and restoration and checks the
returned errors. The [returning-call contracts](../proof/native_signals.rs)
remain assumptions for other replies and pending samples.

### Wait and delivery effects

[Supervision](../src/process/supervision.rs) owns one forked child through its
final wait or loss of authority. PID reuse cannot authorize another request.
The parent closes an implicit stdin writer. Implicit stdout or stderr pipes
trigger a supervision failure and direct-child cleanup.
The [child adapter contract](../proof/native_child.rs) requires Linux catchable
stop events, a direct owned-child `SIGKILL` cleanup request, and exact
`ECHILD` and `ESRCH` classification. The implicit-pipe rejection is an
`InvalidInput` cause separate from a kernel errno. The [actual lifecycle
fixtures](../verification/tests/process_lifecycle.py) inject wait and send
failures and observe that cleanup retains the primary error.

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

The [wait adapter contract](../proof/native_wait.rs) uses Rustix's pinned
Linux backend. `Pid::from_child` retains the positive live child ID.
`waitpid(Some(pid), flags)` samples only that child, uses no resource-usage
buffer, and supplies the complete raw status on success. A zero nonblocking
reply carries no status. Rustix preserves the Linux errno in `io::Error`.
`retry_on_intr` repeats the same call after `EINTR` and returns its first
different result. The [verified reaper](../src/process/waiting.rs) consumes
that result and resumes only on a nonterminal observation. The native
[lifecycle fixtures](../verification/tests/process_lifecycle.py) check the
wait PID and flags and distinguish the cleanup probe's single attempt from
the blocking wait's retry. [Linux wait contract](https://man7.org/linux/man-pages/man2/wait.2.html)

The [verified forwarding driver](../src/process/forwarding.rs) chooses a
positive process ID or a group address below `-1`. A group request for PID
1 makes no attempt because Linux interprets `kill(-1, signal)` as a
broadcast. The [Rustix adapter contract](../proof/native_forward.rs) sends
the original signal once to the selected address and reports its errno.
The lifecycle fixture uses a real child and peer to distinguish process
and group delivery. [Linux signal addressing](https://man7.org/linux/man-pages/man2/kill.2.html)

The [receive adapter contract](../proof/native_delivery.rs) assumes that libc
passes the requested mask to `rt_sigtimedwait` and returns its positive watched
signal with initialized `siginfo` or its final errno. GNU returns after one
attempt. Musl may repeat on `EINTR`, with finite consecutive retries as a
progress premise. The wrapper reads errno once on a negative return. Rustix
recognizes the watched signal numbers and libc preserves whether `si_code`
is `SI_KERNEL`. The [shared decoder](../src/process/wake.rs) uses those facts
to dispatch a retry, error, child change or signal. The [native lifecycle
fixture](../verification/tests/process_lifecycle.py) checks the mask and call
arguments, then injects `EINTR` to distinguish GNU's return to the supervisor
from musl's internal retry.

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

The [credential contract](../proof/command_setup.rs) records the optional
effective group change, clearing supplementary groups before a configured
user change, and the effective user change. It permits `EPERM` from the
supplementary-group call and reports any other credential error before
later steps. The [environment capture contract](../proof/supervised_command.rs)
keeps an unchanged environment in order. When Rust rebuilds the
environment for command-specific changes, the contract describes the
ordered key/value result and its embedded-NUL check. The [native
credentials fixture](../verification/tests/credential_setup.py)
observes the credential order and failure handling through `Command`.
The [environment fixture](../verification/tests/inherited-environment.py)
observes raw duplicate keys, explicit edits, clearing, and NUL failures
in compiled supervised and standalone entry paths.

On failure the wrapper keeps the Rust error and copies the program
from the command before dropping it. The [diagnostic](../proof/diagnostic_exit.rs)
needs a successful `SIGPIPE` guard. A normal failure returns 127.
A hook panic follows Rust's panic mode.

The [command builder](../src/process/command_words.rs) samples the saved
caller state before converting a public caller iterator and registers the
restoration hook before the owned-input hook. [Prepared arguments](../src/process/tool.rs)
retain all previous and newly supplied owners in order. The active
command's program is sampled through `Command::get_program`. Its byte
view is copied out before Rust drops the command and invokes the callback
and stdio destructors under the [ownership contract](#strong-owner-occurrences).
The [native invocation tests](../src/process/invocation.rs) exercise the
iterator evaluation order, the byte representation and retained owners.
The [descriptor fixture](../verification/tests/descriptor_effects.py)
observes failed exec and the hook's attempts to restore the selected flags.

### Program lookup and image replacement

[Lookup](../proof/execvp.rs) runs after hooks. An environment override
installs the captured rows and restores the displaced pointer on failure.
Otherwise lookup sees the live environment. An empty program name yields
`ENOENT`. A slash selects a literal path. Other nonempty names use the first
`PATH=` row or the linked libc's default. An empty field selects the current
directory. Retry rules and oversized fields depend on the pinned libc. GNU can
try `/bin/sh` on `ENOEXEC` with the rejected path followed by the
original argument tail. Musl propagates that error. Both continue after a
denied candidate and report `EACCES` if the search exhausts after any such
denial. These rules enter the supervised proof as a contract for the linked
libc's `execvp`. The [native lookup fixture](../verification/tests/exec-lookup.py)
exercises the real GNU and musl paths, including their different `ENOEXEC`
outcomes.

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

The shared status driver stops at the first terminal receipt. Its libc
contract records reset, singleton unblocking and a send to the calling
thread in order. A failed reset leaves the old disposition. A failed
unblock leaves the old mask. GNU sends with `tgkill`. Musl sends with
`tkill` inside a temporary mask and may deliver during restoration. For
`SIGABRT`, the reset itself can expose a pending signal during restoration.
The proof assumes these platform-specific observations at the libc
boundary and derives the possible returning codes and terminal prefixes.
The [GNU and musl native probes](../verification/tests/process_lifecycle.py)
exercise a pending signal delivered during unblock, a refused signal and
the fallback after an injected mask error.

On success [wrapper entry](../proof/library_entry.rs) uses the low byte
of the adapter's code. On error it attempts a line on the current stderr
and gives 1. [Diagnostic writes](../proof/native_diagnostic.rs) can stop
after a prefix. Rust can suppress `EBADF` on a fragment and continue
with later text. An unblocked default `SIGPIPE` on a broken pipe can
[end execution](../proof/diagnostic_exit.rs) before a write returns, so
subsequent cleanup and reporting need not happen.

The returning stderr contract records writes in order against the live
stderr description. Accepted bytes form a prefix of the diagnostic until a
visible write error. If Rust std absorbs an `EBADF`, the receipt marks the
unaccepted fragment before later writes. The model assumes std's write retry,
fragment handling and OS error spelling. The native shim fixture exercises
interruption, absorbed `EBADF` and visible error against the actual stderr
writer. The [Unix path formatter](../proof/quoted_path.rs) assumes Rust's
quoted Path Debug spelling over the original bytes, including hexadecimal
escapes for malformed UTF-8 and an accepted prefix on formatter error.
The [native formatter fixture](../src/files.rs) exercises that spelling and
each failure prefix.

## Installer effects

The [installation law](design.md#adjacent-installation) assumes a stable
working directory and no outside changes to the program, source shim or
private names. It assumes Bash evaluates the checked expansions, patterns
and status tests as modeled, and the selected utilities satisfy these
contracts. [Production connections](production-connections.md#adjacent-installer)
Other installers may compete to claim the hidden name. Claim is exclusive,
and a failed claim supplies no authority to unlink a competing entry.

| Operation | Assumed effect |
| --- | --- |
| Allocate and capture | Any created file is private and has the generated name. A partial output or failed reply can leave the file behind. Only a complete name passes the guard. |
| Copy and file sync | The copy targets the private file. Even a successful copy may have wrong bytes. A successful file sync persists the verified contents and mode. |
| Byte comparison | With each operand naming its intended stable regular file throughout the comparison, `cmp -s -- "$wrapper" "$staged"` leaves both byte strings and bindings intact. Exit 0 establishes equality of the complete byte strings. Exit 1 reports a difference and exit 2 reports trouble. Any nonzero status or lost reply withholds authorization to proceed. The literal source name `-` is passed as `./-`. [GNU Diffutils manual](https://www.gnu.org/s/diffutils/manual/diffutils.pdf#page=65) |
| Claim and unlink | A successful hard link retains the staged inode under the hidden name without replacement. Unlink affects only its named entry. Cleanup can fail or lose its reply. |
| Directory sync and exchange | A successful sync persists the reached bindings. Exchange atomically swaps the public and hidden entries. An unsuccessful or lost reply may follow a completed exchange. |

The [native fixture](../verification/tests/install-adjacent-wrapper.sh)
exercises selected prefixes with the packaged utilities. Composition over
all admitted prefixes remains open. [Installer inventory](verification.md#open-connections)

## Connecting the model to Linux

Verus checks the shared production Rust for all observations admitted by the
model's contracts. This scope assumes valid Linux ABI
layouts and replies on AArch64 and x86-64, stable errno through each failed
call's conversion, and valid pointer lifetimes. The CPU, allocator, atomics,
runtime and caller must honor the contracts at their boundaries. Returning
paths require any necessary allocations, lock acquisitions, callbacks and
destructors to finish. Unbounded retries need an eventual reply other than the
retried error.

See [verification methods and checks](verification.md#choice-of-verifier).
