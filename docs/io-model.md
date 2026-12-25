# Linux I/O and process model

The contracts below specify what each native observation establishes and
which effects can precede a failure. See the [domain laws](design.md#domain-laws)
for caller-visible results and the [verification inventory](verification.md#work-status-and-next-steps)
for proof coverage.

## Artifact descriptors

[`Artifact::file`](../src/artifact/admission.rs) takes type and length from `fstat` on
the borrowed descriptor.
`F_GETFL` can fail separately. Use a byte-addressable regular file with a
meaningful size. Keep its description, flags, length and contents stable
through aliases outside the requested edit. An alias can set `O_APPEND` after
a check and make a positioned Linux write append.
[Artifact law](design.md#public-positioned-reads) · [Native adapter](../proof/artifact/native_artifact.rs)

The direct editor receives the file after fresh length and flag checks. Its contract
accepts any admitted file, respects the descriptor borrow and relates its
reply to the final file state. Edits can survive an error. The wrapper preserves the open description,
seek position and close-on-exec bit.
[Callback contract](../proof/files/public_producer_direct.rs)

## File reads

- Follow the path, open read-only with `O_NOCTTY | O_NONBLOCK | O_CLOEXEC`
  and sample the resulting slot. Both observations must report regular files,
  even if the path changed. Embedded NUL fails before lookup. Rustix retries
  interrupted opens, transfers a fresh owner to `File` on success and
  preserves errno through `io::Error`. A standalone open returns the owner
  and sampled version. The [read driver](../src/files/read_budget.rs)
  uses the walker's descriptor history directly. Each read begins at the
  current end of that history. An interrupted open leaves the original
  slots unchanged. The [open proof](../proof/files/response_open.rs) checks the
  fresh binding, the descriptor sample and the transfer or close of that
  owner. Reusing a slot number cannot establish ownership. The reader keeps
  the original Rust error for a failed probe or open, and the consumed
  stream for seeks and reads. Neither follows from the descriptor table.
- `File` makes one seek per measurement or rewind and preserves the kernel
  error. The installed measurement requests `SEEK_END(0)` and the rewind
  requests `SEEK_SET(0)`. They use the same owner as
  `take(measured + 1).read_to_end`. A positive request
  fits the remaining cap. A short positive read continues, `EINTR` can retry,
  and zero from a positive request ends collection. Success below the cap needs
  that EOF observation, even at the expected count.
  [Installed File](../src/files/regular_file.rs) · [Collection contract](../proof/files/response_take.rs) · [Pinned Unix seek](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/std/src/sys/fs/unix.rs#L1524-L1534) · [Pinned Take](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/alloc/src/io/util.rs#L235-L305)
- Pinned std maps failed vector reservation to `OutOfMemory` without errno,
  distinct from kernel `ENOMEM`. Rewind and collection errors retain the
  measurement. Failure can consume a prefix without transferring a buffer
  or spending budget. A terminal read error leaves the final offset unspecified.
  The helper releases its slot and a late close failure preserves the read error.
  The collector contract covers returning calls. Other threads and callbacks,
  including a custom allocator, preserve the live slot and stream position.
  Allocation can abort.
  [Read outcomes](design.md#regular-inputs) · [Error type](../src/files/read_error.rs) · [Reservation test](../src/files.rs)

With a representable image, stable consecutive bytes, zero on a positive request
only at EOF, a correct measurement, successful metadata checks, a rewind
that returns offset zero, successful allocation and finitely many `EINTR`
replies per open or read as the only transient failures, a fitting file
returns whole. An oversized file reports its length after one seek and no
read. Concurrent edits can keep the length and change the image.
[Read driver](../src/files/read_budget.rs)

The GNU fixture checks flags, observation order, interrupted and hard open
errors, release after a failed descriptor sample, the request cap, the EOF
probe, and interrupted and hard reads before and after a prefix.
[Native fixture](../verification/tests/response.py)

Read and staging operations return the original `io::Error`. The same
[OS code observation](../proof/platform/std_wait.rs) relates this value to the
failed call. A later close cannot replace the cause. A caller-supplied
payload need not be recoverable from the category or message.

The [diagnostic contract](../proof/response/response_diagnostic.rs) assumes
`io::Error::kind` reports that category and `io::Error::new` retains
the supplied typed payload with no outer OS code. A literal has the
corresponding message bytes and static or boxed representation.
[Compiled calls](../verification/tests/editor-unwind.py) check the
constructor type and both operands. [Read tests](../src/files.rs) and
[response tests](../src/response/tests.rs) exercise downcasts and payload
identity against [Rust Error](https://doc.rust-lang.org/std/io/struct.Error.html).

### Response files

Each include resolves and reads separately. File-relative fields use the lexical
parent, and a nonempty relative field still needing a base samples
[cwd](#working-directory-aliases) afresh.
Pinned Unix `Path::absolute` rejects an empty path with static `InvalidInput`
before sampling cwd. The frame adapter passes exact bytes and context to the
grammar. Each editor call receives only the typed word. The first argv edit
copies both surviving slices with `Vec::extend_from_slice` and moves the
new word between them. The proof uses the pinned vector extension and
byte cloning laws. Later edits replace owned words in place. `OsStr` and
`Path` preserve all Unix bytes.
[Response law](design.md#response-file-reuse) · [Walk](../src/response/walker.rs) · [Loader](../src/response/load.rs) · [Rust Cow](https://doc.rust-lang.org/std/borrow/enum.Cow.html) · [Unix OsStrExt](https://doc.rust-lang.org/std/os/unix/ffi/trait.OsStrExt.html)

Staging assumes the pinned slice iterator's `position` calls the predicate
on each original occurrence in order through the first refusal. The verifier
uses its consumed-prefix and result contract. The native harness checks call
counts and argument identity even when words are equal.
[Pinned slice iterator](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/core/src/slice/iter/macros.rs#L372-L388) · [Admission harness](../proof/response/response_storage.rs)

Store an encoded child on the descriptor table left by the encoder.
The [field loop](../src/response/include.rs) supplies the grammar's
`STAGED_NAME`. Verus represents this static C string through a method.
[Compiled calls](../verification/tests/editor-unwind.py) check the label
and both encoder captures in the Rust build. Custom
syntax, callbacks and destructors can change unrelated slots. Returning
`PreparedArgs` transfers changed argv and retained owners.

The shared adapter reborrows the original mutable callback for each typed
word. A replacement can transfer files the editor created or already owned.
These owners have distinct slots disjoint from earlier private stages.
Returning callbacks stay in the same task and descriptor table. Sound file
ownership and exclusive control of private slots preserve those bindings and
close-on-exec flags through the call. Opening its procfs
name gives a separate slot and may allow writes to the underlying bytes.
Child replay additionally requires stable file contents.

The response formatter writes the quoted path, when present, before
delegating to the original cause. A failed prefix suppresses that call.
It assumes standard borrowed error upcast, decimal display and formatter error
propagation.
[Traversal proof](../proof/response/response_walker.rs) · [Owner release and formatter cuts](../src/response/tests.rs) · [Rust Display](https://doc.rust-lang.org/std/fmt/trait.Display.html)

For the C-locale GNU grammar, callback words match the logical expansion
agreeing with observed reads, up to the reached prefix on stop or failure.
That expansion leaves unobserved includes literal. Agreement with libiberty
requires fewer than 2,000 attempts, counting each word beginning with `@`
before lookup. Bare `@`, missing files and repeated empty files all count.
The walker limits nesting and bytes read. It can stage and launch an
invocation that the vendor rejects at its attempt limit. Replay also requires
stable files at unchanged occurrences and procfs reopening of each retained
stage. Other grammars need their own correspondence.
[GNU expansion](../proof/response/gnu_expansion.rs) · [libiberty counter](https://codebrowser.dev/gcc/libiberty/argv.c.html#367) · [Native boundary case](../verification/tests/response.py)

### Working directory aliases

Use one absolute-byte cwd sample or its error. `current_dir` retires its
temporary descriptors and preserves live slots. Buffer growth, the libc
ancestor walk and intermediate calls sit within this boundary. Compare
followed device and inode for `.` and then the absolute mapped candidate.
A later use of the match needs stable bindings.
[Alias proof](../proof/files/public_files.rs) · [Matched, mismatched and missing aliases](../src/path_prefix_map.rs) · [Rust current_dir](https://doc.rust-lang.org/std/env/fn.current_dir.html)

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
[Metadata contract](../proof/platform/native_metadata.rs)

Linux retires a live slot even after a late close error. Retrying can close
a new owner's slot. A procfs spelling such as `/proc/self/fd/4` resolves in the
opening process and keeps no owner alive.

### Anonymous input failures

The [installed operations](../src/files/open.rs) make one attempt for
each `memfd_create(MFD_CLOEXEC)` or `F_DUPFD_CLOEXEC`. Both preserve
a returned errno, including `EINTR`. The name is the byte string before
the sole terminating NUL. A new memfd is empty and buffered with offset
zero. A duplicate takes the first available slot at or above the requested
minimum and shares the image, offset and open description. Conversion from
`OwnedFd` to `File` preserves the descriptor and its observations.

While the candidate is private, the [positioned-write contract](../proof/artifact/artifact_exact_write.rs)
records each request, reply and errno observation on that descriptor.
`FileExt::write_all_at` retries interruptions, advances by short writes and
preserves the shared cursor. Zero progress returns the standard `WriteZero`
message. The [staging driver](../src/files/staged.rs) derives the acknowledged
prefix and the failed suffix from the [write attempts](../proof/artifact/artifact_pwrite.rs)
on the [new file](../proof/files/response_stage.rs). It assumes exclusive access to
the new file's bytes until registration or retirement.

[Staging](../src/files/staged.rs) duplicates a low slot above stderr after
the write, then releases the original even if duplication failed. `reserve`
always retains the duplicate and returns the empty original writer. Earlier
bindings survive every step, including slots the editor claimed before
`stage_rewrite` resumed. Argument predicates run in order and encoding needs
every acceptance. [Retention law](design.md#retaining-an-input) ·
[Native writes](../verification/tests/response.py) · [Bindings and flags](../verification/tests/descriptor_effects.py)

### Retained owners and command hooks

Each prepared command owns its staged files. Its callback clears
close-on-exec in order until the first failure. A spawned child has its own
descriptor table. A failed raw `CommandExt::exec` leaves the command with
its caller and may have made a prefix inheritable. Drop that command before
starting another program. `Tool::exec` does this before reporting failure.
[Inheritance law](design.md#deriving-command-descriptor-inheritance) · [Hook](../src/files/inheritance.rs)

### Retiring a batch

A staged input has one File owner. Preparing a command transfers its ordered
owners into the callback. Drop closes each file once in order. The old
best-effort flag writes immediately before those closes are gone. Syscall
observers can see this change. The contract assumes exclusive control of
the slots and that close consumes a live descriptor even on a late error.
A live Linux slot fits a nonnegative C `int`. Closing a vacant slot reports
`EBADF` and does not change the table. The [batch proof](../proof/process/command_drop.rs)
derives the final table from those individual replies, including repeated
slot numbers.
An interposer that suppresses close can leave an inheritable file open and
falls outside this contract. A scratch lease uses a separate command-owned slot. Returning overlay failure releases the
command and its owners before the SIGPIPE guard and diagnostic attempt.
Supervision samples signal restoration and prepares the report before
command retirement. An optional launch diagnostic runs with the command
still live. A returning caller receives the report after retirement.
`Tool::exec` can accept a command built by another Tool.

Later caller-supplied capture destructors can observe that the staged slots
are already closed. Other owners can keep an open file description live after
its staged slot closes. The scratch directory retains its own
file. A command borrowing that lease gets one new descriptor from the
[same duplication operation](../src/files/open.rs) used in staging. The
[final callback](../src/process/linux/child_hook.rs) captures this File
directly. In the child it clears the duplicate's close-on-exec flag before
parent-death registration. In the parent the flag never changes. Dropping
this capture therefore has the same close history as a batch
of one. Both paths assume successful parent allocation and exclusive
control of the slots for the ordered close suffix.
[Pinned Vec destruction](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/alloc/src/vec/mod.rs#L4350-L4362) · [Command destruction](../proof/process/command_drop.rs)

Only a replacement transfers owners to the response walker. It appends
the supplied files before validation and retains them until the walk ends.
On failure or stop, syntax and editor drop before the retained files close
in order. Other files remain under the callback’s control.
Pinned std drops initialized command callbacks in order, then owned stdin,
stdout and stderr. These contracts require sound ownership and exclusive
control of close and reassignment for wrapper-owned slots.

## Artifact source offsets

The [storage driver](../src/artifact/storage.rs)
uses one positioned read for a whole-file snapshot and for any other owned
file interval. A mutable borrow covers this operation. It preserves the
recorded length, open description, bytes and seek position. Checking the
magic or reading an archive header uses a fixed-size destination.
Pinned `FileExt::read_exact_at` and
`write_all_at` use absolute offsets on the same descriptor. Positive
transfers advance, and interruption retries the same suffix at the same
offset. Unfinished zero progress yields unexpected EOF or
`WriteZero`. The raw reply law accounts for Rust's libc request cap and errno.
A failed owned read returns no buffer. The pinned borrowed read keeps its
acknowledged prefix on failure. Rust's public API leaves the failed
destination unspecified. A buffered write can change a prefix, and direct
I/O can damage the final attempted interval.
[Native read boundary](../src/artifact/positioned_file.rs) · [Read](../proof/artifact/elf_exact_read.rs) · [Write](../proof/artifact/artifact_exact_write.rs) · [Raw replies](../proof/artifact/transfers.rs) · [Rust FileExt](https://doc.rust-lang.org/std/os/unix/fs/trait.FileExt.html) · [Linux positioned I/O](https://man7.org/linux/man-pages/man2/pread.2.html) · [Linux write effects](https://man7.org/linux/man-pages/man2/write.2.html)

Progress for this call requires fitting request sizes, successful allocation
and flag checks with append clear, and returning syscalls that advance after
finite interruptions. A resize must fit a signed offset and succeed after
finite interruptions. Eventual return from the pinned `FileExt` operation
under these conditions is a dependency assumption.
[Failed-read prefix](../src/artifact.rs) · [Native ELF offsets and interruptions](../verification/tests/producer_effects.py) · [Staging retries and a short write before EFBIG](../verification/tests/response.py)

Each requested scan block extends the same pread trace on the borrowed
description selected with the sampled length. The erased proof keeps only
the positions dividing the trace into block requests. Successful block
bytes come from the admitted image. The first failed block retains its
partial destination and exact returned error. This uses the pinned std
contract that a terminal failed syscall preserves its errno and zero progress
before the block is full returns unexpected EOF.

ELF admission takes all fields from little-endian byte ranges of the sampled
image. The required header is 64 bytes at zero. An extended count reads
one row at `e_shoff` before requesting the complete section array.
The selected row gives the location of the name table. The request list
contains at most four ranges. They are independent even where the bytes
overlap. Each range must fit before allocation or transfer. An empty range
still needs a valid coordinate. It returns an empty slice without I/O.

A file supplies a fresh owned block for each nonempty request. If allocation
or a positioned transfer fails, retain the exact error and stop at that
request, including any partial read. Section rows and names stay live through
planning. The editor releases both blocks before editing the first payload.
The [wire law](../proof/artifact/elf_wire_tables.rs) specifies the ranges and version
callback independently of the [reader](../src/artifact/table_driver.rs).
The [admission proof](../proof/artifact/elf_wire_admission.rs) relates this prefix to
physical reads. The version predicate may consume local state. Its single
reply determines whether a recognized extension proceeds. The proof assumes
a stable image through callback and destructor effects and the error conversion in
the [ELF error constructors](../src/artifact/object_elf.rs).

| Boundary | Contract |
| --- | --- |
| `Vec::try_reserve_exact`, `Vec::resize` and mutable slice | Reservation supplies capacity, in-capacity resize keeps the allocation, and the initialized slice exposes that allocation. [Owned read](../src/artifact/owned_read.rs) · [Failure before I/O](../proof/artifact/elf_allocation.rs) |
| `Vec::as_slice` | A successful nonempty [window](../src/artifact/table_driver.rs) borrows the same allocation delivered by the positioned read. [Address and offset checks](../proof/artifact/object_elf.rs) |
| `slice::as_chunks::<64>` | A whole number of rows partitions the bytes in order at the same address, including an unaligned start. [Row partition](../src/artifact/table_driver.rs) · [Native address checks](../proof/artifact/object_elf.rs) |

The [row observer](../src/artifact/object_row.rs) borrows the suffix at the
name index up to its [first NUL](../src/bytes.rs). Kani distinguishes equal
names at different offsets. Native tests check the [wire constants](../src/artifact/object_layout.rs)
and [all numbering combinations](../src/tests.rs) against pinned `object`.
[Positioned I/O traces](../verification/tests/producer_effects.py) check the
first error, interrupted reads and allocation refusal, including overlaps.

A successful shrink keeps its prefix, growth zero-fills, and failed size
conversion or truncate keeps the old length. A successful resize can survive
later write failure.
[Rewrite law](design.md#artifact-file-mutation) · [Shared rewrite](../src/artifact/rewrite.rs)

ELF planning counts successful reservations separately for regions and ranges.
Both vectors only grow, and the first failure ends planning.

A thin archive visit assumes that successful reader calls return the same
sampled image in the requested range, including across callbacks. The
[expected sequence](../proof/archive/archive_thin_api.rs) specifies the header
reads, optional table load and external visits, each with its offset. The
reader and visitor each keep the state left by their last call, including
a break or error. A narrow address space can reject a table size before
reservation. A nonempty table uses one zero-filled allocation. Reservation
is fallible and preserves the vector contents. Rust's mutable vector slice
denotes the same allocation throughout the positioned read.

An inline name borrows the current header for the callback. Header addresses
may be reused between calls. A table name borrows at the specified displacement
in the original table allocation. Verus checks the header offset, name bytes
and table displacement. [Kani](../proof/archive/archive_fields.rs) checks the actual
Rust slice addresses. [Native comparisons](../src/archive/object_cases.rs)
use the pinned reader on common GNU inputs. The thin magic determines the
variant throughout the walk.

Normalization admits each header window before reading it. The
[reservation contract](../proof/archive/archive_metadata.rs) models a request for
one additional offset, unchanged vector contents, capacity on success and
the original cause on failure. Scanning and reservations finish before
writing. A write failure stops later writes and preserves completed fields.
[ELF law](design.md#elf-sections) · [Archive law](design.md#archives) · [Archive borrowing](../src/archive/index.rs) · [Normalization proof](../src/artifact/metadata.rs) · [GNU reference cases](https://github.com/gimli-rs/object/blob/b94077c46c165929c399471056105e21d18698cf/src/read/archive.rs#L477-L496)

## Scratch directory contents

A successful binding check admits one preparation under a borrow of the locked
directory. It admits opening a single stream through that handle, inspecting
the marker before the first entry, and returning after retiring the stream
even when the marker check or traversal fails. A failed stream open owns no
stream and changes no directory contents. The caller can observe the ordered
mutations made before a later failure.

`acquire` validates the directory spelling and marker name before mutation.
The same anchored path is used for nonrecursive mkdir with requested mode
`0700` and for open with `O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC`. A NUL in an
ancestor rejected by std's path conversion yields its original
`InvalidInput` without a syscall. Terminal native errors preserve the
Linux errno. Rustix retries open on `EINTR` with identical arguments.
Successful open supplies the fresh owner from Linux. Acquisition samples
that descriptor before and after a blocking exclusive flock. Both samples
must identify a directory owned by the effective UID with mode `0700`.
The post-lock no-follow lookup checks the same anchored spelling. A
missing or changed binding retires the candidate before retry. Any other
lookup error is returned as observed.

The [acquisition law](../src/scratch/acquire.rs) records the actor at each
retry. Consecutive observations delimit an entire attempt, including an
open miss and any close after a changed binding. Progress assumes finitely
many such losses on this path and returning blocking calls.
The [listing contract](../proof/scratch/scratch_acquire.rs) supplies a live
`ReadDir` at the lease's procfs path, a no-follow marker sample and
retirement of the stream. Relating those observations to the installed
open, inspection and last drop remains open.

The [Kani harness](../proof/scratch/native_scratch_open.rs) supplies symbolic
replies at libc `mkdir`, Rustix `openat` and libc `flock`. It checks
request operands, descriptor transfer and errno with at most one open
interruption. GNU std metadata may use `statx` or fall back to a libc
status call. Native tests exercise both samples and distinguish a
rebound symlink from the held description.
[Scratch lease law](design.md#scratch-leases)
[Acquisition](../src/scratch/acquire.rs) · [Adapter model](../proof/scratch/scratch_acquire.rs)
· [Linux open](https://man7.org/linux/man-pages/man2/open.2.html)
· [Linux flock](https://man7.org/linux/man-pages/man2/flock.2.html)

`release` reopens `.` on the same directory with an independent lock identity.
It retires the original slot even when reopening fails. The [release
law](../src/scratch/cleanup.rs) follows the actual open, close, lock,
metadata and removal observations through retirement of the reopened
slot. Both explicit release and drop use this law.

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
Direct output and response reading carry the installed `File` from open
to retirement. The checked open and close calls extend one descriptor timeline.
A direct-output rejection before artifact admission retires any opened file
before dropping the original unused editor. Its destructor can then reuse
that descriptor number or change the path. Artifact rejection after opening
discards the editor while the file is still borrowed.
[Installed file operations](../src/files/open.rs)
· [File drop contract](../proof/platform/native_dirstream_close.rs)
· [Linux close](https://man7.org/linux/man-pages/man2/close.2.html)

A [scratch metadata observation](../src/scratch/cursor.rs) records the
subject and the metadata fields or errno from one standard-library call.
`File::metadata` samples the open description even after pathname rebinding.
`Path::symlink_metadata` samples the final entry without following a symlink.
For these NUL-free Linux paths and live descriptors we assume an error has
an errno. Internal `statx` probes and fallbacks belong to the one returned
sample. [Recording](../proof/platform/native_path_status.rs) appends that reply and
preserves the caller's namespace, slots and native operation history.

[Identity](../src/file_identity.rs), owner, mode, link count and length
come from the same `Metadata`. Across a blocking lock, sample again.
The stream uses `DirEntry::file_type` to choose removal. It does not
make a separate `DirEntry::metadata` request.
[Path metadata](https://doc.rust-lang.org/std/fs/fn.symlink_metadata.html)
[Pinned Unix descriptor metadata](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/std/src/sys/fs/unix.rs#L1245-L1261)

### Directory streams during recursive removal

[Readable](../src/scratch/prepare.rs) states the completeness assumption
on the observed iterator replies. Every entry advances a finite stream
and names a current child. A marker advances the stream without a change.
For any other entry, its reported type agrees with the binding, and the
remaining stream must be readable after successful confined removal.
EOF allows only the marker to remain. Linux cursors can omit or repeat
names during mutation, so this condition depends on the filesystem.
[GNU libc directory iteration](https://sourceware.org/glibc/manual/2.42/html_node/Reading_002fClosing-Directory.html)
· [Linux NTFS3 cursor repair](https://github.com/torvalds/linux/commit/dffc7f2f177b7f1ca52067dc23d0304d7a25d45c)

[Acquisition](../src/scratch/acquire.rs) calls `read_dir` through the
[descriptor path](../src/scratch/cursor.rs). The [marker contract](../proof/scratch/scratch_acquire.rs)
assumes a no-follow metadata reply at the computed path and a consistent
namespace for that stream and the held directory. Verus checks the path
and distinguishes absence from other errors. The metadata operation,
enumeration guarantees and final stream retirement remain external.

The [native cursor calls](../src/scratch/cursor.rs) carry the opened path
and selected name to removal. The cursor and each live entry retain the
descriptor. The last owner retires it. The installed clear operation
consumes the selected entry. A type-read failure leaves the
entry untouched. The pinned type read uses the entry's saved type or a
no-follow status lookup. GNU uses the live stream and name for that lookup.
Musl uses the stored procfd spelling and name. A directory selects recursive
removal and every other type selects unlink of the same name. The result
keeps the returned error and any partial subtree removal. These contracts
assume stable bindings and disjoint subtrees. A failed unlink can leave
the selected name present or absent. The external create-new operation can
change only the marker binding. It releases the file and returns metadata
or the first error. The driver checks the metadata before accepting.
[Preparation driver](../src/scratch/prepare.rs) · [Installed clear](../src/scratch/cursor.rs)
· [Pinned entry implementation](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/std/src/sys/fs/unix.rs#L1009-L1101)
[Rust ReadDir](https://doc.rust-lang.org/std/fs/struct.ReadDir.html)
[Rust DirEntry](https://doc.rust-lang.org/std/fs/struct.DirEntry.html)

Scratch release checks that the path names the same directory object as
the reopened lock. One standard-library call includes the second no-follow
sample that starts removal. Failure of the lease's check is unexamined, or
detached if the name is absent. Failure of the removal sample returns the
same errno as a removal failure, with the namespace untouched.

Success leaves the root absent. A later failure can leave partial pruning.
The raw bindings outside the reached tree and the caller's descriptors
stay intact. The standard library owns recursion and transient descriptors.
Returning confinement assumes stable bindings, disjoint subtrees and a
cooperating exclusive holder. Skipped children can prevent the final
rmdir. Hard-link metadata and mount aliases are outside this result.
Acquisition progress also needs working procfs, lock service and finitely
many lost-binding retries. [Tree contracts](../proof/scratch/scratch_tree.rs)
· [Native release cases](../verification/tests/process_lifecycle.py)
· [Pinned std removal](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/std/src/sys/fs/unix.rs#L2416-L2494)
[Rust remove_dir_all](https://doc.rust-lang.org/std/fs/fn.remove_dir_all.html)

Unlink preserves errno and open descriptors. Success removes exactly the
resolved final name. Under stable bindings a failure preserves the namespace,
and an absent-name reply establishes absence at the selected coordinate.
`remove_file` rejects embedded NUL before libc. Native cases distinguish
rebinding, symlink removal without target removal, and the order and
error propagation of lookup, unlink and close after direct-edit failure.
[Unlink contracts](../proof/platform/native_unlink.rs) · [Native scratch tests](../src/scratch.rs)
· [Producer trace](../verification/tests/producer_effects.py)
· [Linux unlink](https://man7.org/linux/man-pages/man2/unlink.2.html)

## Publication

### Unix path coordinates

Scratch anchoring, publication reservation and file-relative response loading
use one [standard-library call](../src/unix_path.rs). It keeps Unix bytes,
`..`, trailing separators and exactly two initial slashes, skipping
redundant separators and `.`. Empty input yields the standard static
`InvalidInput` message `cannot make an empty path absolute`, with no errno
or custom cause. Rooted input only normalizes its spelling. On a
relative call the contract records the one `current_dir` result from the
calling task. Its terminal errno is returned unchanged and internal libc
retries and temporary descriptors preserve the caller's live bindings at
return. [Scratch](../src/scratch/acquire.rs) uses the returned `PathBuf`.
[Reservation](../src/output/reservation.rs) and response loading take
its bytes. Each operation has its own sequence of zero or one cwd replies.
The alias lookup separately appends one current-directory capture only
after successful configuration decoding. The [response resolver](../src/unix_path.rs) returns the absolute
bytes or the original std error. The [walker proof](../proof/response/response_walker.rs)
records the sample and projects the original error's observations to the
namespace's error type.
Nested response paths rebase on their containing file's lexical directory.

Basename and parent use the original bytes. Basename requires a final ordinary
component after lexical trimming. Parent removes the last significant component
(possibly `..`) and preserves the root. The [standard-library contracts](../proof/platform/std_path.rs)
connect shared [borrowed path operations](../src/unix_path.rs) to the
[lexical coordinates](../proof/platform/path_coordinates.rs). Store paths
compare two Unix `Path::iter` streams. A root gives one slash component and
a leading relative `.` gives one dot component. Interior dots and redundant
separators are skipped and `..` stays literal. The prefix comparison leaves
the remaining components of the original iterator. A failed prefix or hash
check stops without reading later components. These calls perform no
filesystem lookup.
· [Pinned Unix resolution](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/std/src/sys/path/unix.rs#L20-L58)
· [Pinned current_dir](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/std/src/sys/paths/unix.rs#L22-L46)
· [Rust Path](https://doc.rust-lang.org/std/path/struct.Path.html#method.parent)
· [Pinned component iteration](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/std/src/path.rs#L899-L972)

### Staged output

Preflight rejects a trailing slash or final `.` or `..` before creating
the private sibling directory in mode `0700`. Tempfile attempts at most
65,536 nonrecursive creates with the supplied prefix and six ASCII
alphanumeric bytes. Only collision or address-in-use permits retry. Other
errors retain the attempted name and underlying error. Success creates one
cleanup owner. Drop attempts recursive removal and discards its error. A
returning close attempts removal once and disarms drop even on failure.
Its error keeps the original kind and adds the attempted path. Its outer
I/O error has no raw OS code. [Reservation](../src/output/reservation.rs)
· [Tempfile boundary](../src/output/directory.rs)

Reservation failure skips the builder. Otherwise `output::publish` calls it
once with a Unix `Path` borrowing the staged bytes. The builder may change
files and descriptors even on failure. On return each file captured by the
command must still occupy its slot above stderr and refer to the same open
description. Editing requires a zero exit from the producer and successful
restoration of the caller's signals by the wrapper. On refusal the original
report survives directory cleanup and the unused editor drops after that
attempt.
An admitted publication retires any unused editor before cleanup.
[Producer and cleanup](../proof/output/public_publication.rs)

For a create-only reservation, a regular file at the final lookup yields
`DestinationExists` before rename. The subsequent no-replace rename is
atomic. Replacement permits a binding race between final lookup and rename.
[Publication law](design.md#deriving-staged-publication)

The publisher admits the staged file, calls the editor, syncs the file and
rechecks the staged name against its opened identity before opening the
destination parent. The final lookup, rename and directory sync use that
parent descriptor. Rustix preserves ordered pathname bytes, live descriptor
operands and errno. Open owns a fresh slot and retries only `EINTR` with the
same arguments. `File::from(OwnedFd)` preserves that slot and its open
description. The standard library's Linux `File::sync_all` calls libc
`fsync` on the borrowed file's descriptor and retries the same request on
`EINTR`. Neither the result nor an interruption changes the descriptor
table. The actor lends the same erased history and slot timeline to open,
status, sync, namespace changes and retirement. Rustix `fstat` samples the open description
at the borrowed `File`'s live slot. `statat` samples a pathname binding
relative to the held directory or the working directory, with the caller's
follow mode. An embedded NUL returns `EINVAL` before a syscall. Both status
calls preserve every live slot and report their original errno. The raw
Rustix status has private ABI padding. Its public fields supply the one
runtime `Entry`. The proof uses an erased view of the needed status fields.
The [Kani status fixtures](../proof/files/native_direct.rs) check the `Entry`
projection. Staged identity compares descriptor and pathname samples.
[Artifact admission](../src/artifact/admission.rs) reads `F_GETFL` on the same borrowed open description.
It rejects `O_APPEND` and preserves the original errno if the flag sample
fails. The shared check records the exact Linux reply on the owner history.
[Artifact descriptor boundary](../src/artifact/positioned_file.rs)
A successful open admits the staged path and both destination slices for
the kernel. A reached final lookup or rename issues one exact syscall.
`PublicationUnknown` means the rename syscall reported failure. The
filesystem contract determines its possible namespace effects. Rustix
uses `renameat` or `renameat2(RENAME_NOREPLACE)`. Direct cleanup uses
`unlinkat`. At the raw boundary, a byte operand with NUL returns `EINVAL`
before a syscall. These operations preserve every descriptor slot.
[Publisher](../src/output/publication.rs)
· [Installed file operations](../src/files/open.rs)
· [Installed status](../src/file_identity.rs)
· [Editor and native operations](../proof/output/native_publication_io.rs)
· [Publication and its possible effects](../proof/output/publication_commit.rs)
· [Rust `File::sync_all`](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/std/src/fs.rs#L774-L776) · [Unix sync](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/std/src/sys/fs/unix.rs#L1264-L1276)

On return, retire the acquired parent before the staged file. The native
proof reads this suffix from the close calls for those same owners. If
initial inspection rejects the staged file, retire it before dropping the
unused editor. Unwinding releases the lexical owners under Rust Drop and
the pinned TempDir contract. On return the cleanup observation follows
those releases on the same history and preserves the live descriptor
table. It resolves the private directory again without following the
final symlink and can leave a partial tree. The namespace law assumes
stable coordinates during removal. `NoOwner` versus
`Attempted` distinguishes preflight and final-lookup `InvalidDestination`.
Keep the parent and staged entry bound to their intended objects. Durability
assumes a preexisting durable parent and storage that honors successful
syncs. Writers must report their own errors, which a later open and sync can
miss. Later writers can replace the result.
[Descriptor retirement](../proof/output/publication_commit.rs)
· [Cleanup report](../proof/output/public_publication.rs)

The native fixture distinguishes candidate spelling, mode, retries,
cleanup, syscall order and operands, interrupted syncs and failed edits,
renames, closes and syncs. [Producer effects](../verification/tests/producer_effects.py)

### Direct edits

Failed preflight prevents launch. Only a zero wait word with successful
restoration permits editing. The version samples compare device, inode,
size, modification time and change time. A failed mode check or snapshot in
`rewrite_text` keeps its original error. The unused callback is destroyed
while the file is borrowed, before the cleanup lookup. The [byte proof](../proof/files/public_producer_direct.rs)
records the wrapper’s byte observations before that destructor’s effects.
The matched name
must remain stable until unlink. Failed unlink leaves its effect uncertain.
Direct success promises no sync. [Direct editing law](design.md#direct-editing)
· [Process entry](../src/process.rs) · [Direct editor](../src/files/edit.rs)

### Editor panic and owned resources

After rejected artifact admission, the editor's captured resources are
destroyed before the wrapper releases its open file. Artifact editing and
generated byte rewriting share that decision and get the original capture.
On return the environment supplies the capture's effects on the same
actor. Effects on unrelated descriptors and paths are permitted. The
borrowed open description remains installed throughout. The installed
artifact editor and its proof construct the same mutable file argument and
consume it with one call. A callback can replace that argument.
[Admission](../src/artifact/admission.rs) · [Argument](../src/artifact/storage.rs)
· [Native cut](../proof/output/native_publication_io.rs)

With unwinding and returning destructors, a panic releases the output
descriptor before staged cleanup. Direct editing skips lookup and unlink.
Staged editing attempts private-directory removal without rename. Earlier
writes can survive and abort can leave the stage. [Unwind fixture](../verification/tests/editor-unwind.py)

## Process effects

### Startup

The [static shim contract](../proof/process/musl_startup.rs) assumes a nonprivileged
image, equal real and effective UIDs and GIDs, and `AT_SECURE=0`. The
loader and runtime supply relocations, TLS, a valid entry stack and live
argument and environment storage. They preserve the argument bytes, the
initial active environment pointer and its ordered rows including
duplicates, working directory and signal mask. The packaged Rust build
uses the default broken-pipe option. Its in-place command path therefore
attempts to set `SIGPIPE` to default before the registered restoration
callback.

The runtime calls the capture hook once before filling standard slots or
ignoring `SIGPIPE`. It then may fill missing slots without close-on-exec,
ignores `SIGPIPE`, and passes the same argument count and vector address to
the entry point. Successful initialization, including CPU feature setup,
preserves the capture and other inherited state. Each save replaces one
initially zero byte with a relaxed atomic store. The packaged command's
relaxed load reads its startup store on the same thread after successful
executable lookup, assuming no intervening save. Other library calls sample
one byte permitted by atomic coherence. A later save, including from argument
conversion, leaves that command's sample intact.
[Capture contract](../proof/process/native_invocation.rs) · [Installed store and load](../src/process/invocation.rs)
· [Linked image check](../verification/tests/linked-startup.rs)

The capture retries interrupted probes of slots 0, 1 and 2 and the signal
disposition. Other descriptor errors count as closed slots. A failed signal
probe leaves the ignored bit clear. Exact preservation depends on accurate
probes. The adapter uses the returned flags, the handler on successful
`sigaction`, and the immediate thread errno on failure. On LP64, GNU's
pointer-sized variadic argument and musl's unsigned long carry the same
descriptor bits. Libc passes through the signed `fcntl` success value or
returns `-1` with its errno. Compile checks bind the ABI constants to
`libc`. [ABI contract](../proof/platform/native_fcntl.rs) [Native startup fixture](../verification/tests/startup_hooks.py)

The [registered closure](../src/process/caller_hook.rs) and the
[dispatch proof](../proof/process/native_parent.rs) use the same restoration
function. At callback entry the model assumes a running task with a
valid disposition and no outstanding obligation to read errno. A stale
physical errno is permitted. The closure establishes a possible call
history for its reply. Identifying that history with the actual task at
std dispatch remains an [open connection](verification.md#open-connections).

The launcher samples one `ArgsOs` cursor. Rust std copies the initialized
argument vector in order up to `argc` or the first null pointer. The
[capture proof](../src/process/arguments.rs) uses the standard iterator
law to exhaust the finite cursor and preserve every Unix word, including
an empty argument zero. Its constructor contract connects the cursor's
initial words with the [first-NUL byte spans](../proof/process/native_arguments.rs)
at initialized addresses. Both entry proofs consume those same bytes.
[Pinned Unix argument source](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/std/src/sys/args/unix.rs#L21-L62)

Standalone [entry](design.md#entry-and-transfer) uses a complete
`/proc/self/exe` target or its errno. The [entry driver](../src/process/entry.rs)
reads that link directly in the standalone arm. Launcher mode uses the
[operand partition](../src/process/command_words.rs) and skips the
lookup even on an invalid operand. The
[std contract](../proof/process/startup_path.rs) relates its actual reply to the
observed read-link calls, including growth after a full buffer. It assumes
successful allocation and a target stable during the query. An accepted
tool needs an absolute, NUL-free path with a filename.
The [exec hook law](design.md#deriving-command-descriptor-inheritance)
retains earlier slot changes after failure. Secure startup, privileged exec
and runtime initialization failure have distinct effects.
[Pinned Unix lookup source](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/std/src/sys/fs/unix.rs#L1907-L1931) · [Linux executable path](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/std/src/sys/paths/unix.rs#L267-L283)

Normal shutdown passes the chosen byte to `exit_group`. The reaper gets the
wait word `byte << 8`. Rust stdout cleanup and the
Rust and musl exit claims precede musl's exit handlers, finalizers and stdio.
A blocked or aborted phase can leave an observable prefix. A normal exit
receipt requires returning cleanup, kernel acceptance and no competing
termination. [Shutdown contract](../proof/process/static_exit.rs)
[Linked exit path](../verification/tests/linked-startup.rs)

### Library entry

The [entry law](design.md#entry-and-transfer) selects the original Unix
words, standalone lookup or admitted launcher path, and exit result. The
callback starts with an empty input owner. A launcher path first supplies the
diagnostic name after admission. The adapter needs byte-preserving `OsStr`
and `OsString` conversions, the standard pathname components, and the
lookup and stderr contracts. The compiler and loader expand the selected
macro arm, retain its initializer and run it as required by the
[startup contract](#startup). [Entry refinement](../proof/process/library_entry.rs)
[Entry driver](../src/process/entry.rs) [Path coordinates](../proof/platform/path_coordinates.rs)
[Launcher fixture](../verification/tests/launcher-entry.rs)
[Standalone fixture](../verification/tests/startup_hooks.py)

### Unix command words

The requested vendor path identifies the tool. The stored program is what
`Command::get_program` reports after Unix byte conversion. A word containing
NUL is stored as `<string-with-nul>` and makes rejection sticky, including
when a later `arg0` replaces the invalid word. An empty word or a literal
`<string-with-nul>` is accepted. The argv view consists of argument zero
followed by every appended word in order. Std owns its backing strings and
the final null pointer through the exec call.

The [shared driver](../src/process/command_words.rs) builds one std command
under the [Unix Command contract](../proof/platform/std_command.rs). It applies the
caller-state hook before the staged-input hook and appends each argument to
that command. The transfer models use its argv view and separate evidence
for the inherited or overridden environment. The [std implementation](https://github.com/rust-lang/rust/blob/1.99.1/library/std/src/sys/process/unix/common.rs)
supplies the conversion and storage facts. [Native command tests](../src/process/invocation.rs)
distinguish empty, literal and rejected words.

### Supervised command admission

A single-threaded supervisor controls child reaping, the parent descriptor
table, and the dispositions and receipt of HUP, INT, QUIT, USR1, USR2, TERM,
CHLD, CONT, TSTP, TTIN and TTOU. It must account for siblings. Even a
rejected launch can discard a pending sibling notification. A sibling
exiting under the temporary waitable disposition can need reaping after
automatic reaping resumes. Failed default `SIGCHLD` setup attempts mask
rollback. [Setup driver](../src/process/signals.rs)

- **Group.** Request read-only `/dev/tty` with `O_NOCTTY` through the
  [checked OpenOptions calls](../src/process/group.rs). The [dependency contract](../proof/platform/std_terminal.rs)
  preserves the actual returned owner. Std retries finitely many `EINTR`
  replies, requests atomic close-on-exec, and on musl issues a redundant
  flag write whose result does not change the open outcome. The same
  descriptor history records libc's current-group result, the owning Rustix
  query, and the close before any fallback probe. The close also occurs
  when the current group is nonpositive.
  A controlling terminal and positive local group permit sharing if that
  group is foreground or a stream reports a positive group. After closing
  the terminal, use libc's raw foreground-group probe on slots 2, 0, 1.
  A vacant slot reports `EBADF` without constructing a borrowed descriptor.
  The raw query can update libc's thread-local errno. Selection uses only
  its return value.
  The [proof](../proof/process/native_group.rs) keeps the actual open result and
  the descriptor tables around open and close. It reads the intervening
  queries and the fallback prefix from the existing history. The executable
  stores no trace. Connecting the three [compiled queries](../verification/tests/editor-unwind.py)
  to the replies of this invocation remains an external assumption.
  When fallback finds no positive group, the child leads its own group.
  The [checked setter](../src/process/group.rs) records the selected group
  and preserves the command words. Rust applies `setpgid(0, group)`
  before the supervisor hook. Failure leaves the child's group unchanged and stops
  launch. Later hooks or the vendor can change membership. [Group contract](../proof/process/native_group.rs)
- **Standard slots.** Probe in order with `F_GETFD`. On `EBADF`, open
  `/` with `O_PATH | O_CLOEXEC`. Another probe error stops before open.
  Exclusive table access gives the lowest vacant slot. An unexpected slot
  is rejected and dropped. Retain placeholders through spawn and drop them
  in reverse order on every ordinary return, including reservation failure.
  Libc preserves errno, Rustix transfers the fresh owner, and `OwnedFd`
  drop retires the slot after a late close error. Checked Rust builds may
  probe it first. The guard uses the actual probe reply and Rustix owner.
  Verification records those observations on the descriptor timeline and
  retains the failing slot or the states immediately before and after
  spawn. The [compiler check](../verification/tests/editor-unwind.py)
  checks the command operand, unchanged reply and release of an owned
  placeholder. The shared guard invokes `Command::spawn` on the stored
  std command. The [std contract](../proof/platform/std_child.rs) associates
  that invocation with its exact reply, also on errors before fork, and
  preserves command words, registrations and group. This is a ghost
  observation. The [descriptor actor](../proof/process/native_pipes.rs) supplies
  the private operations of that call under an external contract.
  [Shared guard](../src/process/stdio.rs) [Guard contract](../proof/process/native_stdio_guard.rs)
- **Child setup.** The installed `pre_exec` call appends the supplied callable
  and preserves the earlier registrations, command words and requested group.
  Successful `Command::spawn` binds the requested group and ordered
  registrations to the returned `Child`. The ordinary Linux contract also
  binds the same birth and private channel to that owner, including when the
  child exits before dispatch. The birth distinguishes processes that reuse
  a PID. Taking the stdin writer preserves that identity.
  Rust validates words, prepares stream
  owners in standard descriptor order and keeps their identities and
  cleanup in the parent fork receipt. The descriptor's observed flag
  determines whether it survives exec. If musl falls back to plain duplication,
  a successful duplicate can retain a clear close-on-exec flag when the
  flag-setting call fails.
  [Duplicate receipt](../proof/process/native_pipes.rs)
  Rust's private channel projects the
  descriptor history from prepared streams to return. The parent fork
  event includes any paired child observation as retrospective evidence.
  The child branch carries no copy of that evidence. The fork event
  identifies the newborn’s descriptor table even when libc performed
  intervening mask or socket fallback calls. On success the parent retires the
  returned stdin writer if present and retains the returned stdout and
  stderr endpoints for supervision. The [stdio handoff](../src/process/stdio.rs)
  checks which fields are used and takes the stdin owner. The contract
  associates those fields with the fork receipt and the drop with actual
  descriptor retirement. The paired child and parent observations agree on
  the birth and both channel endpoints. The endpoints must be distinct
  live slots above stderr. On the child branch the first preparation
  snapshot has the fork table with the channel reader removed. The
  returning prefix remaps streams in order, then applies credentials, cwd
  and group. Each `dup2` retries `EINTR` for the same pair. Any other
  remapping failure stops the prefix. During [credential setup](../proof/process/command_setup.rs)
  std tolerates `EPERM` when clearing supplementary groups. The first
  fatal step and its errno determine which logs may have changed.
  The [move law](../proof/process/native_pipes.rs)
  uses the actual source, target and result of each attempt. It derives
  the inherited and redirected bindings and preservation of high slots
  from that snapshot through preparation, including preservation of the
  high slots on error. The reader is already gone. Cleanup after a failure
  can retire temporary stream sources before the packet write.
  The [hook frame](../proof/process/launch_channel.rs) relates the table at first
  dispatch to this prepared table and preserves the private writer.
  Dispatch visits each registration in order, including repeats, and
  stops on the first error.
  [Pinned std registration](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/std/src/sys/process/unix/common.rs#L318-L324) · [Fork selection](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/std/src/sys/process/unix/unix.rs#L456-L475) · [Pinned dispatch](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/std/src/sys/process/unix/unix.rs#L388-L390) · [Preparation receipt](../proof/process/child_setup.rs) · [Ordered hooks](../proof/process/supervised_command.rs)
- **Supervisor dispatch.** The checked registration binds the supervisor's
  optional private File, saved setup and checked body to the same callable.
  The [fork record](../proof/process/native_pipes.rs) assigns an action to each
  caller, restoration or file pass. It records the saved setup separately.
  The file pass and signal adapter must see the fork child's state after
  earlier callbacks return. The copied mask and disposition are
  restoration targets. Registration and spawn evidence identify the callable
  and leave the live dispatch observation as a separate premise.
  [Installed closure](../src/process/linux/child_hook.rs) · [Registration contract](../proof/platform/std_command.rs)
- **Parent death.** The [installed child hook](../src/process/linux/child_hook.rs)
  requests `SIGKILL` on death of the creating thread and preserves the
  original registration errno. `getppid` samples the namespace-visible parent
  after the request. Zero means absent or invisible, and PID 1 is valid.
  A mismatch calls `_exit(127)` without returning. A match restores the
  saved disposition, then the mask. The hook reports the first restoration
  error. Linux clears the setting on fork and on some credential changes.
  Kernels without the synchronization fix can miss a death during registration
  and still return the saved PID. The hook's law covers the observed request and PID
  under ordinary Linux syscall returns.
  [Rustix](https://docs.rs/rustix/1.1.6/src/rustix/process/prctl.rs.html#66-69)
  · [Parent-death signal](https://man7.org/linux/man-pages/man2/PR_SET_PDEATHSIG.2const.html)
  · [Linux race fix](https://github.com/torvalds/linux/commit/634cdfd6b394cf4a5bfaeacf3b325998c752df45)

The private channel assumes isolated endpoints and truthful successful reads.
Rust owns the error packet, endpoint closure and any wait preceding a launch
error. A returning child error attempt reports a big-endian errno with the
`NOEX` footer on the existing writer, using `EINVAL` for a hook error
without an errno. An intact packet and successful wait give a launch error.
A terminal wait establishes termination. A traced stop can satisfy Rust's
wait test. EOF permits supervision even when the child exited before exec.
If the hook's exit determines termination, any reported status preserves
`127 << 8` and the success callback stays withheld. A retained writer may
delay EOF. A hard receive or wait failure or a malformed packet can panic
without producing a report. The [preparation proof](../proof/process/launch_channel.rs)
assumes that the observed child path and the native setup logs describe
the same attempt. It checks the final failed operation against the
command at fork. Given std's packet format and isolated delivery, the
same errno must reach the parent after a successful send and wait. A
failed write can abort the child and leave the parent with EOF. Independent
child death can also leave only parent EOF.
[Spawn boundary](../proof/platform/std_child.rs) · [Channel law](../proof/process/launch_channel.rs) · [Reader close, error packet and parent read](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/std/src/sys/process/unix/unix.rs#L93-L159)
[Wait encodings](https://man7.org/linux/man-pages/man2/waitpid.2.html)

The fork event's position in the parent's history supplies its generation.
Taking the returned `Child`'s stdin writer preserves that identity and both
channel endpoints. Later forks can reuse the numeric PID or slot numbers.
[Parent handoff](../src/process/stdio.rs)

The channel contract assumes the caller's `Command` has pidfd creation disabled.
A nightly Rust caller can enable it on the same `Command` type accepted by
`process::run_command`. Pinned std then performs a separate descriptor exchange
before the byte read, may reap a rejected launch through the pidfd and can
own the received descriptor until `Child` drops. The wrapper accepts either
setting, retains the std `Child` during supervision, and waits using its
numeric PID.
[Pinned Unix spawn](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/std/src/sys/process/unix/unix.rs#L55-L159)

The setup law assumes no explicit supplementary groups, chroot or new
session requested through nightly `CommandExt`. The installed wrapper passes
the caller's `Command` to std, which can perform those additional effects.
[Pinned Unix child preparation](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/std/src/sys/process/unix/unix.rs#L283-L386)

Native checks cover closed slots, placeholder failures, descriptor disposal,
output pipes, allocation and fork failures, interrupted receipt and wait,
packet bytes, endpoint closure and fork-time masks. The [preparation
fixture](../verification/tests/credential_setup.py) injects remapping,
credential, directory and group errors on GNU and musl. It matches the
child's failed operation to the writer, reader, wait and public result.
Failing the write after a group error checks that the parent receives EOF,
closes its reader and supervises the child that aborted. The redirected-stream check
matches the child's first two moves to the parent's pipe writers before
the supervisor hook. The stdin trace joins the fork PID and channel EOF to
stdin writer closure before the first wait, and checks the same PID across
an interrupted wait and retry. Injecting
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
Supervisor setup and a job-control stop both request an empty default
action and collect the previous action. They restore that receipt with no
output buffer. The stop and exit paths build the same singleton mask. Exit
checks admission of the signal number and discards the mask syscall's status.
[Shared signal drivers](../src/process/signals.rs) [Linux adapter](../src/process/linux.rs)
[Mask contract](../proof/platform/raw_signals.rs) [Action contract](../proof/platform/raw_sigaction.rs)

The [signal model](../proof/process/native_signals.rs) uses the calling thread's
ordered kernel observations for the request, status and pending sample.
It retains the state at the call boundaries and the userspace operands.
Two distinct operands can give the same filtered kernel mask. The mask
just before restoration can also differ from the one just before the
final mask call, due to musl's private unblock. The
[hook ABI](../proof/platform/linux_hook_abi.rs) assumes constructing an OS error
from a Linux errno preserves that code. The [Kani signal harness](../proof/platform/abi/signal_restore.rs)
checks this on the compiled helpers for every error from 1 through 4095.

Libc encloses each returning parent birth in a raw mask save and restore.
GNU has one scope. Musl adds an outer scope blocking its application set.
Successful saves preserve an entry `SIGCHLD` block throughout birth or
rejection. A failed restore can leave extra signals blocked. A final mask
sample describes only its own instant. Native tests check scope order,
exact saved-mask reuse, birth flags, mask width and
failures of application setup and restoration on both libc variants.
The returning contracts supply other replies and pending samples.
[Fork contract](../proof/platform/fork_mask.rs) [Returning calls](../proof/process/native_signals.rs)
[Lifecycle fixture](../verification/tests/process_lifecycle.py)

### Wait and delivery effects

[Supervision](../src/process/supervision.rs) uses the fork receipt to own one
child until a terminal wait or loss of authority. PID reuse cannot renew that
authority. The parent closes an implicit stdin writer. Implicit stdout or
stderr pipes cause `InvalidInput` before direct-child cleanup. The [child
adapter](../proof/process/native_child.rs) requires Linux catchable stop events and
exact `ECHILD` and `ESRCH` classification.

| Effect | Native contract and evidence |
| --- | --- |
| [Wait](../proof/process/native_wait.rs) | Rustix's pinned Linux backend retains the positive child ID in `Pid::from_child`. `waitpid(Some(pid), flags)` waits on that child without a resource-usage buffer. The [checked wait driver](../src/process/waiting.rs) passes the selected flags and interruption policy. Success returns the full status word, a zero poll returns no status, and `io::Error` retains the errno. The [Rustix contract](../proof/platform/std_wait.rs) supplies a reply per attempt with the same operands. If `retry_on_intr` returns, every earlier reply is `EINTR` and the final reply is decisive. Cleanup probes make one attempt. The [wait observer](../proof/process/native_wait.rs) supplies each attempt's position in the child timeline under the scheduling assumptions. The [cleanup loop](../src/process/reap.rs) skips nonterminal results of the blocking wait and stops at the first terminal word or returned error. [Linux wait contract](https://man7.org/linux/man-pages/man2/wait.2.html) |
| [Receive](../proof/process/native_delivery.rs) | Libc passes the requested mask to `rt_sigtimedwait` and returns a positive watched signal with initialized `siginfo` or its final errno. GNU makes one attempt. Musl repeats `EINTR`. A negative return samples errno once. Libc preserves `SI_KERNEL` for [decoding](../src/process/wake.rs). A `SIGCHLD`, including a sibling's, prompts another poll. |
| [Forward](../proof/process/native_forward.rs) | The watched number stays intact until the send. [Kani](../src/process.rs) checks that Rustix recognizes exactly 1 through 31 as named signals and recovers the original number. Rustix sends that signal once and preserves errno. The [driver](../src/process/forwarding.rs) selects a positive PID or group address below `-1`, skipping a group request for PID 1 because `kill(-1, signal)` broadcasts. [Linux signal addressing](https://man7.org/linux/man-pages/man2/kill.2.html) |

[Routing](../proof/process/routing.rs) makes at most one forwarding attempt per
receipt under the [job law](./design.md#deriving-process-completion). A send
failure allows supervision to continue. Signals can reach the child directly
and through forwarding. A [matching requested stop](../proof/process/job.rs) attempts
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
poll that sees the terminal word if it succeeds. Once sampled, [wait ordering](../proof/process/primary.rs)
allows no further signal service. Progress permits a reported failure and
gives no time bound.

### Parent signal restoration during unwinding

After successful setup, the [ordinary return path](../src/process/launch.rs)
attempts the saved `SIGCHLD` disposition and then the mask, even if the
first fails. The report keeps both results. Unmasking can deliver pending
signals before return. Earlier arrivals, consumption and discarded
notifications keep their effects.

Successful setup arms a scope guard that borrows the saved pair. After
both restoration attempts return, the caller consumes the guard with
`mem::forget` so the pair is restored once. On unwind, any owned child
handle drops first. Its drop leaves killing and waiting to explicit operations. An armed guard
retries both restoration attempts and discards their replies. A panic
before arming can leave setup effects. A second panic escaping cleanup
aborts. The [compiled drop edges](../verification/tests/editor-unwind.py)
check the order and the guard's operands. The [native unwind fixture](../src/process/linux/tests.rs)
checks the restored disposition and mask.

### In-place command admission

The [entry law](./design.md#entry-and-transfer) gives the public outcome
of [`Tool::exec`](../proof/process/public_exec.rs). A NUL in a command word, cwd or
serialized environment entry fails before stream preparation. The ordered
native effects are stream remaps, credentials, cwd, process group, `SIGPIPE`
reset and hooks as configured. Failure stops later steps and can leave
completed effects. In-place setup can allocate closed standard slots.
`dup2(1, 1)` preserves close-on-exec.

The [installed exec call](../src/process/entry.rs) uses the pinned std
[`CommandExt::exec`](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/std/src/os/unix/process.rs#L248-L252)
directly. On return, the stored program, argument zero and tail are
unchanged. A command with sticky rejection for a NUL argument returns a
Rust error without a raw errno. The [returning contract](../proof/platform/std_command.rs)
applies when std returns the error. The kernel transfer and the ordered
hook effects use the [process model](../proof/process/supervised_command.rs).

The [common setup contract](../proof/process/child_setup.rs) relates the entering
and resulting task to the first failed operation, if any. The descriptor
moves, credential receipts, cwd change and group assignments belong to
that task. Fork additionally requires the child's birth identity. In-place
execution keeps the same PID. Only completed setup reaches the signal reset.
[Dispatch](../proof/process/native_parent.rs) returns the visited callbacks and
the original error of a failing caller callback. The fork channel uses
the OS number or `EINVAL` when it lacks one. In place, even a custom
error reaches command retirement intact. Std preparation and binding
the callback observations to the live invocation remain assumptions.

- [Credentials](../proof/process/command_setup.rs) set the configured effective
  group, clear supplementary groups before a configured effective user
  change, then set that user. `EPERM` from clearing groups permits the next
  step. Other errors stop setup. [Native credential fixture](../verification/tests/credential_setup.py)
- [Environment capture](../proof/process/supervised_command.rs) preserves unchanged
  rows in order, including duplicate keys. A command-specific rebuild uses
  an ordered key/value result and checks embedded NULs. The fixture exercises
  unchanged rows on direct exec and unchanged, edited, cleared and rejected
  environments under supervision.
  [Native environment fixture](../verification/tests/inherited-environment.py)
- The [public entry](../src/process.rs) samples caller state before converting
  the iterator. The [builder](../src/process/command_words.rs) registers
  restoration before the
  owned-input hook. [Prepared arguments](../src/process/tool.rs) transfer
  their ordered owners into that command. The [returning driver](../src/process/exec.rs)
  retains the Rust error and copies `Command::get_program` into an `OsString`
  before dropping the command, callbacks and stdio under the
  [ownership contract](#retiring-a-batch). The [exec proof](../proof/process/public_exec.rs)
  relates the state left by exec to the state after command release. From
  there it checks one [`SIGPIPE` guard](../proof/process/native_invocation.rs) and
  a diagnostic attempt exactly when that guard succeeds. A write failure
  can leave a prefix even though the caller receives 127.
  Hook panics follow Rust's panic mode. [Native invocation cases](../src/process/invocation.rs),
  [failed exec and staged file release](../verification/tests/descriptor_effects.py)

### Program lookup and image replacement

After the last hook returns, the pinned Rust standard library supplies the
ordered environment-pointer changes and the linked libc's lookup on the
same thread, cwd, descriptor table and SIGPIPE disposition. An environment
override installs the captured rows and restores the displaced pointer on
failure. Otherwise lookup uses the live environment. The
[`execvp` law](../proof/platform/execvp.rs) derives the accepted exec request and
inherited process state from the observed kernel attempts. An empty
name yields `ENOENT`. A slash selects a literal path. Other names use the
first `PATH=` row or libc's default, with empty fields selecting cwd.
Retries and oversized fields depend on libc. GNU can try `/bin/sh` on
`ENOEXEC` with the rejected path and original argument tail. Musl returns
`ENOEXEC`. Both continue after a denied candidate and return `EACCES` if
search exhausts after a denial. [GNU and musl lookup fixture](../verification/tests/exec-lookup.py)
· [Pinned post-hook `execvp` and environment reset](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/std/src/sys/process/unix/unix.rs#L388-L415)

[Successful transfer](../proof/process/exec_runtime.rs) ends the wrapper trace.
The request records the pathname, argument words, and environment passed
to `execve`. Linux resolves the pathname, checks permissions, and selects
the interpreter. A `#!` interpreter receives a different argument vector.
The state at replacement records surviving descriptors and signal effects.
The contract covers returning exec errors and successful replacement.
Linux can also terminate a task when an exec error occurs after the original
image is gone. That terminal failure is outside this contract.
[Linux execve](https://man7.org/linux/man-pages/man2/execve.2.html)

### Reporting and completion

The [completion law](./design.md#deriving-process-completion) defines
diagnostics, callback eligibility and the [CLI projection](../src/process/completion.rs).
[`run_command`](../src/process.rs) and the output helpers leave launch
diagnostics to the caller. `run_then` diagnoses launch failure before command
destruction. After command retirement, every returning path releases
scratch before invoking the callback or dropping its captures. Destructors
can change process state, so keep the original report through both steps.
Status propagation follows these effects.
[Completion proof](../proof/process/public_producer.rs)

The [signal-exit contract](../proof/process/native_exit_signal.rs) attempts a
default disposition, singleton mask unblock and send to the calling
thread, stopping at the first terminal receipt. Failure of reset or
unblock leaves the old disposition or mask respectively. Rejection of
the singleton mask skips unblock and send. If unblock returns an error,
the send still follows. GNU sends with `tgkill`. Musl uses `tkill` in a
temporary mask and may deliver during restoration. `SIGABRT` reset can
itself expose a pending signal during restoration. [Native probes](../verification/tests/process_lifecycle.py)
exercise delivery during unblock, a refused signal and fallback after
an injected mask error.

[Entry reporting](../proof/process/library_entry.rs) writes to the current stderr
under the [entry law](./design.md#entry-and-transfer). Startup, exec, producer
projection and scratch cleanup share a [diagnostic request and byte law](../src/diagnostic.rs).
The [`std::io::stderr().lock()` and `Write::write_fmt` contract](../proof/platform/native_diagnostic.rs)
records accepted fragments against the live description in order. A
visible write error ends the accepted prefix. An absorbed `EBADF` marks an
unaccepted fragment and permits later writes. Rust std supplies its retry
rules, fragment handling and OS error spelling. The [native shim fixture](../verification/tests/startup_hooks.py)
injects interruption, absorbed `EBADF` and visible errors. An unblocked default
`SIGPIPE` on a broken pipe can [end execution](../proof/process/diagnostic_exit.rs)
before the write returns, leaving cleanup and reporting incomplete.
With `SIGPIPE` blocked, the write leaves it pending on the writing thread,
including under `SIG_IGN`. The returning write contract assumes no independent
generation or consumption of that signal during formatting.
[Linux pipe writes](https://github.com/torvalds/linux/blob/v7.0/fs/pipe.c) ·
[Blocked signal generation](https://github.com/torvalds/linux/blob/v7.0/kernel/signal.c)

The exact byte and descriptor law assumes effect-free spelling and no
interference from a caught signal handler. Native OS errors and the
packaged startup's fixed invalid-name error emit only their standard spelling. Startup adapter errors, direct
exec hook errors and constructed `RunReport` values can carry a custom
`io::Error` whose `Display` runs under the reentrant stderr lock. That
formatter or a caught `SIGPIPE` handler triggered by the write can emit
its own bytes or change stderr before the write returns. For such effects
the law covers the requested diagnostic and the status chosen if it
returns.
[Rust error formatting](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/core/src/io/error.rs#L521-L533) ·
[Rust stderr](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/std/src/io/stdio.rs#L968-L1100)

The [quoted Path formatter](../proof/platform/quoted_path.rs) assumes Rust's Debug
spelling of the original Unix path bytes, with hexadecimal escapes for
malformed UTF-8 and an accepted prefix on formatter error. [Formatter fixture](../src/response/tests.rs)

## Installer effects

The installer assumes stable cwd and unchanged program, shim and private
names during the operation. Other installers may compete for the exclusive
claim. A failed claim confers no right to unlink the competing entry. Bash
must honor the script's expansions, patterns and status tests.
[Installation law](design.md#adjacent-installation)

| Utility operation | Contract |
| --- | --- |
| Allocate | `mktemp` creates a private entry with the generated name. Partial output or a failed reply can leave it behind. Only a complete name passes the guard. The receipt grants the private name. |
| Copy and sync file | `install` may replace the inode at the private name. Reported success establishes executable mode, and the separate comparison establishes the bytes. Compare, sync and claim refer to that same post-copy inode. A failed copy and failed cleanup can leave a partial private file. Successful sync persists the verified bytes and mode. |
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
