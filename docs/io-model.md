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
  and sampled version. The installed open selects and combines the flags
  before invoking Rustix. [Installed open](../src/files/open.rs) · [Open contract](../proof/response_open.rs)
- `File` makes one seek per measurement or rewind and preserves the kernel
  error. The installed measurement requests `SEEK_END(0)` and the rewind
  requests `SEEK_SET(0)`. They use the same owner as
  `take(measured + 1).read_to_end`. A positive request
  fits the remaining cap. A short positive read continues, `EINTR` can retry,
  and zero from a positive request ends collection. Success below the cap needs
  that EOF observation, even at the expected count.
  [Installed File](../src/files/regular_file.rs) · [Collection contract](../proof/response_take.rs) · [Pinned Unix seek](https://github.com/rust-lang/rust/blob/0ef1bc386059596dada8fb65b50425aab2ea637a/library/std/src/sys/fs/unix.rs#L1427-L1436) · [Pinned Take](https://github.com/rust-lang/rust/blob/0ef1bc386059596dada8fb65b50425aab2ea637a/library/alloc/src/io/util.rs#L217-L287)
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
only at EOF, a correct
measurement, successful metadata checks, a rewind that returns offset zero,
successful allocation, and finitely many `EINTR` replies per open or read as
the only transient failures, a fitting file returns whole. An oversized file reports its length after one seek and no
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

Staging assumes the pinned slice iterator's `position` calls the predicate
on each original occurrence in order through the first refusal. The verifier
uses its consumed-prefix and result contract. The native harness checks call
counts and argument identity even when words are equal.
[Pinned slice iterator](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/core/src/slice/iter/macros.rs#L372-L388) · [Admission harness](../proof/response_storage.rs)

Store an encoded child on the descriptor table left by the encoder. Custom
syntax, callbacks and destructors can change unrelated slots. Returning
`PreparedArgs` transfers changed argv and retained owners.

The shared adapter reborrows the original mutable callback for each typed
word. A rewrite lends an empty batch, so the editor may import genuine
owners from its own state. This loan cannot reach earlier private stages.
Returning callbacks stay in the same task and descriptor table. Sound file
ownership and exclusive control of private slots preserve those bindings and
close-on-exec flags through the call. Opening its procfs
name gives a separate slot and may allow writes to the underlying bytes.
Child replay additionally requires stable file contents.

The formatter selects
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
The installed memfd open records one attempt, including a returned EINTR.
Its standard-library owner conversion keeps the slot and description.
Stage registers the duplicate above stderr before releasing the low slot.
`reserve` always retains the duplicate and returns the empty original writer.
Stage writes at offset zero using the positioned-write contract, including the
zero-write error, and preserves the shared cursor. The write law assumes
exclusive access to the new file's bytes until registration or retirement.
Release consumes the candidate. Storage preserves every binding present at entry, including editor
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

### Retiring a batch

A staged input has one File owner. Preparing a command transfers its ordered
owners into the callback. On retirement the callback restores every staged
flag if armed, then drops its initialized Files in order. A scratch lease
uses a separate command-owned slot. Returning overlay failure releases the
command and its owners before the SIGPIPE guard and diagnostic attempt.
Supervision samples signal restoration and prepares the report before
command retirement. An optional launch diagnostic runs with the command
still live. A returning caller receives the report after retirement.
`Tool::exec` can accept a command built by another Tool.

Later caller-supplied capture destructors can observe that the staged slots
are already closed. Other owners can keep an open file description live after
its staged slot closes. A one-element slice lets the same flag walk borrow a
scratch lease. The ordered close suffix assumes exclusive control of the slots.
[std slice view](https://doc.rust-lang.org/std/slice/fn.from_ref.html) · [Pinned Vec destruction](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/alloc/src/vec/mod.rs#L4193-L4206) · [Command destruction](../proof/command_drop.rs)

The response walker transfers offered owners on replacement before validation
and releases the rest. Its affine release consumes the File owners in order.
Pinned std drops initialized command callbacks in order, then owned stdin,
stdout and stderr. These contracts require sound ownership and exclusive
control of close and reassignment for wrapper-owned slots.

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
[Native read boundary](../src/artifact/positioned_file.rs) · [Read](../proof/elf_exact_read.rs) · [Write](../proof/artifact_exact_write.rs) · [Raw replies](../proof/transfers.rs) · [Rust FileExt](https://doc.rust-lang.org/std/os/unix/fs/trait.FileExt.html) · [Linux positioned I/O](https://man7.org/linux/man-pages/man2/pread.2.html) · [Linux write effects](https://man7.org/linux/man-pages/man2/write.2.html)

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

Header admission reads the required 64 bytes at zero through the positioned cache.
Pinned `object` validates magic, class, encoding and identification version
on that borrow. The adapter selects little endian and obtains the declarations
and version fields from actual getters on the same bytes. Extended section and
program counts and the name-table index come from section zero when selected.
Tables and names use declared offsets and extents. A typed read preserves its
byte address and partitions initialized bytes into rows of the checked width.
`memchr` returns the first delimiter
index relative to its slice or none. Names borrow the prefix before that
delimiter, and lookup fails if it is absent. The checked row call preserves
this byte observation. Bounded native checks distinguish equal names borrowed
from different offsets. The proof uses normalized adapter errors. The mapping to `io::Error` kinds and messages is trusted.
[Native adapter and layout assertions](../src/artifact/object_elf.rs) · [Pinned identification contract](../proof/object_header_contract.rs) · [Pinned row and string table contracts](../proof/object_contracts.rs) · [Name slice proof](../proof/elf_wire_rows.rs) · [First-index law](../src/bytes.rs) · [Native diagnostics](../src/tests.rs)

The section-table borrow establishes its extent and the order of its
64-byte rows at the declared offset. With the default `ReadRef` typed methods,
pinned `section_headers` may request one row to resolve an extended count, then
the complete nonempty table. A failed callback ends that sequence. An extended
count of one requests the same window twice. The cache admits requests against
the sampled length and reuses a retained window. The cache proof connects
terminal reads to their requests and retains both histories.

The retention and offset proofs compose the following library contracts.

| Boundary | Contract |
| --- | --- |
| `Vec::try_reserve_exact`, `Vec::resize`, and mutable slice | Reservation gives sufficient capacity and an in-capacity resize keeps the allocation. The initialized slice exposes that storage to the read. [Owned read](../src/artifact/owned_read.rs) · [Allocation failure before I/O](../proof/elf_allocation.rs) |
| `OnceCell` and `Cell` | Slots start vacant and the error cell empty. `get` observes the retained block and `get_or_init` installs the supplied block in a vacant slot. Its borrow survives visits to other slots. `Cell::take` and `set` carry the pending error through a returning, non-reentrant read. [Cache prefix and first containing block](../src/artifact/metadata_cache.rs) · [Installed slots and insertion authority](../src/artifact/metadata_cache/slot.rs) |
| `Vec::as_ptr` and shared windows | One vector owner identifies its allocation. A valid range borrows that allocation at the requested offset for the source lifetime, including an empty range. The erased receipt keeps the pointer beside the borrowed bytes. [Checked arithmetic](../src/file_bytes.rs) · [Pinned standard-library borrows](../src/bytes/borrowed.rs) |

Kani checks the order and extent of both possible section requests, including a
failure injected at either callback. It also checks admission before table I/O,
cold cache initialization, extended counts and the original positioned read error.
It compares native borrow pointers with the allocation base plus the file displacement.
[Native object and cache harnesses](../proof/object_elf.rs)

A successful shrink keeps its prefix, growth zero-fills, and failed size
conversion or truncate keeps the old length. A successful resize can survive
later write failure.
[Rewrite law](design.md#artifact-file-mutation) · [Shared rewrite](../src/artifact/rewrite.rs)

ELF planning counts successful reservations separately for regions and ranges.
Both vectors only grow, and the first failure ends planning. Thin archive
admission observes magic and size. The caller supplies consistent physical
reads from byte eight. Rust exposes each header field in place and retains
the table allocation across mutable and shared borrows. Pinned `object`
lends the selected header’s slash-delimited inline prefix, or its
space-delimited prefix when there is no slash. The physical scan places
the table outside retained headers and establishes which fields are inline.
Delivery keeps the loan’s original pointer. Admission checks a nested
offset’s syntax. Normalization admits each header window before reading it,
then completes scanning and reservations before writing. A write failure stops later writes and preserves completed fields.
[ELF law](design.md#elf-sections) · [Archive law](design.md#archives) · [Archive borrowing](../src/archive/index.rs) · [Normalization proof](../proof/archive_metadata.rs) · [Pinned inline name](https://github.com/gimli-rs/object/blob/b94077c46c165929c399471056105e21d18698cf/src/read/archive.rs#L477-L496)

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

The [Kani harness](../proof/native_scratch_open.rs) supplies symbolic
replies at libc `mkdir`, Rustix `openat` and libc `flock`. It checks
request operands, descriptor transfer and errno with at most one open
interruption. GNU std metadata may use `statx` or fall back to a libc
status call. Native tests exercise both samples and distinguish a
rebound symlink from the held description.
[Scratch lease law](design.md#scratch-leases)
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
Direct output and response reading carry the installed `File` from open
to retirement. The checked open and close calls extend one descriptor timeline.
[Installed file operations](../src/files/open.rs)
· [File drop contract](../proof/native_dirstream_close.rs)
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
Iteration can fail. The [native cursor calls](../src/scratch/cursor.rs) carry
the opened path and each copied name to selection and removal. The cursor and each live entry retain the descriptor. The last owner retires
it. Completeness during removal is a filesystem assumption. The installed
clear operation consumes the selected entry. A type-read failure leaves the
entry untouched. The pinned type read uses the entry's saved type or a
no-follow status lookup. GNU uses the live stream and name for that lookup.
Musl uses the stored procfd spelling and name. A directory selects recursive
removal and every other type selects unlink of the same name. The result
keeps the returned error and any partial subtree removal. These contracts
assume stable bindings and disjoint subtrees. A failed unlink can leave
the selected name present or absent. Create-new creates the marker in that
directory, releases its handle and reports its metadata.
[Preparation driver](../src/scratch/prepare.rs) · [Installed clear](../src/scratch/cursor.rs)
· [Pinned entry implementation](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/std/src/sys/fs/unix.rs#L1009-L1101)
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
and preserves the root. The shim, launcher and response loader use the
same [borrowed path operations](../src/unix_path.rs). The
[standard-library contracts](../proof/std_path.rs) connect those calls to
the [lexical coordinates](../proof/path_coordinates.rs). Store paths
compare two Unix `Path::iter` streams. A root gives one slash component and
a leading relative `.` gives one dot component. Interior dots and redundant
separators are skipped and `..` stays literal. The prefix comparison leaves
the remaining components of the original iterator. A failed prefix or hash
check stops without reading later components. These calls perform no
filesystem lookup.
· [Rust absolute](https://doc.rust-lang.org/std/path/fn.absolute.html)
· [Rust Path](https://doc.rust-lang.org/std/path/struct.Path.html#method.parent)
· [Pinned component iteration](https://github.com/rust-lang/rust/blob/0ef1bc386059596dada8fb65b50425aab2ea637a/library/std/src/path.rs#L900)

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
The [Kani status fixtures](../proof/native_direct.rs) check the `Entry`
projection. Staged identity compares descriptor and pathname samples.
Artifact admission reads `F_GETFL` on the same borrowed open description.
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
· [Native actor](../proof/native_publication_io.rs)
· [Rust `File::sync_all`](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/std/src/fs.rs#L1742)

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

After rejected artifact admission, the editor's captured resources are
destroyed before the wrapper releases its open file. The returning destructor
can affect its own resources and preserves the borrowed open description.
[Admission](../src/artifact/admission.rs) · [Native cut](../proof/native_publication_io.rs)

With unwinding and returning destructors, a panic releases the output
descriptor before staged cleanup. Direct editing skips lookup and unlink.
Staged editing attempts private-directory removal without rename. Earlier
writes can survive and abort can leave the stage. [Unwind fixture](../verification/tests/editor-unwind.py)

## Process effects

### Startup

The [static shim contract](../proof/musl_startup.rs) assumes a nonprivileged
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
[Capture contract](../proof/native_invocation.rs) · [Installed store and load](../src/process/invocation.rs)
· [Linked image check](../verification/tests/linked-startup.rs)

The capture retries interrupted probes of slots 0, 1 and 2 and the signal
disposition. Other descriptor errors count as closed slots. A failed signal
probe leaves the ignored bit clear. Exact preservation depends on accurate
probes. The adapter uses the returned flags, the handler on successful
`sigaction`, and the immediate thread errno on failure. On LP64, GNU's
pointer-sized variadic argument and musl's unsigned long carry the same
descriptor bits. Libc passes through the signed `fcntl` success value or
returns `-1` with its errno. Compile checks bind the ABI constants to
`libc`. [ABI contract](../proof/native_fcntl.rs) [Native startup fixture](../verification/tests/startup_hooks.py)

The launcher samples one `ArgsOs` cursor. Rust std copies the initialized
argument vector in order up to `argc` or the first null pointer. The
[capture proof](../src/process/arguments.rs) uses the standard iterator
law to exhaust the finite cursor and preserve every Unix word, including
an empty argument zero. Its constructor contract connects the cursor's
initial words with the [first-NUL byte spans](../proof/native_arguments.rs)
at initialized addresses. Both entry proofs consume those same bytes.
[Pinned Unix argument source](https://github.com/rust-lang/rust/blob/0ef1bc386059596dada8fb65b50425aab2ea637a/library/std/src/sys/args/unix.rs#L19)

The [entry law](design.md#entry-and-transfer) uses a complete
`/proc/self/exe` target or its errno. Both entry proofs call the
[installed lookup](../src/process/entry.rs). The
[std contract](../proof/startup_path.rs) relates its actual reply to the
observed read-link calls, including growth after a full buffer. It assumes
successful allocation and a target stable during the query. An accepted
tool needs an absolute, NUL-free path with a filename.
The [exec hook law](design.md#deriving-command-descriptor-inheritance)
retains earlier slot changes after failure. Secure startup, privileged exec
and runtime initialization failure have distinct effects.
[Pinned Unix lookup source](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/std/src/sys/fs/unix.rs#L1787-L1808)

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

### Unix command words

The requested vendor path identifies the tool. The stored program is what
`Command::get_program` reports after Unix byte conversion. A word containing
NUL is stored as `<string-with-nul>` and makes rejection sticky, including
when a later `arg0` replaces the invalid word. An empty word or a literal
`<string-with-nul>` is accepted. The argv view consists of argument zero
followed by every appended word in order. Std owns its backing strings and
the final null pointer through the exec call.

The [shared driver](../src/process/command_words.rs) builds one std command
under the [Unix Command contract](../proof/std_command.rs). It applies the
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
  [checked OpenOptions calls](../src/process/group.rs). The [dependency contract](../proof/std_terminal.rs)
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
  When fallback finds no positive group, the child leads its own group.
  The [checked setter](../src/process/group.rs) records the selected group
  and preserves the command words. Rust applies `setpgid(0, group)`
  before the supervisor hook. Failure leaves the child's group unchanged and stops
  launch. Later hooks or the vendor can change membership. [Group contract](../proof/native_group.rs)
- **Standard slots.** Probe in order with `F_GETFD`. On `EBADF`, open
  `/` with `O_PATH | O_CLOEXEC`. Another probe error stops before open.
  Exclusive table access gives the lowest vacant slot. An unexpected slot
  is rejected and dropped. Retain placeholders through spawn and drop them
  in reverse order on every ordinary return, including reservation failure.
  Libc preserves errno, Rustix transfers the fresh owner, and `OwnedFd`
  drop retires the slot after a late close error. Checked Rust builds may
  probe it first. The model records each actual flag or errno reply and
  the opened owner's slot and description on the descriptor timeline. The shared guard records the
  failing slot or the actor immediately before and after spawn. The return and those observations
  determine the child, fork witness, and descriptor changes.
  [Shared guard](../src/process/stdio.rs) [Guard contract](../proof/native_stdio_guard.rs)
- **Child setup.** The installed `pre_exec` call appends the supplied callable
  and preserves the earlier registrations, command words and requested group.
  Successful `Command::spawn` binds the requested group and ordered
  registrations to the returned `Child`. The ordinary Linux contract also
  binds the same birth and private channel to that owner, including when the
  child exits before dispatch. The birth distinguishes processes that reuse
  a PID. Taking the stdin writer preserves that identity.
  Rust validates words, prepares stream
  owners in standard descriptor order and keeps their identities and
  cleanup in the parent fork receipt. Its private channel projects the
  descriptor history from prepared streams to return. The fork event
  identifies the newborn’s descriptor table even when libc performed
  intervening mask or socket fallback calls. On success the parent retires the
  returned stdin writer if present and retains the returned stdout and
  stderr endpoints for supervision. The [stdio handoff](../src/process/stdio.rs)
  checks which fields are used and takes the stdin owner. The contract
  associates those fields with the fork receipt and the drop with actual
  descriptor retirement. The paired child and parent observations agree on
  the birth and both channel endpoints. The child's returning prefix remaps
  streams with ordered `dup2`
  calls, then applies credentials, cwd and group. Each `dup2` retries
  `EINTR` for the same pair. Any other failure stops the prefix. Success
  installs the requested standard streams, including closed inherited slots, and
  preserves high slots including the launch writer. Each hook starts at
  the next registration, including repeated registrations. The first
  failed hook ends the observed prefix before any later registration.
  [Pinned std registration](https://github.com/rust-lang/rust/blob/0ef1bc386059596dada8fb65b50425aab2ea637a/library/std/src/sys/process/unix/common.rs) · [Pinned dispatch](https://github.com/rust-lang/rust/blob/0ef1bc386059596dada8fb65b50425aab2ea637a/library/std/src/sys/process/unix/unix.rs) · [Preparation receipt](../proof/child_setup.rs) · [Ordered hooks](../proof/supervised_command.rs)
- **Supervisor dispatch.** The checked registration binds the supervisor's
  captured setup and checked body to the same stored callable. When std
  reaches that callable, its signal adapter must view the fork child's state
  after earlier callbacks return. The copied mask and disposition are
  restoration targets. Registration and spawn evidence identify the callable
  and leave the live dispatch observation as a separate premise.
  [Installed closure](../src/process/linux/child_hook.rs) · [Registration contract](../proof/std_command.rs)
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
delay EOF. A hard receive or wait failure can panic. A successful parent read
establishes delivery. When a child observation accompanies the parent
channel, the report proof derives packet-and-wait and hook-exit consequences
from the two histories. Independent child death can leave only parent EOF.
[Spawn boundary](../proof/std_child.rs) · [Channel law](../proof/launch_channel.rs)
[Wait encodings](https://man7.org/linux/man-pages/man2/waitpid.2.html)

The fork event's position in the parent's history supplies its generation.
Taking the returned `Child`'s stdin writer preserves that identity and both
channel endpoints. Later forks can reuse the numeric PID or slot numbers.
[Parent handoff](../src/process/stdio.rs)

The channel contract assumes the caller's `Command` has pidfd creation disabled.
A nightly Rust caller can enable it on the same `Command` type accepted by
`Tool::run_command`. Pinned std then performs a separate descriptor exchange
before the byte read, may reap a rejected launch through the pidfd and can
own the received descriptor until `Child` drops. The wrapper accepts either
setting, retains the std `Child` during supervision, and waits using its
numeric PID.
[Pinned Unix spawn](https://github.com/rust-lang/rust/blob/0ef1bc386059596dada8fb65b50425aab2ea637a/library/std/src/sys/process/unix/unix.rs)

The setup law assumes no explicit supplementary groups, chroot or new
session requested through nightly `CommandExt`. The installed wrapper passes
the caller's `Command` to std, which can perform those additional effects.
[Pinned Unix child preparation](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/std/src/sys/process/unix/unix.rs#L296-L360)

Native checks cover closed slots, placeholder failures, descriptor disposal,
output pipes, allocation and fork failures, interrupted receipt and wait,
packet bytes, endpoint closure and fork-time masks. The successful launch
trace joins the fork PID and channel EOF to stdin writer closure before the
first wait, and checks the same PID across an interrupted wait and retry. Injecting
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
| [Wait](../proof/native_wait.rs) | Rustix's pinned Linux backend retains the positive child ID in `Pid::from_child`. `waitpid(Some(pid), flags)` waits on that child without a resource-usage buffer. The [checked wait driver](../src/process/waiting.rs) passes the selected flags and interruption policy. Success returns the full status word, a zero poll returns no status, and `io::Error` retains the errno. The [Rustix contract](../proof/std_wait.rs) supplies a reply per attempt with the same operands. If `retry_on_intr` returns, every earlier reply is `EINTR` and the final reply is decisive. Cleanup probes make one attempt. The [wait observer](../proof/native_wait.rs) supplies each attempt's position in the child timeline under the scheduling assumptions. The reaper skips nonterminal results. [Linux wait contract](https://man7.org/linux/man-pages/man2/wait.2.html) |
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

The [installed exec call](../src/process/entry.rs) uses the pinned std
[`CommandExt::exec`](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/std/src/os/unix/process.rs#L248-L252)
directly. On return, the stored program, argument zero and tail are
unchanged. A command with sticky rejection for a NUL argument returns a
Rust error without a raw errno. The [returning contract](../proof/std_command.rs)
applies when std returns the error. The kernel transfer and the ordered
hook effects use the separate [process model](../proof/supervised_command.rs).

- [Credentials](../proof/command_setup.rs) set the configured effective
  group, clear supplementary groups before a configured effective user
  change, then set that user. `EPERM` from clearing groups permits the next
  step. Other errors stop setup. [Native credential fixture](../verification/tests/credential_setup.py)
- [Environment capture](../proof/supervised_command.rs) preserves unchanged
  rows in order, including duplicate keys. A command-specific rebuild uses
  an ordered key/value result and checks embedded NULs. The fixture exercises
  unchanged rows on direct exec and unchanged, edited, cleared and rejected
  environments under supervision.
  [Native environment fixture](../verification/tests/inherited-environment.py)
- The [command builder](../src/process/command_words.rs) samples caller state
  before converting the iterator and registers restoration before the
  owned-input hook. [Prepared arguments](../src/process/tool.rs) transfer
  their ordered owners into that command. On failure retain the Rust error and copy
  `Command::get_program` as bytes before dropping the command, callbacks and
  stdio under the [ownership contract](#retiring-a-batch). Reporting
  requires a successful [`SIGPIPE` guard](../proof/diagnostic_exit.rs).
  Hook panics follow Rust's panic mode. [Native invocation cases](../src/process/invocation.rs),
  [failed exec and flag restoration](../verification/tests/descriptor_effects.py)

### Program lookup and image replacement

After the last hook returns, the pinned Rust standard library supplies the
ordered environment-pointer changes and the linked libc's lookup on the
same thread, cwd, descriptor table and SIGPIPE disposition. An environment
override installs the captured rows and restores the displaced pointer on
failure. Otherwise lookup uses the live environment. The
[`execvp` law](../proof/execvp.rs) derives the accepted exec request and
inherited process state from the observed kernel attempts. An empty
name yields `ENOENT`. A slash selects a literal path. Other names use the
first `PATH=` row or libc's default, with empty fields selecting cwd.
Retries and oversized fields depend on libc. GNU can try `/bin/sh` on
`ENOEXEC` with the rejected path and original argument tail. Musl returns
`ENOEXEC`. Both continue after a denied candidate and return `EACCES` if
search exhausts after a denial. [GNU and musl lookup fixture](../verification/tests/exec-lookup.py)
· [Pinned post-hook `execvp` and environment reset](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/std/src/sys/process/unix/unix.rs#L390-L414)

[Successful transfer](../proof/exec_runtime.rs) ends the wrapper trace.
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
under the [entry law](./design.md#entry-and-transfer). Startup, exec, producer
projection and scratch cleanup share a [diagnostic request and byte law](../src/diagnostic.rs).
The [`std::io::stderr().lock()` and `Write::write_fmt` contract](../proof/native_diagnostic.rs)
records accepted fragments against the live description in order. A
visible write error ends the accepted prefix. An absorbed `EBADF` marks an
unaccepted fragment and permits later writes. Rust std supplies its retry
rules, fragment handling and OS error spelling. The [native shim fixture](../verification/tests/startup_hooks.py)
injects interruption, absorbed `EBADF` and visible errors. An unblocked default
`SIGPIPE` on a broken pipe can [end execution](../proof/diagnostic_exit.rs)
before the write returns, leaving cleanup and reporting incomplete.
With `SIGPIPE` blocked, the write leaves it pending on the writing thread,
including under `SIG_IGN`. The returning write contract assumes no independent
generation or consumption of that signal during formatting.
[Linux pipe writes](https://github.com/torvalds/linux/blob/v7.0/fs/pipe.c) ·
[Blocked signal generation](https://github.com/torvalds/linux/blob/v7.0/kernel/signal.c)

The byte and actor-frame laws assume that formatting the error only emits
its spelling. An OS error returned in a child launch packet has that
property. Startup adapter errors, direct exec hook errors and constructed
`RunReport` values can carry a custom `io::Error` whose `Display` is
caller code. It runs under the reentrant stderr lock and may write
independently, change the descriptor or signal state, panic or fail to
return. The wrapper's law in those cases covers the requested diagnostic
and the status chosen if the diagnostic returns.
[Rust error formatting](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/core/src/io/error.rs#L519-L530) ·
[Rust stderr](https://github.com/rust-lang/rust/blob/58cf8f9c35b355199727627d07ae34a4e2846d67/library/std/src/io/stdio.rs#L991-L1084)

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
