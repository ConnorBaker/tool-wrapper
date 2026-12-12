# Linux I/O and process model

The production Rust calls Linux through `std`, Rustix, and libc. Verus proves
the Rust that composes those effects, using contracts for the observations
and errors that cross the boundary. The contracts live beside that Rust.
Kernel and filesystem behavior enter through those contracts. This pattern
also appears in Verus systems work and in Anvil's proof of a production Rust
controller with a trusted Kubernetes adapter.
[Verus trusted components](https://verus-lang.github.io/verus/guide/tcb.html)
[Verus systems paper](https://www.microsoft.com/en-us/research/wp-content/uploads/2024/09/Verus.pdf)
[Anvil](https://www.usenix.org/system/files/osdi24-sun-xudong.pdf)

## Artifact descriptors

Artifact admission inspects the borrowed descriptor through Rustix
`fstat` and `F_GETFL`. The former yields the mode and the recorded size.
The latter can fail independently, or report append mode. A later in-bounds
write checks status anew and uses the same descriptor with positioned I/O.
The descriptor slot, open file description, seek position and close-on-exec
bit survive these operations.

For an output editor, [the actual closure](../nix/public-values.nix)
receives a mutable file artifact after a successful status and length
check. The proof accepts any caller postcondition relating its initial
backing, the final file backing if present and the exact result. It needs
the closure to accept every admitted file argument. The caller can replace
the artifact with bytes. The [adapter](../proof/public_producer_direct.rs)
requires the original descriptor to remain borrowed through the call.
Caller effects on file contents and unrelated slots, including effects
of destroying an unused closure, require their own contracts. Returning
an error carries no rollback guarantee.

A rewrite reads at offset zero after its initial edit-mode check. Each
reported operation must follow from the state left by its predecessor.
The snapshot records its reservation and exact positioned reads, including
the terminal cause on failure. Both resize and write repeat the flag check.
A failing check supplies the reported cause. After a successful check, a
resize must report the length conversion or truncate outcome and a write
must report the positioned transfer outcome. An unchanged file alone
cannot explain an error.

The resize adapter validates the requested length as signed `off64_t` and
retries `ftruncate64` only after `EINTR`. A terminal
resize failure leaves the file unchanged. Successful shrinking preserves
the retained prefix, and successful growth zero-fills the extension. A
later write can fail after that resize has become observable. Ordinary
buffered writes report an acknowledged prefix. Failed direct I/O can
also change bytes in the attempted interval.
[Source-linked adapter](../proof/native_artifact.rs) · [Linux truncate](https://man7.org/linux/man-pages/man2/ftruncate.2.html) · [POSIX resize errors](https://man7.org/linux/man-pages/man3/ftruncate.3p.html)

## File reads

The model starts with an open regular-file handle. Its next observations
are the length returned by seek, a successful rewind, and bytes from a
stream read capped at the measured length plus one. The cap saturates at
the maximum offset. A seek measurement larger than the available budget
stops before the stream read. A read can return fewer bytes than the cap
or fail after consuming some bytes. The wrapper accepts the observed bytes
only when their count agrees with the measurement and debits the measured
length exactly. An error leaves the caller's budget unchanged. The
agreement check can catch short reads and generated-file length discrepancies.
Content stability during the read depends on the input and its writers.
[Read protocol](../src/files/read_budget.rs)
[Linux seek](https://man7.org/linux/man-pages/man2/lseek.2.html)
[Rust `Read`](https://doc.rust-lang.org/std/io/trait.Read.html)

Response admission first checks the pathname and then opens it read-only
with `O_NOCTTY`, `O_NONBLOCK`, and `O_CLOEXEC`. Each interrupted open
repeats the same request. On aarch64 Linux this is `openat` relative to the
working directory and on x86-64 Linux it is `open`. The pinned Rustix
backend adds the architecture's large-file flag. A successful reply
transfers the exact numbered slot to the Rust file owner. The pathname
can change after the first check.
The second check classifies the mode observed on the opened descriptor.
It authorizes reading only a regular file. Failure or rejection at the
second check releases that descriptor and preserves the original error.
A NUL-free input uses one `newfstatat(AT_FDCWD, spelling, …, 0)`, which
follows symlinks. A successful open leads to one `fstat` on its descriptor. The wrapper
uses the same pinned Rustix stat and file-entry projection as direct
editing and publication. Rustix rejects an embedded NUL with `EINVAL`
during path encoding before any lookup. The proof assumes the C-string,
Linux metadata, live descriptor and owned-file release contracts.
[Source-linked admission](../proof/response_open.rs)
[Shared Linux metadata](../proof/native_direct_output.rs)

The public regular open returns the owned descriptor and its observed file
version. The size and device/inode accessors project that one stat result.
The returned slot is fresh and carries close-on-exec. The original slots
survive every observation. A failed opening or a completed read restores
the original table. A late close error cannot replace a failed `fstat`.

| Observation | Public `files::ReadError` | Explicit I/O projection |
| --- | --- | --- |
| Path or descriptor is nonregular | `PathNotRegular` or `OpenedNotRegular` | `Other` |
| Lookup, open, descriptor stat or measurement fails | `Io` with `Lookup`, `Open`, `Metadata` or `Measure` | Original error |
| Rewind or collection fails | `Io` with `Rewind(n)` or `Read(n)` for an admitted measurement `n` | Original error |
| Measurement exceeds allowance | `TooLarge { measured, remaining }` with no rewind or read | `FileTooLarge` |
| Collected byte count disagrees | `LengthMismatch { measured, collected }` with the observed count up to the cap | `InvalidData` |

A read or staged rewrite projected to an I/O result preserves the original
I/O value, including any errno. A structural read error instead becomes
the typed payload. The standalone caller retains its path. A failed include
records that path on the surrounding `response::Error`.
[Read result](../src/files/read_error.rs) · [Diagnostics](../proof/response_diagnostic.rs)

The native response adapter measures with one `lseek64(fd, 0, SEEK_END)`
and rewinds the same open descriptor with one `lseek64(fd, 0, SEEK_SET)`.
Successful measurement returns the unsigned form of the offset the kernel
reported. A successful rewind establishes offset zero. A failed seek
returns the current OS error from that attempt, including an interruption.
The Rust seek branches and the conversion of the failed return are verified
against the pinned source. They assume the descriptor still names the
same open file description and the Linux seek and errno contracts hold.
The pinned standard-library `Take` limits both the stack probe and the
borrowed-buffer read. Each call lowers the remaining allowance by exactly
the bytes it receives. Exhausting the allowance prevents another underlying
read. Every underlying request has a positive count within the unspent cap.
The pinned collector appends those bytes in their observed order,
including bytes already received when an error stops collection. A terminal
read error returns its original cause after that commit. On success the
count is exactly the appended prefix length. A success short of the cap
requires a final successful zero-byte reply to a positive-size request
from this collection. In particular, receiving precisely the measured
length still requires an EOF probe whenever the cap exceeds that length.
The production response wrapper returns that prefix or forwards the error.
The pinned Unix `FileDesc` branches each issue one same-descriptor `read`
with the available length capped at `ssize_t::MAX`. A successful stack
read exposes exactly the reported prefix. A successful buffered read
advances by exactly the bytes written into its unfilled region. An error
queries the errno from that attempt and leaves the buffered cursor
unadvanced. The proof uses Linux's raw-read and buffer-initialization
contracts and the borrowed-buffer and Vec memory contracts. Linux fixtures distinguish retry of an interrupted
buffered read and a terminal error after a successfully read prefix.

A failed collection can have a nonempty transfer history. It returns no
partial vector and leaves the caller’s inspection allowance unchanged.
An OS read failure keeps its raw errno, including `ENOMEM`. A returning
`Vec::try_reserve` refusal uses the standard `OutOfMemory` conversion,
which has no raw errno and cannot be retried as an interruption. The
[pinned conversion](../nix/response-stream.nix) selects the kind and
constructs a simple error. The [bit-vector check](../proof/response_take.rs)
establishes the simple tag and recovers every bit of the discriminant
on the 64-bit branch. Rust supplies residual dispatch, pointer address
preservation and the enum discriminant correspondence.

A [custom conversion](../proof/response_diagnostic.rs) passes the
original kind and one typed error to the pinned boxed constructor.
The [source projection](../nix/response-stream.nix) selects the raw
code, `get_ref` and kind branches. On either supported 64-bit layout,
tagging a four-byte-aligned allocation selects the custom branch and
decoding restores the address. Successful allocation, the live object's
fields, pointer validity and provenance through ownership transfer,
dynamic type identity and source projection are external. An inner
read error and a direct `ReadError` downcast are distinct observations.
Infallible growth may abort. Earlier successful includes retain their debit.

Response admission and collection return if each underlying syscall and
runtime operation returns and each repeated request receives finitely
many consecutive interruptions. An interrupted open repeats the same
request. An interrupted read retries without consuming its remaining byte
allowance. A successful zero-byte read ends collection, including the
synthetic zero-byte reply at the cap. Every continuing collection iteration
consumes at least one byte from that allowance. The interruption premise
can start afresh after a successful transfer. It imposes no latency bound
and requires no stable file contents.
[Source-linked capped collector](../proof/response_take.rs)
[Pinned standard-library branches](../nix/response-stream.nix)
[Source-linked read observations](../proof/response_input.rs)
[Native trace](../nix/tests/response.py)

A file-relative grammar uses the including file's lexical parent. On
rooted Unix bytes this is the prefix ending at the penultimate significant
component, counting the root first. Empty components and dots do not count.
A parent-directory component counts and stays in the prefix. For example,
the parent of `/a//./b//c/.` is `/a//./b`. The root alone has no parent.

In this mode the [loader](../src/response/load.rs) leaves a rooted spelling
intact. A valid raw span is nonempty. A custom field can decode that
span to zero bytes. With no nonempty directory prefix the resulting empty
request fails with `InvalidInput`, the standard message `cannot make an
empty path absolute` and no raw errno. The resolver makes no directory
observation, attempts no read and spends no bytes. An absolute parent
directory supplies an absolute request even for an empty decoded name.
[Resolution proof](../proof/response_walker.rs) · [Standard source](../nix/native-reservation.nix)

For any other relative spelling the loader consumes one fresh
directory result. A failed result preserves its errno. Success anchors the
components and preserves a terminal slash. This is a lexical operation.
[The pinned path proof](../proof/path_coordinates.rs) assumes Unix byte
conversions and component iterator initialization. Linux determines which
object the name denotes, including what happens at symlinks. On a resolution
failure the loader leaves the budget untouched and performs no read.
The [response adapter](../proof/response_walker.rs) takes the new directory
samples from that call's [working directory history](../proof/public_files.rs).
An earlier sample cannot supply the reply. A retry after `ERANGE` needs a
larger buffer. The directory adapter must cover the live descriptors of the
reading process and use the host ABI. Separate calls can see different
directories.

Each included response file has its own read observation, including repeated
opens of the same spelling. A successful read consumes the measured bytes
even if the grammar later rejects the file during decoding or preparation.
A changed frame supplies its words to the grammar encoder. Successful
staging writes the encoded bytes into a fresh anonymous file and retains
the descriptor named by the emitted procfs path. This observation describes
the bytes at registration time. The consuming process can subsequently
change a writable file. [Response load and staging](../src/response.rs)
[Staged-file protocol](../src/files/staged.rs) [Recursive model](../src/response/model.rs)

The `Walker` load and stage branches preserve the returned path and words,
the shared byte debit, and the file context and original cause on failure.
The [typed error](../src/response/issue.rs) distinguishes the operation
and the first refused word position. The [reporting proof](../proof/response_diagnostic.rs)
preserves filename bytes through the Unix path view and the original
error through the borrowed trait-object view. The I/O projection uses
the read categories above, the original category for other I/O causes,
`Other` for a depth limit or invalid group size, and `InvalidData` for
other structural failures. A returning
`io::Error::new` stores the supplied category and typed payload. Rust
supplies those view and storage contracts, the standard decimal spelling
of an index and the formatting primitives. The outer error can lack a raw
errno even when its stored cause has one. The [path escape proof](../proof/quoted_path.rs)
covers the optional filename, including malformed UTF-8. A delegated
formatter supplies its actual bytes and reply.

[All four entry points](../proof/response_walker.rs) retain the same cause
that ended the traversal. A storage failure carries the captured errno or,
for a positioned write that made zero progress, Rust’s `WriteZero` with
the message `failed to write whole buffer` and no errno. The latter follows
from the [pinned standard error](../nix/response-stage.nix). An editor may
supply an arbitrary I/O error. A storage operation has no editor.

For GNU, the exact production decoder runs on the read's observed bytes.
The successful result uses the tokens of the pinned C-locale lexer model.
Malformed quoting and a rejected replacement each supply `InvalidData`
with the original message for that operation. GNU's
preparation leaves the decoded words intact and selects the invocation
directory for relative names. Successful staging retains the file whose
bytes encode those words. A NUL in a staged word fails before any descriptor
creation. Standard error construction, allocation and the Linux primitive
contracts are premises. The recursive session records the returning group,
word, field, read, encoding and stage observations once at their occurrence.
Its public result follows from that chronological history. A returning success
covers the full argument array and reaches each list's scanner stop after
opening the preceding fields. Each successful stage uses the completed edited
arguments of its own observed input, and the saved descriptor backs its exact
path and encoded bytes. A failure returns the recorded error or stop and keeps
the successful prefix available to the proof. The independent GNU comparison
uses this order to prove that the observed callback words are a prefix of a
matching finite C-locale expansion. A traversal without a stop or fault visits
exactly that expansion. Each reached group and field must obey the GNU grammar,
and each successful load must match the vendor bytes at that occurrence.
For either resolution mode, the [path law](../src/response/paths.rs)
derives the requested spelling from the preceding field, its operand and
the actual parent source, including on failure. Unread future inputs have
no matching obligation. Repeated opens can return
different bytes, and the two programs can observe them at different times.
[Observation history](../src/response/observations.rs) · [Chronological law](../src/response/chronology.rs) · [Arguments and staged images](../src/response/render.rs)
[Source-linked Walker and GNU adapter](../proof/response_walker.rs) · [GNU expansion correspondence](../proof/gnu_expansion.rs)

The vendor reference is the pinned Nixpkgs `expand-response-params` under the
C locale, on NUL-free arguments and response bytes. It assumes truthful file
reads and returning allocation and output operations within a finite reference
depth. This depth can exceed the library's limit. A failed `fopen` can emit the original
argument. A lone `@` follows that fallback because the empty pathname cannot
open on Linux. The library reports a failed nonempty include and stops. The
library also rejects malformed quoting, NUL and measured-read failure. The C
program can finish an incomplete token at EOF and does not distinguish a read
failure from EOF. The comparison concerns callback word order. Staged bytes,
retained owners, errors and syscall ordering have their own laws.
[Pinned vendor C](https://raw.githubusercontent.com/NixOS/nixpkgs/885ba4d038f1/pkgs/by-name/ex/expand-response-params/expand-response-params.c) · [Lexer correspondence](../proof/tujob_gnu.rs) · [Linux empty pathname](https://man7.org/linux/man-pages/man7/path_resolution.7.html)

Each reached GNU read has exactly one [regular input history](../proof/response_open.rs)
in read order. The next occurrence starts with its own path observation
on the session's current descriptor table. Each successful open takes a
free slot. The file returned by open supplies the descriptor for the
mode check, both seeks, each read and the final close. The stream
history counts only the suffix for this opening. A failed descriptor
check reaches no seek or read. A failed seek, reservation or read
keeps its cause through close. Every binding and flag present at entry survives every
descriptor observation. The read releases its temporary slot on return,
including on error.
The history includes the original failure even when the opened descriptor
has since been released. A break or failure after staging leaves earlier
registered slots live up to owner destruction.
[Session](../proof/response_walker.rs) · [Staging](../src/files/staged.rs)

Only a callback can break the GNU walk. The first failed read names
its requested spelling. A failed stage names the source of that child.
A rejected replacement uses its enclosing file, if any. Depth exhaustion
identifies the selected include before reading it. A callback error
keeps the caller's own cause. The public rewrite maps a break to
unchanged even if earlier callbacks proposed replacements.
[Stopping rule](../proof/response_walker.rs) · [Public projection](../src/response/replay.rs)

A successful rewrite stages every child subtree containing a callback
replacement. The chronological law ties the field encoder's accepted input to
that stage’s exact procfs path. The public response result keeps the backing
owner, and the pinned C-locale lexer applied to its bytes yields the edited
arguments of that child in order. For a completed rewrite, Verus proves that
expanding the actual edited argv yields the accepted callback replacements and
preserved words in callback order. This includes when there were no edits. At
each unchanged include occurrence, replay reopens the original bytes. At a
staged occurrence, replay resolves the exact procfs name to its retained image.

All four operations use the same session for a supplied syntax. Its grouping,
field scanning and field encoding calls can change unrelated descriptors.
The next operation uses the table at the return of the recorded call, even
on failure. The following rules also apply to a custom syntax.

- A failed lookup or read skips decoding. The reader closes its own file
  before decoding. Only a successful decode reaches preparation. The walk
  records both replies and any partial preparation. One table observation
  suffices at the end because the library uses no descriptor between them.
- A replacement transfers the offered owners before validation. NUL in the
  prefix or replacement rejects without a grammar call. Otherwise the syntax
  sees their concatenation once. Its actual verdict settles this word before
  any further operation.
- For a changed child, the syntax sees each completed word in order through
  the first refusal. Refusal skips encoding and storage. Complete acceptance
  leads to one encoding, even for an empty list. The observation records
  how many checks ran and the image, if any. Storage starts in the table
  left by that interval. A newly occupied slot is unavailable for allocation.

Retained slots remain occupied and private registrations keep their bindings
and flags across these calls and the destruction of syntax and callback.
The built-in GNU grammar leaves the table unchanged. A custom grammar
supplies the meaning of its replies. Any error returned by an operation
takes precedence over a deferred failure to rebase. Such a failure matters
only if that same frame finishes with changes. Refusing to spell a staged
child's new path fails immediately.

The concrete GNU session certifies the grouping, field bounds, decoding,
preparation and encoding of the occurrence history it produced. The replay
proof derives replacement admission from the actual validation call. It
assumes a C-locale consumer that can receive the argv as C strings, returning
primitive operations, stable bytes for unchanged includes and procfs lookup of
each retained staged descriptor. The borrowed and owned root argv projection
follows the pinned standard-library clone and publication branches.
[Publication law](../src/response/chronology.rs) · [Concrete GNU session](../proof/response_walker.rs) · [GNU replay](../proof/gnu_expansion.rs)

For a completed rewrite with edits, the installed-child theorem uses the
argv after its first word and the descriptor table of that same image. Every
reached staged spelling still names the response owner's open file
description after its successful hook and exec. A successful procfs reopen
creates a fresh description of the same object. The native regular reader
uses the newly opened descriptor for its identity sample, read and close.
The GNU expansion over successful child reads therefore gives the edited
words in order. The theorem assumes that later hooks preserve each staged
slot, the child leaves that slot live until its procfs lookup, permissions
allow reopening, and the staged object and unchanged inputs supply stable
bytes. The [fork projection](../proof/launch_channel.rs) supplies the
installed table to [prepared_install](../proof/response_walker.rs). The
GNU walk records the actual staging table after each editor return. A
callback may change unrelated descriptors. It must leave earlier internal
stages live with their original descriptions and close-on-exec bits.
Caller-owned files and interference between separate APIs remain external.
[Installed replay](../proof/gnu_expansion.rs) · [Pinned exec image](../proof/exec_runtime.rs) · [Linux procfs descriptor links](https://github.com/torvalds/linux/blob/master/fs/proc/fd.c) · [Linux open(2)](https://man7.org/linux/man-pages/man2/open.2.html)

## File descriptors and ownership

Track a descriptor by its process, slot, and current lifetime. The slot holds
an open file description and per-descriptor flags such as `FD_CLOEXEC`. An
open file description carries the offset and references the file. Duplicated
descriptors can share that description while retaining separate descriptor
flags. Closing and reusing a slot changes what the number refers to. A
`/proc/self/fd/N` path resolves a slot in the process opening it.
[Linux open](https://man7.org/linux/man-pages/man2/open.2.html)
[Linux dup](https://man7.org/linux/man-pages/man2/dup.2.html)
[Linux procfs descriptors](https://man7.org/linux/man-pages/man5/proc_pid_fd.5.html)

Command-scoped staging retains a close-on-exec descriptor above stderr,
duplicating a low descriptor with `F_DUPFD_CLOEXEC` when needed. Each
prepared command captures its own vector of `Arc<File>` owners for the
staged slots. Dropping the originating tool or a sibling command leaves
those owners live. The last owner releases the slot. This relies on Rust
I/O safety, including the obligation of unsafe code to respect owned slots.
[Registration](../src/files/staged.rs) [Rust I/O safety](https://doc.rust-lang.org/std/io/index.html#io-safety)
[Rust Arc](https://doc.rust-lang.org/std/sync/struct.Arc.html)

### Anonymous input failures

A `StoreError` reports an operation and its original error. The descriptor
history starts at the storage request, after any callbacks. The file’s
positioned writes belong to the new open file description.

| Operation | Descriptor history through return | Writes before release |
| --- | --- | --- |
| `Create` | Failed `memfd_create` | None |
| `Write` | Create, then close the new slot | The last request starts at the first missing byte. It returned zero or failed with a non-interruption error. |
| `Duplicate` | Create, failed `F_DUPFD_CLOEXEC` with minimum 3, then close the new slot | A staged image is complete. A reserved writer is still empty. |

A close attempt releases the slot under the Linux contract. Its own error
cannot replace the storage failure. The earlier owners survive and the
descriptor table returns to its state at this request. No such restoration
is promised for an editor or encoder’s own changes.

Response staging writes to an empty close-on-exec memfd at offset zero.
The same positioned-write law covers overwriting a known artifact extent
and growing a buffered anonymous file. Each positive write commits the
reported prefix of the remaining encoded bytes. An interrupted write
retries that suffix and offset. Zero progress yields `WriteZero` and a
terminal OS error retains its errno. If the candidate is below slot
three, duplication keeps its open file description, bytes and offset.
The original slot is released after registering the duplicate. A failed
duplication releases the original slot and leaves the owner sequence intact.
[Native staging](../proof/response_stage.rs) [Positioned write](../proof/artifact_exact_write.rs)
[Linux response fixture](../nix/tests/response.py)

### Retained owners and command hooks

The response owner checks distinguish returning a path from transferring
the allocation that keeps that path usable. At the public rewrite boundary
they observe two real Rust reference counts for modeled file owners through
callback acceptance, break, failure and destruction of the returned arguments.
The Linux descriptor and process fixtures observe the actual slots.
[Bounded public response checks](../proof/response_owners.rs)

The installed hook arms cleanup before its first `F_SETFD`. It clears
close-on-exec on each captured file in order and returns the first error.
With a spawned child, the child's flag changes and hook state are private
to that process. The parent can reuse the same command or drop it. With
in-place exec, the flags change in the calling process. On failure,
`Tool::exec` copies the returned command's displayed program bytes before
consuming that command. The same whole `io::Error` reaches the wrapper
formatter, even if it contains a payload without a Linux errno. The `SIGPIPE`
guard and stderr lock follow destruction. The diagnostic therefore uses the
descriptor 2 binding left by the command and earlier effects. A custom hook
or destructor can have arbitrary allowed effects before that point. The
return condition assumes that they return, and the write law assumes that
formatting returns with stable descriptor and signal ownership during the
report. An armed hook attempts to set close-on-exec on every
captured file, even after partial setup. A caller using the raw Unix
`CommandExt::exec` retains the command on failure and must drop it for this
cleanup to run. An unused hook has no flag changes to restore.
[Verified flag pass](../src/files/inheritance.rs) [Installed hook](../src/files/hook.rs)
[Rust CommandExt](https://doc.rust-lang.org/std/os/unix/process/trait.CommandExt.html)
[Linux fork](https://man7.org/linux/man-pages/man2/fork.2.html)
[Linux descriptor flags](https://man7.org/linux/man-pages/man2/F_SETFD.2const.html)

Opening a regular file first observes the pathname's type, then opens that
pathname read-only with NOCTTY, NONBLOCK and CLOEXEC and verifies the type on
the returned descriptor. A successful result owns that descriptor and carries
the metadata sampled on it. If the pathname rebound between its first status
check and open, success can name a different regular file. A descriptor status
failure or nonregular type after open releases the descriptor. The original
lookup, open or status error survives. A nonregular type produces the library's
rejection. Open retries only EINTR. The pathname and its resolved symlinks
follow Linux namespace semantics.
[Public file proof](../proof/public_files.rs) [Native regular-open refinement](../proof/response_open.rs)

The public descriptor path is the literal procfs descriptor prefix followed
by the canonical decimal slot of the live file. The string contains those
ASCII bytes exactly. Keeping a path string alone does not pin the descriptor.
A caller keeps its owner live in the process that resolves the path. The
anonymous file operation transfers one empty zero-offset close-on-exec
description or returns the original creation error. For the supplied name,
`memfd_create` changes the descriptor table only on success. The returned
slot was vacant and the new description differs from every live one.
The duplication starts with this new table. It can fail even when
creation succeeded. [Creation and duplication](../proof/response_stage.rs)

Reserving a staged input leaves prior owners in order. It returns the
original new writer and appends a distinct slot above stderr for the same
description. Both slots start close-on-exec with offset zero. The path names
the appended slot, and a positioned write through the writer leaves the
shared cursor unchanged. A failed duplicate releases that writer, restores
the initial table and retains no new owner. The operation tag distinguishes
this failure from a failed create even when both return the same errno.

A staged rewrite starts with one descriptor table. The read restores it
before the wrapper calls the editor with the complete input or drops the
unused editor on read failure. These are distinct events. The caller’s
code, including captured destructors, may alter unrelated slots and flags.
It must respect live file ownership. The proof records the resulting
table. It requires no purity assumption.

Read and editor failures retain the original cause. An editor decline
returns no path. These outcomes keep all prior owners and skip storage.
A replacement uses the same public store as a direct stage. Its new slot
must be free in the table left by the editor. A store failure retires the
temporary owner and restores that table, including any new descriptor
left open by the editor. Linux supplies fresh slots, shared descriptions
on duplication and truthful file replies.
[Public file proof](../proof/public_files.rs) · [Storage law](../src/files/staged.rs)

The [compiler check](../nix/tests/editor-unwind.py) follows the unwind
edges of the read, unused editor drop, editor call and store. A panicking
read still owns the unused editor. An editor panic releases the input.
A store panic releases the replacement before the input. The abort build
has no unwind continuation. Returning cleanup and Rust’s implementation
of each destructor remain premises.

The Linux descriptor fixture traces the public command path. It checks
`memfd_create(MFD_CLOEXEC)`, the minimum argument to `F_DUPFD_CLOEXEC`,
the shared offset and the order and operands of `F_SETFD`. Injecting an
enable error and a separate restoration error checks both the errno that the
caller receives and the subsequent cleanup attempts. A failed restoration
can leave a live descriptor inheritable until its owner closes it.
[Native descriptor fixture](../nix/tests/descriptor_effects.py)
[Linux memfd](https://man7.org/linux/man-pages/man2/memfd_create.2.html)

On successful exec the model retains the original open file description at
each prepared slot. It assumes later hooks respect the staged slots and no
other thread replaces them or changes their flags during launch. Opening a
staged regular file through its procfs path requires permission and yields a
new open file description with its own offset. Scratch leases follow the
original open file description, whose lock can persist across exec. Before
spawning a supervised command, the wrapper duplicates a supplied lease
once, after configuring the group and before registering the supervisor
hook. Without a lease there is no duplicate request. The returning Linux
request selects the lowest vacant slot above stderr and atomically marks it
close-on-exec. On success the slot names the original open file description,
and one initially disarmed command hook retains that exact slot. The
original and all other bindings remain intact. On failure the descriptor
table and command captures remain as they were at the attempt, the report
retains the original error, and launch skips the supervisor hook and fork.
The request and returned slot or errno extend the same physical descriptor
history used for fork and retirement. Projecting its two slot maps gives
the lease binding law. The raw Rustix syscall uses the lease's slot,
command 1030 and minimum slot 3. If that request fails, the same OS
number must reach both the launch report and its library result, even
when a later attempt to restore the caller's signals fails.
[Native duplicate refinement](../proof/response_stage.rs)

A subsequent successful fork inherits the retained binding in the child.
The child's standard-stream replacement or closure of the original slot
therefore preserves the lock. The lease hook clears close-on-exec only when
reached. This assumes a valid borrowed owner and exclusive mutation of its
binding and of the retained duplicate until fork. Once the child has its
own table, closing the parent's copy does not change the child's binding.
[Linux descriptor duplication](https://man7.org/linux/man-pages/man2/F_DUPFD_CLOEXEC.2const.html)
[Linux execve](https://man7.org/linux/man-pages/man2/execve.2.html)
[Linux flock](https://man7.org/linux/man-pages/man2/flock.2.html)

The caller-state hook and inheritance hook use the same descriptor table
law. The first marks selected standard slots close-on-exec. The second
clears the flag on the staged slots and lease duplicates above stderr.
Both preserve slot bindings. Rust can allocate its private spawn-error
socket in a free standard slot. Marking it preserves the channel on a failed
exec while allowing the same slot to disappear on success. A native
regression leaves two standard slots free, then distinguishes a missing
executable, an error from a later hook, and a vendor that reads a staged
descriptor and exits 127.
[Descriptor composition law](../src/files/inheritance.rs) · [Native regression](../nix/tests/process_lifecycle.py) · [Rust Linux spawn](https://doc.rust-lang.org/src/std/sys/process/unix/unix.rs.html#77-150)

The supervised spawn guard holds every initially closed standard slot with a
close-on-exec placeholder. While it holds them, Rust prepares stdin, stdout,
and stderr in that order. Null stdin opens `/dev/null` read-only. Null stdout
and stderr open it write-only. Each open uses close-on-exec, requests no
creation or truncation, retries an interrupted call with the same operands,
and forwards the first terminal errno. On x86_64 and aarch64, the pinned GNU
route uses `openat(AT_FDCWD, ...)` with the requested access and close-on-exec
bits. Musl uses `open` on x86_64 and `openat(AT_FDCWD, ...)` on aarch64 with
its architecture's large-file bit in addition to the requested flags. Both
routes pass zero as the kernel mode. A successful call adopts the exact
kernel slot. A negative kernel error becomes the corresponding positive
errno, and Rust retries only `EINTR`. Musl repeats the close-on-exec flag
write on success. Its slot is already marked atomically by the initial open.
The law assumes a usable null device, stable Linux descriptor bindings,
returning syscalls, and unmodified thread-local errno between libc and Rust.

Each owned preparation adds a fresh slot above stderr. A pipe adds two distinct
open file descriptions of the same pipe, with opposite directions. Duplication
keeps the original open file description, including the caller's binding. A
failed preparation ends the sequence and drops the previously initialized
endpoint owners in reverse binding order. On an ordinary fork-protocol return,
the parent releases its copies of the prepared child peers. An error also
releases the parent peers and returns the error. Success moves the parent pipe
owners into the returned child. The supervised adapter immediately drops its
captured input writer. Leaving the guard restores the original closed standard
slots and preserves all unrelated descriptors and returned owners. This law
uses Rust's ordinary drop scopes and Linux's single close of a live slot.
On a returning spawn failure the parent descriptor table equals its
prelaunch table. On success it contains exactly that table plus the
returned pipe owners, at distinct slots above stderr. Through supervision,
the wrapper closes any captured input writer before observing the child.
It holds any rejected output peers until it has attempted cleanup of the
same child, then their drops consume exactly those two owners that exist.
[Native stdio ownership](../proof/native_pipes.rs) · [Pinned source](../nix/native-pipes.nix) · [Rust drop scopes](https://doc.rust-lang.org/reference/destructors.html#drop-scopes) · [Linux close](https://man7.org/linux/man-pages/man2/close.2.html)

### Strong owner occurrences

Each response edit starts with an empty collection. The callback can
remove handles or keep its own references. The word result accounts
only for the collection it leaves behind. A replacement moves all those
owners to the retained vector before validation. Otherwise the walker
drops them in order immediately. A retained occurrence for the same file
rules out a last decrement in that drop. Every earlier registered
descriptor therefore survives with its flags unchanged.

The native response history records the return from the editor at the
word's ordinal. A separate event records destruction of the editor after
the final reply, even for an empty walk. These are observations of Rust
scope boundaries. A callback or destructor may affect unrelated slots.
The process presented to the next step includes these effects and the
closes from the preceding release. On successful transfer the caller
receives the owner vector. On every other returning path the walker
releases it after the destructor returns.

For a live staged slot, each entry in an owning vector contributes one
strong occurrence. Moving a prepared argument collection into a tool moves
those occurrences. Each command adds one occurrence per captured entry,
including repeated entries for the same slot. A scratch lease hook owns
its duplicated file directly. Both kinds of hook use the same ordered
flag pass. Only the staged occurrences use an atomic strong count.

A returning clone refers to exactly the old allocation and has no
descriptor-table effect. Removing a nonlast occurrence preserves the slot
and flags. Removing the last occurrence attempts one close of that slot.
An armed hook attempts its flag restoration while the captured occurrences
still exist. These effects apply in the current process and assume stable
slot ownership, successful allocation and returning destructor operations.
Fork creates separate process-local memory and descriptor lifetimes.

On return the command preserves its entire original callback sequence,
including any previously armed hooks. Failed signal setup and failed
duplication append nothing. A spawn attempt appends the unarmed fresh
lease if requested, then the supervisor. The parent drops that sequence
in order and releases configured owned streams afterward, whether or not
the kernel created a child. The child can arm its own copy.

At the private callback the parent makes no restoration requests and
attempts one close. Earlier built-in callbacks preserve its binding.
Given that opaque destructors respect this live owner, the close is on
the duplicated description. A late close error can still occur. The
supervisor and the remaining stream drops cannot reuse the slot, so it
is absent in the final table. By contrast, a later opaque callback can
reuse the number of an already released staged file.

For each decrement, let *local* count this occurrence and every later
occurrence of its slot in the command. Count the unvisited suffix of the
current hook and all later hooks. The prior count in Rust's atomic
modification order includes at least *local*. At the last local occurrence
a prior of one consumes the slot. Any greater prior leaves it live at that
cut. The number of other owners can change between decrements. For example,
two captures of the same slot followed by a third in another hook can
observe counts `[4, 3]` and `[1]` if an outside sibling drops in between.
A sibling that survives that last decrement can itself drop later.

The original scratch descriptor is a separate live Rust owner. It occupies
neither a captured slot nor an owned stream in the supplied command. Only
the fresh duplicate can join that command. Returning caller destructors
must respect the borrowed original, but can change unrelated descriptors
and the path binding. The stable namespace premise applies to the cleanup
interval, starting with the binding then current.

The pinned clone increments the atomic strong count before testing the
previous count against `isize::MAX`. An observed prior count above that
threshold aborts the process and yields no usable occurrence. The lifetime
law assumes the atomic counter cannot wrap while an overflow abort is
pending. Each returning strong drop subtracts one, and only the transition
from one to zero acquires prior release operations before dropping the file.
[Ownership inventory](./verification.md#strong-owner-lifetime) ·
[Rust atomic ordering](https://doc.rust-lang.org/std/sync/atomic/enum.Ordering.html)

## Artifact source offsets

For memory, a successful read selects the requested range of the borrowed
slice. For a file, `Artifact::file(&file)` gets the length and file type from
the borrowed descriptor and rejects append mode. The recorded length bounds
reads and writes. Each positioned write rechecks the open description's flags.
On Linux an ordinary `pwrite` on an append-mode description appends regardless
of its offset. An alias can change those flags between inspection and a write,
including between short writes retried by Rust. The caller must keep the
flags, length and image stable except for the artifact's own edits.
[Artifact adapter](../src/artifact.rs) [Linux pwrite](https://man7.org/linux/man-pages/man2/pread.2.html)
[Shared status flags](https://man7.org/linux/man-pages/man2/F_SETFL.2const.html)

The exact-read proof starts after a representable end offset has been
checked against the recorded size. The pinned standard library caps each
kernel read and sends its offset to `pread64` as a signed 64-bit value.
For the fresh byte vector used by a file read, a zero-length reservation
needs no backing allocation. A count beyond `isize::MAX` cannot make a
valid byte layout. It fails before allocation or file access. An admitted
nonempty reservation requests exactly that many bytes at alignment one.
If it succeeds, the reader initializes and borrows the same allocation.
Successful syscall prefixes must come from the corresponding range of the
same image. A returned failure may leave the current syscall's buffer
suffix unspecified. The library discards that buffer and preserves the
original error, including EOF without an errno. Repeated interruptions
may prevent return. If each attempt returns and only finitely many
consecutive attempts are interrupted, the exact read returns. An acknowledged
nonempty prefix reduces the number of bytes left. An interruption preserves
that number and consumes one of the remaining interruptions before the next
non-interrupted observation. Zero bytes return EOF immediately.
[Exact-read proof](../proof/elf_exact_read.rs) · [Positioned read adapter](../proof/elf_pread.rs) · [Native ABI harness](../proof/positioned_io.rs) · [Rust FileExt](https://doc.rust-lang.org/std/os/unix/fs/trait.FileExt.html#method.read_exact_at)

Linux 6.9 added the per-call `RWF_NOAPPEND` flag for `pwritev2`.
On affected kernels a synchronous write through a backing file could still
append. The borrowed descriptor API therefore keeps its explicit stability
requirement. A new open file description can isolate flag changes, but it
still refers to the same underlying contents and length.
[Linux pwritev2 flags](https://man7.org/linux/man-pages/man2/pwritev2.2.html)
[Upstream backing-file fix](https://github.com/torvalds/linux/commit/afa735786a89bde4959db52f20e3579de54ec740)

The model assumes an ordinary byte-addressable backing file with a meaningful
`st_size`. A regular-file type alone cannot establish that property. For
example, sysfs attribute reads call a producer that supplies bytes on demand.
Buffered prefix semantics also depend on the backing filesystem. FUSE can
select direct I/O even for an open without `O_DIRECT`.
[Linux sysfs attributes](https://docs.kernel.org/filesystems/sysfs.html#reading-writing-attribute-data)
[FUSE I/O modes](https://docs.kernel.org/filesystems/fuse-io.html)

A whole-file rewrite reads the recorded length before calling the editor.
A borrowed slice accepts an equal-length replacement. A successful file
resize updates the recorded length immediately and zero-fills an extension.
A later write failure preserves the resize. A buffered write failure can
commit a prefix. With direct I/O, bytes within the attempted interval may
be inconsistent. In the Linux fixture a four-byte write at offset 3 reaches
a five-byte file-size limit after two bytes. The public adapter reports
`EFBIG`, the two changed bytes survive, and both the file's length and the
descriptor's seek position retain their original values.
[Rewrite contract](../src/artifact/rewrite.rs) [Partial-write fixture](../nix/tests/supervision.py)
[Linux write](https://man7.org/linux/man-pages/man2/write.2.html) [Linux resource limits](https://man7.org/linux/man-pages/man2/getrlimit.2.html)

The pinned `object` library decodes ELF64 little-endian headers, section
names and file ranges. The adapter serves borrowed artifact bytes or reads
the requested metadata from the open file without changing its seek position.
The editor requires an uncompressed section-name table and checks the
selected ranges against other sections and header storage before invoking
any callback. The proof of edit isolation assumes the adapter reports the
metadata decoded by `object` for one stable file image. Each callback sees
its section's bytes from the image at entry. The selection also uses the
original names. In a file with two matching sections, editing the name
table itself could rename the second section and it was still visited.
Changing the table's final NUL made the next edit reject the image.
Returning true
writes the callback's fixed-size buffer back at that section's offset.
The shared positioned-write contract preserves file length and bytes outside
the attempted interval on error. Within it, a buffered write can commit a
prefix and direct I/O can leave bytes inconsistent. The callback driver returns
the original payload I/O error. The exact-write loop preserves previously
acknowledged bytes and retries an interruption at the same offset. The
stronger footprint for a terminal direct I/O failure depends on the extent
attempted by its final syscall. Under the same returning-attempt and finite
consecutive interruption premises as the exact read, the exact write returns.
Zero bytes return `WriteZero` immediately. A resize retries the identical
request only while returning attempts keep reporting interruption. It returns
the first other observation under the same premise.
[Write contract](../src/file_bytes.rs) · [Exact-write proof](../proof/artifact_exact_write.rs) · [Positioned write adapter](../proof/artifact_pwrite.rs)

For thin archives, the magic and size captured at open determine the traversal.
A visit requests each physical header at the cursor left by the previous
header. After a complete scan with selected entries, it requests the exact
nonempty name-table interval once if its buffer is admitted. A reservation
or range failure before the table call leaves just the earlier reader calls.
An ordinary or reference header reserves one more key before deduplication.
This includes repeated keys. A refusal leaves the already read header prefix
and calls no path visitor. On success the insertion needs no further growth
and selects the header exactly when its full 16-byte field is new. Returning
key reservation errors retain the capacity overflow or allocation cause as an
`Other` I/O error. Allocating the boxed cause can abort.
Header and table callbacks receive zero-initialized destination slices.
The table interval lies inside its padded physical member. When the reader
and reservations succeed and the image fits the address width, a failing
visit reports `InvalidData`. A failure after path delivery starts has the
same report. The pinned object reader consults the captured magic and the retained header
and table bytes. The caller promises a consistent image over physical reads
from offset eight onward. Changing the bytes before that offset after open
has no effect on a visit.
The reader answers every in-bounds request covered by the magic bytes, the
name table or any one retained header, plus empty reads. Collection
preserves the strict offset order used by the header binary search.
Every path passed to the visitor is an inline header slice or a complete
table entry at the header's declared index. For a GNU nested member, the
path names its containing archive. The member offset belongs to that separate
file, which the visitor does not read. Layout errors precede thin-path
callbacks. A later invalid name can follow earlier callbacks.
[ELF planner](../src/artifact/elf.rs) [ELF edits](../src/artifact/sections.rs)
[Archive traversal](../src/archive.rs) [Archive slice proofs](../src/archive/index.rs)

Archive normalization checks edit mode before reading the magic, even when
the image would otherwise be a no-op. One successful reservation gives the
plan storage for each selected offset. Read, structural and reservation
failures leave the image unchanged. A later write failure preserves every
completed field and stops further writes. Within the attempted field,
buffered writes can leave a changed prefix and direct I/O can leave
inconsistent bytes. The file length, descriptor slot, open file description,
seek position and close-on-exec flag survive every outcome under the stable
file premise. Successful normalization leaves an empty plan on a second scan.
Returning a boxed `io::Error` assumes the allocation for the error itself
succeeds. A failure while boxing a scan error can abort before any write.
[Public normalization proof](../proof/archive_metadata.rs)
[Archive normal form](../proof/archive_normal_form.rs)

## Scratch directory contents

For either constructor the first terminal error determines the reason
and path. An I/O failure retains that operation's error through stream
destruction and candidate release. An invalid marker name has no effects.
An unsafe directory, invalid marker or unexpected contents is a domain
refusal and carries no invented I/O error. Losing the candidate name
between creation, opening and the locked identity check can cause a
retry. That attempt has to relinquish any candidate it acquired first.
Each returning attempt extends the same descriptor history. It leaves
the original descriptor table intact on failure and adds just the held
candidate on success. This conditional progress claim assumes eventual
completion of the Linux calls and finitely many binding retries.

The final component must be an ordinary nonempty filename. If a preceding
component contains an embedded NUL, anchoring can still determine the
coordinate. The standard-library directory builder then reports invalid input
before a kernel directory request. This failure retains the coordinate and
the original Rust error.

A candidate can enter preparation only after independent descriptor status
samples before and after acquiring its exclusive lock show the required owner
and permissions, and a no-follow lookup of the exact anchored pathname names
the same device and inode as the second descriptor sample. An absent entry or
a different identity retires the candidate and retries acquisition. Any other
lookup errno retires the candidate and is returned as the acquisition error.
A returning pathname lookup preserves the namespace and live descriptor
bindings. Both descriptor samples borrow the exact still-owned slot that
was opened for that candidate. Each success supplies identity, owner and
mode from that sample. The intervening blocking exclusive lock borrows
the same slot and retains the first status observation. A returned lock
error preserves its errno and stops admission before the second sample.
A successful lock excludes competing open descriptions at return. A
conflicting holder at the start can make the operation wait. The identity
comparison refers to the samples. The retained descriptor continues to
name its directory if the pathname later changes.

Each admission preserves the two sample positions around its lock, or
the shorter prefix ending at a refusal or error. Retiring the candidate
leaves this evidence intact even if Linux reuses the slot. Each sample
covers exactly the legacy and extended status requests issued there.
[Admission history](../proof/scratch_acquire.rs) · [Status evidence](../proof/scratch_lease.rs)

Scratch release opens `.` relative to the original live slot. Each
interrupted open leaves that slot and every other binding intact. A success
creates one fresh close-on-exec description of the same directory, and a
terminal error creates no descriptor. Both outcomes close the original
slot once before any cleanup using the reopened owner. A returning close
retires its slot even when Linux reports an error. The destructor discards
that return word, and the descriptor history retains it at the close cut.
The law assumes a live, exclusively owned slot and a returning Linux
operation. The close cut starts at the libc call, after Rust's optional
I/O-safety precheck. Every returning release retains the earlier native
history and the physical descriptor table at each recorded prefix,
including after an admission error or partial removal. Dropping an already
empty lease returns the same history and issues no new operation.

Reopen or independent lock failure ends release before sampling the
new descriptor. After that lock, a sample error reports `Unexamined`
with its original errno. A successful observation fixes the identity for
the subsequent lookup. A later removal, close or warning retains that
sample. The proof uses the same [release evidence](../proof/scratch_public.rs)
for explicit release and Drop. The sample positions are erased at runtime.

The descriptor-relative listing borrows the acquisition's Linux state
for the lifetime of the stream. Opening the retained candidate's procfs
spelling requires the same descriptor table, live slot and inode seen by
the preceding status and lock checks. A failed setup returns the table
to acquisition. On success the cursor records that table without its
temporary descriptor, and destruction returns the state after closing
the temporary descriptor. A successful open through that procfs mount refers
to the same inode through a new close-on-exec open description and a fresh
slot. Stream allocation and iteration use that slot and its recorded inode. Failure at open adds no slot. A returning setup
failure after open closes exactly the slot it obtained, once, and keeps the
setup error even if that close returns an error. The iterator clears errno before
each libc record read and skips `.` and `..`. GNU and musl read the next
buffered entry by its record length and refill the stream only when they reach
the end of the initialized bytes. A zero-length kernel reply or `ENOENT`
ends enumeration. Another kernel error stops the scan with that errno. A
returned name and type come from the same initialized record.

The [read law](../proof/native_readdir.rs) concatenates the records left
in the buffer with the finite sequence still available to the kernel.
A positive refill moves a prefix into the buffer. A returned row consumes
its head. Exhaustion requires an empty suffix. An error can leave a suffix
unread. The [shared iterator](../proof/scratch_acquire.rs) filters the two
dot names and preserves the order of everything else. This also gives a
decreasing count for each of the two loops that use the iterator.

After preparation reaches a returning result, retirement frees that stream’s
allocation and closes its slot before the candidate is returned or discarded.
The remaining descriptor bindings are preserved. The Rust stream destructor
returns on a successful close or `EINTR`. A different `closedir` error can
panic after the directory changes already made.

A no-follow status query observes the supplied pathname or the selected raw
name in the live directory stream. GNU Rust uses that stream’s descriptor
for entry metadata. Musl Rust asks about the byte join of the stream’s
stored root and name. Both preserve the final symlink during observation.
GNU Rust may use its cached `statx` availability, probe it after a failed
query, or fall back to the legacy status request. The initial error
survives when the cache or probe establishes availability. Each query
preserves the namespace and the descriptor and allocation tables.

The marker identity comes from the named entry of this locked listing.
Inspection distinguishes absence from any other error. Creation requests
write access, exclusive creation, close-on-exec and mode `0600`. Each
interruption repeats the same open. A different error ends creation.
Success gives the preparation one temporary descriptor, which can be
zero. The musl flag request follows the pinned open even for zero.
Status samples this descriptor. The wrapper drops it before returning
either the observed metadata or the status error. The created name can
remain after a failed status read or failed validation.

This assumes local [exclusive open](https://man7.org/linux/man-pages/man2/open.2.html)
semantics and [no creation on a failed open](https://man7.org/linux/man-pages/man3/open.3p.html).
The new entry's metadata is stable while privately owned. For the GNU
translation the [kernel link count](https://codebrowser.dev/linux/linux/include/linux/stat.h.html)
fits an unsigned 32-bit field. The proof checks the conversion of that
count and the file type. Owner and size still have to pass validation.
[Marker and receipt refinement](../proof/scratch_acquire.rs) ·
[Pinned open](../nix/native-pipes.nix)

Directory preparation assumes the locked directory remains private, other
writers respect its lease, and a complete scan presents each non-marker
child once. Known types agree with the bound entry. This is a property
of the selected local filesystem under these mutations. In the proof the
initial sequence covers the directory. Each removal consumes the selected
name. Only the residual sequence accounts for the residual directory.
[POSIX](https://man7.org/linux/man-pages/man3/readdir.3p.html) leaves
visibility of added and removed names unspecified.
Acquisition samples owner and permission bits both before and after waiting for the exclusive lock. A change while it waits can prevent preparation. It creates a marker only in an empty unmarked directory and checks the regular-file type, UID, one link and zero size on the descriptor returned by exclusive creation. If that status read or validation fails, the newly created entry can remain. An invalid marker
stops the operation. A valid marker permits removal of each other entry
returned by enumeration. The preparation step acts on that selected entry using the same byte path produced by joining its retained procfs root and observed name.
Both removal branches use the kernel namespace of that live listing. The
procfs handle and the raw component select the child without following its
final symlink. The removal cannot change the containing directory's own
entry or any sibling name. The read cursor and retained descriptor keep
their original ownership through each returning attempt.
Preparation lists the surviving direct children of the locked directory,
excluding the marker. Each directory child carries the surviving paths
relative to that child. A removal changes only the selected child’s
subtree, so every sibling retains the same name, type and relative paths.
Preparation and release use the same subtree law. Successful removal
leaves no entry, and a recursive removal error can leave a remainder of
the original subtree. Destruction acquires an independent lock
and compares the opened directory with its pathname before removing it.
A matching identity and successful independent lock require a removal attempt.
The path must remain bound to that directory through removal. The tree model
requires disjoint subtrees. A bind mount exposing the same directory elsewhere
violates that premise, and unlinking a hard link may change inode metadata
observable through another name. Marker validation excludes NUL before the
first directory mutation.

Removal follows the directory entry held at the matching pathname lookup.
Its coordinate is the resolved entry in the namespace, even when an earlier
component was a symlink. Each child lookup uses the current open directory
and the raw name just read from it. With stable bindings and disjoint
subtrees, that native operand identifies one coordinate inside the selected
subtree. At every returning prefix, a successful removal leaves its selected
name absent and preserves other reachable names. An `ENOENT` reply establishes
that its operand was already absent. Any child removals completed before a
failure remain observable. An exhausted stream may attempt to remove the
directory itself. A failed stream read stops its level before that attempt.
An absent child reported by its removal allows the parent to continue. Under
stable bindings and complete finite enumeration, returning Linux operations
allow the walk to reach its first unrecoverable failure or finish removal.
This describes reachable names. It does not claim that an open file object or
inode metadata elsewhere disappears when an entry is removed.

[Native removal order](../proof/scratch_remove.rs) · [Effects on siblings and descendants](../proof/scratch_tree.rs)
[Marker protocol](../src/scratch/prepare.rs) [Cleanup](../src/scratch/cleanup.rs)

Acquisition checks the marker name before anchoring the path. A failure returns
the attempted path with a reason. `InvalidDirectoryPath` means the input
has no final ordinary name after removing trailing separators. It reports
without resolving a path, acquiring a lock or changing a directory. The
earlier components still use Linux resolution, including earlier symlinks.
A valid relative spelling obtains its base through the same native `getcwd`
adapter as the public path-mapping helper. A valid absolute spelling needs
no working-directory lookup. The lease retains the resulting absolute entry
spelling. Applications can also match `InvalidMarkerName`, `UnsafeDirectory`, `InvalidMarker` or
`UnmarkedContents`.
An operating-system error retains its original value and errno in `Io` and
in the error's source chain. An error while clearing a valid marked directory
can follow earlier successful removals. A directory opened during acquisition
remains live through both status samples, the lock, the path identity check,
and preparation if reached. A rejected or superseded candidate closes before
the next attempt or the returning error. Success transfers that same live
candidate to the returned lease. Creation and opening observe the same
namespace. The `0700` request either succeeds, finds an existing entry or
ends the attempt at the creation error. Only the first two reach open.
A lost binding counts toward the finite retry assumption when that open
finds the name missing, or when the lookup after locking no longer
identifies the candidate and the candidate has been closed. Successful
acquisition requires no decrease. An ordinary error ends the operation.
[Attempt and progress](../proof/scratch_acquire.rs)

This assumes returning descriptor operations and an enumeration that reports every
remaining entry despite removal of already visited entries. Exclusive flock
coordinates cooperating users of the scratch directory. The traversal also
requires directory entries to remain stable against other mutation.
[Acquisition](../src/scratch/acquire.rs) [Public errors](../src/scratch.rs)

A caller can consume a scratch lease explicitly with `release()`. Drop uses
the same release attempt and emits a diagnostic only for `RemovalFailed`.
Taking the stored lease prevents the object's destructor from trying again
after explicit release. Drop on an empty lease makes no observations.

A failed removal keeps its original error. After the release attempt has
retired its reopened descriptor, Drop tries to write one line to the calling
process's current descriptor 2. It formats the original stored path using
Rust's quoted Unix byte spelling, followed by the original error's `Display`
text. The writer result cannot change the removal report. Without a
suppressed `EBADF`, the accepted bytes form a prefix of that line. Rust can
suppress `EBADF` for a fragment and continue. The write leaves the caller's
`SIGPIPE` policy in place. An unblocked default `SIGPIPE` can end the process
on a broken pipe after removal and descriptor retirement but before the
caller's continuation. The returning law assumes the descriptor binding and
the relevant signal and formatter state stay stable during the write.
[Scratch diagnostic refinement](../proof/scratch_diagnostic.rs)

The ordered effects of a returning attempt are relative open of `.` using the
live lease, retirement of the original slot even if that open failed, then
an exclusive nonblocking flock on the newly opened description if there is
one. A successful open preserves the directory identity and gives a fresh
close-on-exec slot for an independent description. A descendant may still
hold the original description through an inherited descriptor. The lock
reply `WouldBlock` reports `InUse`. Other open or flock errors preserve their
original error in `Unexamined`.

After locking, release reads the device and inode from that same reopened
descriptor. It samples the original path without following its final
component and compares the two identities. A missing or mismatched entry
reports `Detached`. A failed descriptor or pathname observation reports
`Unexamined`. On a match, recursive removal receives the same path on the
same native descriptor and namespace state. Its own initial no-follow
status is a second observation. A failure there is a removal failure. Once
the removal call begins, `Removed` confirms success and `RemovalFailed`
keeps the original error and permits a partially removed subtree.

The reopened descriptor is retired after every returning cleanup outcome.
It stays live while cleanup needs its exclusive lock. The lease leaves
unrelated descriptors and entries outside the scoped subtree unchanged
under the native traversal assumptions. The lock relies on Linux's open
file description lifetime and cooperation from other actors. The pathname
authorization relies on a stable binding through removal.
[Release driver](../src/scratch/cleanup.rs) · [Native effects](../proof/scratch_lease.rs)

### Directory streams during recursive removal

Each recursive level first obtains its own directory descriptor. A failed
open acquires no owner. The level borrows that exact slot for `fdopendir`.
On failure, it samples the error before dropping its raw owner. On success,
the live stream inherits ownership of that same slot and exposes its number
as the base for child operations. A child call borrows that base throughout
the call and leaves the enclosing level live. GNU checks the directory mode
and readable status flags, then requires the close-on-exec update before
allocation. Musl checks the path-only flag and directory mode, allocates
storage, and attempts the flag update without checking its result. The
original Rust open requests close-on-exec for both libcs.

A successful open fixes the directory object for the returned slot. The
opened object is the value of the exact entry looked up in the sampled
incoming namespace. For a relative component, its entry key is the
currently live parent's directory object paired with the raw component.
The recursive open uses the same base and exact path bytes on each attempt.
It requests a read-only, close-on-exec directory without following the
final symlink. Returning interruptions acquire no descriptor and are the
only replies that cause another attempt. A terminal error is returned as
observed. Success acquires a fresh slot bound to the opened directory.

The full descriptor table and the live directory bases are views of
the same slots. A slot records its open file description and close-on-exec
bit. A directory slot also records the opened directory object. A new
directory open adds one close-on-exec slot. Adopting it adds one fresh
non-null DIR allocation that stores this slot. The allocation is a different
identity from the slot and does not allocate another descriptor. A failed
adoption adds no allocation and drops the newly opened raw slot once. Its
returned error remains the originally sampled adoption error. Destruction
retires the same DIR allocation and removes its exact slot, leaving the
enclosing level and unrelated descriptors unchanged.

The native descriptor trace keeps a table sample at each observation cut.
Recursive open attempts, the stream's close-on-exec request and raw owner
close append to that trace. Path status, unlink and freeing a DIR allocation
preserve its existing observations and table samples. A named removal that
starts after another operation retains every prior cut. Reusing a descriptor
number in the walk leaves the earlier open-file-description sample intact.

The owner resets the thread's errno before advancing its own cursor. A record
is copied before any child action and keeps the observed type and filename.
Dot entries are skipped. A null return uses the resulting errno to
distinguish exhaustion from error. The last cursor and its allocation are
retired before the parent can return an error or attempt its own removal.
The admitted namespace gives each child coordinate one more component than
its parent. A live parent is within the finite height bound. Its last
record can still require a lookup one level deeper, even if that child
is absent. Further descent requires opening another existing directory.
This recursive walk needs no assumption that all buffered names still
exist. Conditional progress
also requires a finite stream of positive records per opened directory,
including skipped records, and normally returning kernel calls. A buffered
record may refer to an entry already removed by an earlier action.

The initial pathname supplies one native resolution observation for its
original spelling. A later operation derives its entry key from its own
live base sample. Final removal uses the original spelling and enclosing
base after the stream closes.

The successful getdents result describes a chain of records within its
reported byte count. Each record identifies its successor by its own
length. The descriptor's buffer supplies the inode, cursor, length and
type from the ABI field positions, then the name through the first NUL.
The fields and bytes through that NUL are readable under the Linux
buffer contract. The record's alignment padding may be untouched. The
next read can use the same buffer only after this name has been copied.
Linux can advance the open file description's directory position, update
its access time and emit an access notification during this read, including
a read that later reports an error. The namespace and descriptor views
preserve entry bindings and descriptor identities through the read.
[Linux iterator effects](https://github.com/torvalds/linux/blob/master/fs/readdir.c).


A returned entry owns a copy of its NUL-terminated name. The level consumes
that copy as one relative component. The copy and a reference to the same
stream remain live until the child action returns. A later directory read may
reuse libc's buffer. It cannot change the name passed to the child. Dot and
dot-dot entries have no action.

Each returning exit from the child loop consumes its iterator and any
retained entry. Dropping the last stream owner attempts one `closedir` on
the original slot. A completed close consumes the same stream allocation
and slot even when Linux reports an interrupted close. GNU frees the
allocation before closing the slot. musl closes the slot before freeing
the allocation, preserves the close error through the free, and treats
a kernel close interruption as success. The exhausted stream closes before
the final removal of its own name through its parent. A returning error
ends that level after its stream is retired. Completed unlink and directory
removal effects stay in the namespace, in the order reported. The
enclosing level can continue after a child action reports `ENOENT`.

The first close error other than interruption starts a panic after release
of that stream's allocation and slot. A pending return value is lost. The
namespace reflects the same completed traversal prefix, including any
already removed descendants. The panicking level and its ancestors
perform no further traversal operations. In unwind mode each enclosing
level drops the suspended child entry and its name, then the iterator that
still owns its stream. The entry releases its shared occurrence and the
iterator releases the last one. These drops retire streams from inner to
outer. If an ancestor close also panics, cleanup terminates after that
release. If every ancestor close returns, the original panic propagates
out of the traversal. In abort mode no ancestor drop runs. Linux process
teardown may release the remaining slots after abort. Panic hooks, drops
outside the traversal, and other actors supply their own effects.

This law assumes exclusively owned streams, returning scoped native
operations and the selected Rust panic runtime. Completion of unwinding also
assumes panic hooks and allocation cleanup return. Finite enumeration is a
progress premise for the traversal.
[Stream proof inventory](./verification.md#recursive-directory-stream-ownership)

## Publication

A trailing slash or a final `.` or `..` component requires a directory.
That spelling returns `NotPublished(InvalidPath)` before reservation
resolves or inspects the path. This preserves the caller's requested entry
across Rust's path normalization and the final basename-relative rename.
[Linux path resolution](https://man7.org/linux/man-pages/man7/path_resolution.7.html)

For other spellings, reservation resolves and splits the destination, then
checks it before creating the sibling staging directory. The driver chooses
a hidden prefix whose number of leading dots differs from
the destination basename, so no generated suffix can reserve the destination
itself. This assumes lookup in that parent distinguishes leading dots.
The initial lookup fixes the rename mode. An absent destination selects
Linux `RENAME_NOREPLACE`. An existing regular file permits replacement.
An embedded NUL in that pathname returns `EINVAL` at destination inspection,
before a stat or creation syscall.
Reservation requests mode `0700`, retains the returned `TempDir` owner and
places the original basename inside that directory. Each creation attempt
uses the same requested parent and prefix followed by six ASCII alphanumeric
bytes. Each candidate is submitted once as a nonrecursive directory creation
with the requested mode. Rust reports an embedded NUL as `InvalidInput`
before a syscall. Linux applies its namespace, credential and permission
rules to the supplied mode and returns the creation result. The pinned
`tempfile` implementation retries only `AlreadyExists` or `AddrInUse`.
A different error preserves its cause and the attempted pathname in the
contextual I/O error. Tempfile reports the original error kind and displays
the original cause with the pathname. The resulting `io::Error` has no
`raw_os_error`. For a plain kernel error its source chain ends there.
Exhaustion reports the parent after the finite attempt
limit. This progress assumes returning creation calls and allocation.
A successful attempt gives the owner that same absolute pathname. When
Linux resolves the parent and applies a local creation with an isolated
namespace effect, the successful syscall inserts one new directory at
that resolved parent and final component. Its return identifies the
binding in the namespace at that instant. A raw error keeps its original
code and establishes only the reported failure. Dropping the owner
attempts recursive removal of its pathname and ignores the reply.
Attributing that removal to the reserved directory requires continued
binding stability. An unsuccessful cleanup can leave any prefix of the
allowed removal effects.

The producer calls the builder once after reservation returns an owner.
The builder borrows the staged child and leaves its result and current
process state to the next operation. A returning builder can alter
descriptors and the namespace even when it returns an error. Earlier
observations still describe their original points in time. The builder's
return is a checkpoint in that order. Later operations use the state after
the call, and cleanup resolves the retained owner's pathname again. A
returning builder error attempts staging cleanup before dropping the
unused editor. The primary builder error and cleanup result remain
independent.

A reservation failure reports no staging owner. An empty destination
retains the standard library's empty-path cause. A cwd or status failure
retains the original errno. Directory creation failure retains the
attempted path and cause. Exhaustion retains the parent and the distinct
name-exhaustion cause. The no-owner report keeps the same cause produced
by reservation.

If the builder unwinds, Rust drops the reserved path buffers, then the
retained directory owner, then the unused editor. If those destructors
return, the panic continues. A destructor that also panics terminates at
that point in cleanup. With panic abort, the builder panic terminates
without this cleanup. Removal from the owner's destructor remains a
best-effort effect.

On builder success, publication uses the original absolute destination and
staged child. Both have the reserved basename. The staged child's parent
is the directory named by the retained owner.

The no-follow cleanup lookup names the retained absolute pathname.
A successful kernel reply identifies the current binding and its type.
For a stable local namespace whose traversal layout is represented,
cleanup starts from that resolved entry. This permits a replacement
binding. Attributing removal to the originally created directory
requires the earlier binding-stability premise. A failed lookup
preserves its original errno, needs no traversable root and starts no
removal.
[Reservation protocol](../src/output/reservation.rs)
[Filesystem adapter](../src/output.rs) [Native refinement](../proof/native_reservation.rs)

The pinned Unix absolute-path operation reports an empty input before
requesting cwd. A relative spelling anchors at the returned cwd, and a
cwd failure retains its original error. The fold discards repeated
separators and components spelled `.`. It retains every `..` for Linux to
interpret after following any preceding symlink. Exactly two leading
slashes stay in the resolved spelling. Linux treats both `/` and `//` as
the root, so the parent of `//name` is still `/`. Split returns the same
final name as the caller supplied, including non-UTF-8 bytes. Direct
editing retains the original spelling it supplies to Linux. The initial
staged lookup gets the resolved bytes; the final lookup and rename get
the basename relative to the opened parent. Linux applies its pathname
length and traversal rules to each actual operand. The proof assumes
cwd returns an absolute usable spelling and namespace bindings remain
stable where the publication protocol requires it.
[Native cwd](../proof/public_files_cwd.rs) supplies the same target libc
and architecture as the reservation. Relative input that reaches anchoring
uses one completed cwd sample. The sample preserves the Linux requests and
any GNU fallback. Absolute, empty and directory-only input leaves the
observer untouched.
[Path refinement](../proof/path_coordinates.rs) · [Unix path law](../src/unix_path.rs)

Model a pathname as a binding from a directory entry to a file identity.
The wrapper uses device and inode to compare the opened staged file with
the staged entry before rename. It verifies the type and link count and
prepares the artifact on the same descriptor. A changed size or preparation
error skips the callback and ends publication. On success the wrapper runs
the editor, syncs the opened file, and revalidates the staged entry. It opens
the destination parent for reading. A no-follow lookup of the destination
basename, the rename into that basename, and the final directory sync all
use that same descriptor. The shared publication driver derives the parent
and basename bytes from the resolved destination and supplies them directly
to the Linux operations. Under the Unix path-split contract the basename is
one relative component. The adapter opens the parent read-only as a directory,
uses `AT_SYMLINK_NOFOLLOW` for the lookup, and uses `RENAME_NOREPLACE` exactly
for a create-only reservation. The same file object's `sync_all` provides the
final reply. At a returning exit, each successfully opened file has one
owner. The staged owner survives the last publication observation, and the
parent owner survives all operations relative to it. The compiler schedules
one parent close when acquired, followed by one staged close when acquired,
before staging-directory cleanup. Each successful open allocates a vacant
descriptor slot and a fresh open file description. A borrowed operand
addresses the description allocated by its owning open at every syscall
attempt. A returning editor may change unrelated slots and duplicate its
borrowed descriptor. It must preserve the wrapper's slot and its
description. Namespace or storage errors leave the owned slots live.
The pinned Linux `File` destructor submits one close and ignores its reply.
Under the returning libc and Linux close contracts, each close removes
its owned slot even when a late error such as `EINTR` is reported. Aliases
of the same description retain their own slots. Retirement precedes staging
cleanup and preserves the selected publication report.
[Linux open](https://man7.org/linux/man-pages/man2/open.2.html)
· [Linux close](https://man7.org/linux/man-pages/man2/close.2.html)

The descriptor law applies to returning calls with exclusive control of
the owned slots, including across the caller's editor. Other actors may
hold aliases. The native driver composes the table transitions at the
Linux observation points. The supported libc call must reach its syscall
and return to Rust. The pinned Rust library can inspect the slot with
`F_GETFD` before closing when library UB checks are active. This probe
preserves the table and aborts on `EBADF`. The retirement trace projects
the consuming close, with a valid, live slot at the destructor boundary.
[Pinned destructor and compiled scope](../nix/tests/editor-unwind.py)

Retirement is a property of the table at the end of the publication
scope. A later action in the same process can acquire the same numeric
slot with a new description. It leaves the publication observations and
their corresponding table samples intact. A named cleanup on the same
actor starts at that scope boundary and can therefore inherit its table.

The initial destination check uses the resolved path and the current
working directory selector. The final check uses the basename and the
descriptor returned by the parent open. Both preserve the raw error
and treat only `ENOENT` as missing. They classify regularity from the
same Linux mode field used by direct editing. Both the staged descriptor
stat and the staged pathname recheck derive their identity from the
shared stat observation. The native refinement assumes the supplied
NUL-free bytes reach Linux as a C string. Its slot-state samples tie the
directory operand of lookup, rename and sync to the description acquired
by the original directory open. The staged pathname must keep identifying
the edited inode between its recheck and rename.
[Publication driver](../src/output/publication.rs) · [Unix adapter](../src/output.rs)
· [Native observation proof](../proof/native_publication_io.rs)

The public pending value owns the same temporary directory returned by
reservation. Its borrowed path denotes the child obtained by appending
the destination basename to that directory. Reading the path does not
transfer ownership. Consuming the value keeps the directory live through
the last publication observation. A returning operation reports its
publication result and the separate result of closing that same directory.
A failure before reservation reports that no directory owner was obtained.
Dropping an unused value or unwinding invokes best-effort cleanup. For the
producer entry, the directory stays owned during command construction and
supervision. A reservation error skips the builder. A successful
reservation supplies the builder with a borrow of its staged child.
The same directory owner survives a returning command or builder error.
The caller's builder can change the filesystem while it runs. Cleanup
works from the filesystem after those effects and attempts the original
owner's pathname. The owner is released on rejected construction or
supervision and after a publication attempt. A returning builder failure reports that
error at command construction without starting supervision or invoking
the editor. The cleanup report comes from closing the retained directory
on the filesystem left by the builder. On producer rejection, closing the retained
staging owner precedes dropping the uncalled editor. The original
supervision report determines whether publication is attempted. The
publication branch begins in the physical state at completion entry,
with its previous native observations and descriptor samples intact.
For a returning native command, the initial publication view carries
the state after destruction of the supervisor's retained command.
The command's descriptor map and publication's sampled slots are views
of the Linux descriptor table. At this cut the projection from the slots
yields the table in the command's release receipt. Signal restoration
and the child's wait evidence travel in the original report,
independently of this ownership cut.
Both branches report the close of the retained staging owner separately
from the producer or publication outcome. The caller's editor
destructor can observe the filesystem after the attempted removal and make
its own changes. A cleanup failure can leave the directory or
some of its contents. The cleanup report preserves the dependency's
error and leaves the publication status and primary cause intact. The
publication example writes cleanup errors to stderr and takes its exit
or signal behavior from the primary outcome.
For `PendingOutput` and `Tool::publish_output`, attributing the removals
to the original private reservation requires its pathname to keep identifying
that directory until cleanup. The retained `TempDir` owns the pathname and
resolves it at removal. Pinned Rust first asks for status without following
the final link. A status error returns its original errno to the removal caller
with no removal attempted. If status reports a symlink, Rust issues unlink
on the original spelling. With a stable binding through unlink, only the
link can be removed. The target and a former reservation moved elsewhere
remain in place. Other reported entry types take the directory-open path.
The name and its admitted binding must stay stable during a recursive walk.
These effects concern the cleanup attempt and require its calls to return. Ordinary Rust destruction is conditional on control reaching
a drop point. Process death, deliberate leaks and abandoned nonreturning
calls can skip cleanup.

The error's display labels the installation knowledge and, for a pre-rename
I/O failure, identifies the original operation. It delegates error text to the
original cause. The standard error source borrows the original I/O error for
all three I/O-bearing forms. A policy rejection with no I/O cause has no
source. A formatting failure stops at the first failed formatter operation.
[Public publication refinement](../proof/public_publication.rs)

Opening the publication directory submits the parent bytes and uses the
descriptor returned by Linux. Directory open and both syncs repeat the
same request on each returned `EINTR` and report the first other reply.
Rename submits one request and reports its reply. The kernel determines
which directory open identifies, whether rename changed the namespace,
and when successful sync makes its changes durable. Progress assumes each
attempt returns and the unchanged request encounters only finitely many
consecutive returned interruptions. The proof uses a finite bound on the
remaining interruptions as a local decreasing witness. Each request has
its own bound. Production retries until the terminal reply. Durability
uses the platform's file and directory sync guarantees.
[Native syscall refinement](../proof/native_commit.rs)

The domain distinguishes three possible histories for this invocation's
artifact: it was never installed, it was installed with crash durability
unconfirmed, or its installation was durable. The public report describes
the set of histories consistent with the observed replies.

| Observed effects | Public report | Possible histories |
| --- | --- | --- |
| An operation returned an error before rename | `NotPublished(Io(operation, error))` | Never installed |
| A create-only reservation's final lookup sees a regular destination | `NotPublished(DestinationExists)` | Never installed |
| Rename returned an error | `PublicationUnknown(errno)` | All three |
| Rename succeeded and destination-directory sync failed | `PublishedDurabilityUnknown(errno)` | Installed, including possibly durable |
| Rename and destination-directory sync succeeded | `Ok(())` from `publish`, `PublishedDurably` from `publish_output` | Durable under the filesystem's sync guarantees |

Verus proves this equality of possible histories for every trace admitted by
the production driver. A pre-rename I/O error identifies the failed operation,
from resolving the destination through rechecking it just before rename.
Artifact preparation, the editor's own result and the staged-file sync are
distinct observations. Each error retains the original cause. On NFS a server can complete a rename before an
error reaches the client. The driver therefore treats every failed rename
reply as ambiguous, including a racing `RENAME_NOREPLACE` that returned
`EEXIST`. This describes what this invocation established, even if a later
writer changes the destination. [Publication law and implementation](../src/output/publication.rs)

A producer authorizes publication only after the exact zero wait word and
successful restoration. Otherwise `ProducerReturned(report)` contains the
original process report, including the complete terminal status or launch
error and the restoration observations. The staging owner and pending editor
are dropped before that report returns. Applications can distinguish a
failed launch from exit 127, and signal 15 from exit 143. CLI callers
explicitly choose `report.into_cli_status()` to diagnose launch failure or
propagate a signal. [Supervision and reservation](../src/output/reservation.rs)

The source still uses its staged pathname. Its binding and the path to the
intended parent must stay stable until the relevant lookups. For a destination
initially present, another writer can still replace the basename between the
final type check and the replacing rename. An initially absent destination is
protected from overwrite by the kernel's atomic no-replace operation.
[Publication protocol](../src/output/publication.rs)
[Linux rename](https://man7.org/linux/man-pages/man2/rename.2.html)
[Linux fsync](https://man7.org/linux/man-pages/man2/fsync.2.html)

Two reservations made before either rename illustrate the distinction. Starting
with a regular file, both publishers succeeded. The pathname read B after the
second rename, while a descriptor opened after the first still read A. Starting
with an absent name, the winner's entry remains. A contender that observes
the winner in its final check returns `DestinationExists`. If both checks saw
an absent name, the kernel prevents the second installation; its error reply
is reported as `PublicationUnknown`.
Holding the parent descriptor fixes the directory, but Linux rename has no
operand for the expected destination inode. Conditional replacement among
cooperating writers would need a stable lock shared across renames and a
generation check under that lock. The published tujob and CUDA adapters do
not use staged publication. CUDA's direct edits depend on the binding
stability described below. [Linux rename](https://man7.org/linux/man-pages/man2/rename.2.html)

The publisher opens the staged inode after the producer exits. Linux tracks
writeback errors per open file description. On Linux 7.0/aarch64, a private
FUSE filesystem accepted a 4 KiB buffered `pwrite`, failed the subsequent
writeback with `EIO`, and acknowledged every filesystem sync request. The
writer's first `fsync` returned `EIO`. An independent descriptor opened
afterward returned success, as did a retry on the writer. A descriptor held
open since before the write received its own `EIO`. The backing file retained
all 4 KiB of the original bytes. With writeback enabled to succeed, the
same sequence stored all replacement bytes and every sync returned zero.
In a separate run the writer exited zero without checking `fsync`. The
first observer to reopen and sync received the outstanding `EIO`. A
sequential probe of Linux v7.0's `errseq` implementation agreed with both
outcomes.

The wrapper can thus return success after a producer ignored an earlier
error. Content integrity depends on the producer propagating write and
writeback failures. The installer likewise opens the staged copy for sync
after the copy command returns. The publication fixture checks the wrapper
response to file and directory sync errors. Power-loss recovery requires
separate evidence from the filesystem and storage stack.
[Kernel error tracking](https://github.com/torvalds/linux/blob/v7.0/lib/errseq.c)
· [VFS writeback](https://docs.kernel.org/filesystems/vfs.html#handling-errors-during-writeback)
· [Publication fixture](../nix/tests/producer_effects.py)

Six abrupt guest shutdowns tested the replacing-rename sequence on ext4.
Each started with a durable `old-value`, synced a staged `new-value`,
renamed it into the destination directory, and read `new-value` there.
Killing QEMU at that point and remounting the image recovered `old-value`
in all three trials. Killing it after syncing the same destination directory
descriptor passed to `renameat` recovered `new-value` in all three trials.
The guest ran Linux 7.2.12 on x86 KVM with `data=ordered,commit=600` and
default barriers. QEMU 11.1.2 used a private raw virtio-blk disk with
`cache=none,aio=threads`. Each run used a fresh image and a fresh recovery
boot. The host and its backing device kept power throughout.

In a gated Linux experiment, a vendor descendant retained a writable
descriptor across a successful direct edit or staged publication. In all
four combinations of API and initial destination presence, its descriptor
still identified the published inode. The wrapper returned zero and the
edited bytes were correct when inspected. The worker made no later write.
Removing the staging name and syncing the parent therefore leave earlier
write capabilities intact. A snapshot into a fresh inode before editing
would isolate it from those descriptors. Linux `FICLONE` gives a point-in-time
snapshot where supported. On the tested ext4 filesystem it returned
`EOPNOTSUPP`. A streaming copy alone can mix versions during concurrent
writes. Replacing an inode would also change the semantics of CUDA's direct
edits. [Linux file cloning](https://man7.org/linux/man-pages/man2/FICLONE.2const.html)

Direct editing snapshots device, inode, length, modification time and change
time before the producer. The post-producer pathname and the opened file
must both pass type, link-count and version checks before editing. After an
editor error the driver checks the pathname again and attempts unlink only
for the opened identity with a single regular-file link. The open descriptor
keeps its inode live during the lookup and unlink. `DirectEditCause::EditFailed`
preserves the original error and reports one of five cleanup observations. The lookup
found no entry, found an unsuitable or different entry, or failed with an
error. For a matching entry the unlink either succeeded or reported its own
error. These are observations at the time of each call. The Linux guarantee
that the open file stays live rules out inode-number reuse during the comparison.
Removing the intended entry still depends on the pathname binding remaining
stable between lookup and unlink. Close failure returns `DirectEditCause::CloseFailed`
and leaves the pathname in place. A successful unlink
removes a name while existing handles can retain the partially edited inode.
Even a failed read in a whole-file rewrite triggers this cleanup. A successful
resize followed by a failed write can leave both the new length and a written
prefix. Closing the edited file consumes its descriptor owner and issues one
close for that slot. Success ignores the saved errno. Failure samples errno
once. Linux releases an open descriptor even when close reports an error,
including interruption. The wrapper accepts an interrupted close as a
completed release and reports every other failure with its original errno.
The pinned GNU close exposes a raw interruption as an interrupted close.
Musl translates the same raw interruption to success. Both paths consume
the same descriptor once and permit a successful edit report.
On a rejected open identity, a preparation failure or an editor error,
Rust drops the still-owned file once after the last direct operation.
The slot continues to name the opened description through cleanup, including
the unlink reply. A drop error cannot replace the earlier failure.
An explicit close leaves no second owner to drop.
A successful release makes no durability claim.
[Direct-edit protocol](../src/files/direct.rs)
[Linux unlink](https://man7.org/linux/man-pages/man2/unlink.2.html)
[Linux close](https://man7.org/linux/man-pages/man2/close.2.html)

A pathname observation sends the supplied directory and pathname bytes with
`AT_SYMLINK_NOFOLLOW`. Linux resolves the path, including ancestors and
slash-terminated directory prefixes. Only a pathname observation of
`ENOENT` establishes absence. Each successful observation derives type, device, inode,
link count, size, modification time and change time from its one returned
stat buffer. Open asks for an existing read/write file without following the
final symlink. Each interrupted open repeats the request with identical bytes
and flags. The first other reply either returns its error or transfers one
descriptor owner. The inspection requests metadata on that descriptor. An
inspection failure returns its error after the owner attempts one close.
The cleanup unlink submits the original pathname while the edited descriptor
is borrowed. The kernel determines each metadata sample, descriptor
allocation and namespace change. The pathname encoding preserves all
NUL-free bytes through the native call, subject to Linux pathname limits.
[Native stat and open refinement](../proof/native_direct_output.rs)

### Editor panic and owned resources

A panic at the editor boundary preserves the effects already performed by the
editor. An artifact callback can have committed positioned writes before
panicking. For a whole-file rewrite, reading and calling the byte callback
precede resizing and writing. A panic in that byte callback leaves the
wrapper's backing bytes and size as observed at its entry, under the same
exclusive-backing premise as a returned byte edit. A callback's own effects
remain governed by its contract.

If Rust unwinds through a direct edit, the opened descriptor's owner attempts
one close, preceded by a descriptor liveness check if the Rust build enables
that debug check. The ordinary returned-editor-error lookup and unlink are reached
only after an editor result, so the wrapper leaves the output name in place
and has no cleanup report to return. In staged publication, the callback must
return success before file sync, final pathname checks or rename. An unwind
closes the staged file's owner and drops the still-owned private reservation.
Dropping the pinned temporary directory attempts recursive removal of that
directory. Cleanup failure can leave the stage and its edited prefix in place.
The destination is untouched by the publication driver.

With panic abort, the completed prefix remains and runtime abort supplies
process termination. Linux releases the process's descriptor table on death.
Stage removal requires an executing destructor, so an abort can leave the
staging directory. The unwind rule assumes scope cleanup runs to completion
and the callback neither transfers resources outside the supplied borrow nor
modifies the path bindings through another capability. The underlying
filesystem determines the result of each drop's cleanup operation.
[Evidence inventory](./verification.md#editor-panic-and-descriptor-scope)
· [Rust panic strategies](https://doc.rust-lang.org/reference/panic.html#panic-strategy)
· [Rust drop scopes](https://doc.rust-lang.org/reference/destructors.html#drop-scopes)

## Process effects

Before Rust initializes the process, the shim probes descriptors 0 through 2
with `F_GETFD` and queries the SIGPIPE disposition. It retries interrupted
queries. Other descriptor-query failures set the corresponding closed bit,
and a failed signal-action query leaves the ignored bit clear. This describes
what the shim records when Linux supplies an error. During restoration,
success marks the slot close-on-exec and
`EBADF` confirms it is already absent. Any other errno aborts the hook
before the next slot, the signal change or exec. Earlier flags stay set.
They take effect when the kernel replaces the image and remain set if exec
returns an error. The hook makes one flag-setting attempt per selected slot.
[Native startup fixture](../nix/tests/startup_hooks.py)
[Linux descriptor flags](https://man7.org/linux/man-pages/man2/F_GETFD.2const.html)
[Capture and bit encoding](../src/process/caller.rs)
[Native hook](../src/process/invocation.rs)

The source-linked adapter checks the queried slot and command, the null
input and initialized handler returned by the SIGPIPE query, and the
slot and flag passed to restoration. The Linux model permits stale
thread-local errno after success. Only failure gives the adapter
permission to read errno, and a reported failure keeps that value.
Every static entry that reaches Rust retains the ordered query replies
between libc setup and the constructor's return. Each failure carries
its original errno, including every interruption. A failed signal query
has no handler observation. These replies determine the saved byte and
the caller state even when a probe did not determine the inherited state.
The saved state comes from the same atomic byte that pre-main capture
stores. This uses the shim's single initializer before the consuming
load and Rust's relaxed atomic semantics for that ordering.
[Native adapter proof](../proof/native_invocation.rs) · [Source bindings](../nix/native-invocation.nix)

The shim reads the original kernel executable pathname through
`/proc/self/exe`. A lookup fills at most the allocated capacity with a prefix
of the target bytes. A full reply requires a second lookup of the same link
with strictly greater capacity. The first shorter reply is the whole target.
An error ends the sequence with its errno. Progress assumes stable target
bytes, returning lookups, and each required buffer allocation succeeding.
The resolved installed path is absolute. Its final name is an ordinary
nonempty component, and any preceding component is also ordinary. For that
path the vendor address uses the parent obtained by splitting at the last
separator, followed by a dot, the original basename bytes and `-wrapped`.
This includes a wrapper installed directly under `/` and preserves arbitrary
bytes earlier in the pathname. The supported stable-installation case keeps
the executable linked at its reported name during lookup and invocation.
[Resolution proof](../proof/startup_path.rs) · [Linux readlink](https://man7.org/linux/man-pages/man2/readlink.2.html)

The packaged image enters the checked musl `_start`. On aarch64 it uses
fixed linked coordinates. On x86-64 the static PIE first applies its
relative relocations at the Linux load bias and forwards the original
stack pointer through `__dls2`. Verus derives the relocation writes for
an arbitrary table of relative records and the `argv` and `envp`
addresses from the original stack address and argument count. The linked
image supplies exactly one relative relocation for each initializer slot
of the PIE. Each call target is the relocated word at that slot. Libc
prepares TLS and stack protection before calling `_init` and visiting
the linked initializer slots in ascending address order. Verus proves
the call address, function identity and order for any valid aligned
table. The retained `save_invocation` runs once before Rust's standard
descriptor and SIGPIPE initialization.

At ordinary entry, the initial stack supplies `argc` followed by the
argument pointers, one null pointer, and the inherited environment
pointers followed by another null. Each occupied slot names its original
live C string. The capture observes the inherited descriptor table and
SIGPIPE disposition before Rust may change them. Once the runtime enters
the application, the original argument vector supplies all command words
and the original environment address supplies the `execve` operand.
Startup failure may stop this sequence before the application runs.

The release image check compares its loader metadata and every
file-backed load byte to a symbol-bearing build. It checks the entry,
the concrete CRT control and address operands, the loop instructions, and
the unique binding of the registered slot to the capture function. The
initializer targets come from the aarch64 mapped words or the x86-64
ELF relative relocation addends. This bridge relies on Linux providing
the specified mappings, stack and auxiliary vector, the LP64 calling
conventions, valid machine loads, stores and calls, and compiler
conformance outside the checked instruction fragments. The load bias
keeps each image address representable.

At ordinary static entry, the loader supplies the terminated environment
and auxiliary words at their original stack addresses. The credential
profile must equal the values decoded from those words. Setup reports the
auxiliary address, page size and thread result on that same process.
Linux supplies the initial thread ID equal to the process ID. The proof
uses the original auxiliary words before capability masking.
A failed thread-pointer installation ends the CRT prefix at libc setup.
Only a completed installation permits the constructor and Rust handoff.

Libc setup records the original `envp` and locates the auxiliary vector
immediately after its terminating null. The pinned scanner derives each
of its 38 auxiliary slots from the last matching pair before `AT_NULL`,
with zero for an absent tag. The recorded page size is `AT_PAGESZ`. The
ordinary branch uses the copied UID, GID and `AT_SECURE` entries. Its
return bypasses the descriptor probe and repair. The setup keeps the
standard descriptor table, SIGPIPE disposition and linked dispatch words
unchanged under the stated loader, machine and primitive contracts.

The packaged ELF on each architecture has one TLS segment with zero
template bytes, 24 memory bytes and eight-byte alignment. The layout
proof derives disjoint thread control, TLS and vector storage inside
the zero-filled 336-byte runtime object. The 264-byte aarch64 layout
and 248-byte x86-64 layout both take the checked built-in storage branch.
Libc uses the initial stack and private globals for startup bookkeeping
and sets the global and per-thread stack guards. After writing `TPIDR_EL0`,
aarch64 musl walks the original auxiliary vector by pairs to `AT_NULL`.
It masks the unsupported bits in `AT_HWCAP` and `AT_HWCAP2`, replaces
`AT_HWCAP3` and `AT_HWCAP4` with `AT_IGNORE` and zero, and preserves
other pairs. The x86-64 setup leaves the vector alone. It issues
`arch_prctl` with `ARCH_SET_FS` and the thread control address. A negative
FS result stops startup before thread registration or capture.

Both successful setups then call `set_tid_address` with the address of
`__thread_list_lock`. A successful call installs that address and returns
the initial thread ID. An intercepted negative errno leaves the previous
clear-child-TID pointer unchanged. Musl stores the raw reply in `td->tid`
and continues in either case. The proof ends this observation at setup.
Later operations that use a negative stored ID have no success guarantee.
These results assume the specified Linux TLS and registration effects,
valid ELF program headers and auxiliary values, separate writable stack
and TLS storage, terminated program-name bytes, bounded `memset` and
`memcpy`, and compiler preservation of the unchecked local C blocks.
[Libc setup proof](../proof/musl_libc_setup.rs) · [Source selection](../nix/musl-startup.nix) · [Linked-image check](../nix/tests/linked-startup.rs) · [Linux thread pointer](https://man7.org/linux/man-pages/man2/arch_prctl.2.html) · [Linux thread registration](https://man7.org/linux/man-pages/man2/set_tid_address.2.html)

From libc setup returning to entry into the capture, the legacy and
array initializers preserve the three standard slots, the SIGPIPE
disposition and the remaining initializer table. The linked-image check
fixes the exact list of preceding targets. On both architectures `_init`
only uses the stack and `__do_init` tests or sets a private byte. The
unwind registration branch is unreachable because the checked optional
target is zero and no PIE relocation writes that word. On aarch64,
`init_have_lse_atomics` reads `AT_HWCAP` from musl's auxiliary vector and
writes the private LSE flag. The checked lookup can write TLS `errno`
when a key is absent. These instruction paths contain no Linux calls.
They rely on valid separate stack and TLS storage, a valid terminated
auxiliary vector, and the checked libc setup frame. Later constructors
still require the array to remain live and unchanged for the trace
through Rust dispatch.

With equal real and effective user and group IDs and zero `AT_SECURE`,
the capture sees the inherited standard slots and SIGPIPE. Other startup
profiles can repair standard slots before capture. The Linux fixture checks all sixteen
combinations of these inherited slots and SIGPIPE for ordinary startup.
[Static startup proof](../proof/musl_startup.rs) · [Pinned source](../nix/musl-startup.nix) · [Linked-image check](../nix/tests/linked-startup.rs) · [Native startup fixture](../nix/tests/startup_hooks.py) · [Linux auxiliary values](https://man7.org/linux/man-pages/man3/getauxval.3.html)

The ordinary standalone shim forwards an ordered environment of raw byte
strings. Every entry up to the first null pointer reaches the vendor
`execve` in its original position and with its original bytes. This includes
duplicate names, empty entries, strings without an equals sign, and non-UTF-8
bytes. The same vector is used on every attempted vendor transfer. No
normalization or name lookup is part of the standalone invocation. The Linux
ELF loader must install the original sequence as live C strings and a
null-terminated pointer array, and no asynchronous actor may modify that
storage or the libc environment cell during the invocation.
[Linux argument and environment copy](https://github.com/torvalds/linux/blob/master/fs/exec.c)
· [Linux ELF entry stack](https://github.com/torvalds/linux/blob/master/fs/binfmt_elf.c)
· [Linux execve interface](https://man7.org/linux/man-pages/man2/execve.2.html)

After capture and before application entry, Rust can fill absent standard
descriptors using read-write `/dev/null` or a duplicate of an earlier repair.
An occupied standard slot keeps its original open description and descriptor
flags through every repair prefix. Repairs only allocate the lowest free
slot. The poll path retries interruptions and repairs every accurately
reported hole. The fallback checks `F_GETFD` in slot order and repairs
`EBADF` replies. Other fallback query failures can leave an absent slot.
A fatal poll, a failed repair open or failed SIGPIPE installation prevents
application dispatch, with completed descriptor repairs still reflected in
the preceding trace. Rust's handler installation checks the actual
`SIG_ERR` reply. Capture, runtime setup and any overlay use the same
[signal history](../proof/native_invocation.rs). On the returning default path, Rust ignores SIGPIPE,
sets up stack overflow handling, then publishes the argument coordinates.
These steps preserve the inherited environment. Conditional progress requires
finitely many interrupted poll replies and returning kernel operations.
[Linux poll](https://man7.org/linux/man-pages/man2/poll.2.html)
· [Linux open](https://man7.org/linux/man-pages/man2/open.2.html)
· [Linux dup](https://man7.org/linux/man-pages/man2/dup.2.html)
· [Linux alternate signal stack](https://man7.org/linux/man-pages/man2/sigaltstack.2.html)

For the packaged shim, Rust copies the ordered Unix argument bytes until
`argc` or the first null pointer. The kernel-provided array is valid and has
one NUL-terminated string per argument, including strings of length zero.
The proof keeps the pointer and C string validity as primitive contracts.
The reported installed executable is an absolute path in a stable installation.
Its adjacent vendor path takes musl's direct `execve` branch, which passes the
configured argv and inherited environment to the kernel. For an ordinary
absolute path, the preceding PATH lookup makes no selection. The linked
image checks preserve the three incoming operands through the slash branch
and the Linux syscall. A negative kernel return is converted once to the
same errno that Rust observes. A successful transfer has no libc or Rust
return path. The shared builder's
native constructor, argument replacement and append maintain an array of live
C strings with one null terminator. Replacing the first word leaves the program
pathname intact. An empty first word occupies a slot. The builder registers
the captured caller state only when a standard slot or ignored SIGPIPE needs
restoration. The pinned exec loop consumes those captures in order and stops
at the first error. [Command representation](../proof/command_runtime.rs)

The successful-state law assumes ordinary non-secure startup and a
nonprivileged vendor image. An unexpected terminal descriptor probe error
applies the captured closed-slot policy to that slot. A failed SIGPIPE
query leaves the restore-ignored bit clear. The [entry proof](../proof/exec_runtime.rs)
uses the four terminal constructor answers after removing interrupted
attempts. Each successful descriptor query preserves that inherited open
file at its standard number. Every other terminal result leaves that
number absent at image replacement. A successful disposition query
preserves the inherited SIGPIPE setting and an error selects the default.
If only missing slots report EBADF and all other queries succeed, the
original standard streams and disposition are restored.
Secure libc startup can populate absent standard slots before the capture.
Rust and libc startup can abort if they cannot establish their runtime state.
[Argument and exec proof](../proof/exec_runtime.rs) · [Source selection](../nix/process-runtime.nix)

Returning from the packaged shim's Rust main converts its exit byte to the
same C integer through the pinned `ExitCode` and `Termination` functions.
Rust runs its once-only runtime cleanup and claims the exit path before
returning the integer to musl. Cleanup initializes a zero-capacity stdout
writer or attempts to replace the existing one under its lock. The Unix
platform cleanup is empty. Rust's unique-exit guard uses the current
thread's TLS errno address. Musl then claims its exit lock using the
current TID, invokes registered exit handlers, walks the finalizer array in
reverse before calling `_fini`, and runs its C stream cleanup. The linked shim
binds its exit-handler call to an empty stub. C stream cleanup can flush
buffered writes and seek back before unread bytes. The model assumes the
locks, finalizers and streams return for normal exit. A failed or pending
stage preserves the observed prefix. The shutdown history starts at
the linked entry. Fatal initialization and successful replacement add
no normal shutdown operations. Only a returning application appends the
cleanup sequence for its actual exit byte.
[Entry through exit](../proof/exec_runtime.rs) · [Source-linked shutdown](../nix/static-exit.nix) · [Linked operands](../nix/tests/linked-startup.rs)

Musl forwards the same C integer to `exit_group`. For an ordinary accepting
Linux kernel, with no competing group exit or exec, this terminates the
process and its threads. An eligible
reaper receives the normal wait word from that status. The resulting
startup and exec failure wait words are respectively 256 and 32512.
The linked fallback retries the raw thread exit with the same integer only
if the group syscall returns. Syscall denial, externally forced death,
the effects of individual finalizers and pending device writes are outside
the normal completion premise.
[Normal termination proof](../proof/static_exit.rs) · [Linux exit status](https://man7.org/linux/man-pages/man2/_exit.2.html) · [Kernel exit group and wait](https://github.com/torvalds/linux/blob/master/kernel/exit.c#L1067)

Direct exec has a single process identity. Successful exec replaces its
image. A supervised run has a parent and one direct child. The parent
retains the child's handle, chooses the forwarding target and consumes the
terminal wait status. The group choice uses the controlling terminal, the
wrapper's locally visible process group and its standard streams. The
temporary terminal handle closes before the standard-stream probes, even
when opening it reused a closed standard descriptor. A group without a
positive local ID selects a child-led group. The launch driver calls this
choice directly and applies the resulting PGID even to a command that
already requested a different group. It reads output-pipe presence from
the owned child handle after spawn. It forwards to the child PID in a
shared job and the child-led group in a separate job. [Launch adapter](../src/process.rs)
[Public outcomes](./wrappers.md#invocation-semantics)

The launch-group refinement starts with the controlling-terminal open
and the wrapper's local process-group number. The open uses read-only,
close-on-exec and no-controlling-terminal flags. The foreground probe
uses the opened descriptor. An open failure or nonpositive local group
selects a child-led group without consulting the standard streams. A
foreground reply equal to the positive local group selects that shared
group. Otherwise the standard-stream probes address descriptors 2, 0 and 1
in order, stopping at the first positive group. Any positive reply selects
the local shared group. Three absent replies select a child-led group. The
pinned rustix `TIOCGPGRP` adapter treats zero as unsupported and maps
returning failures to absent observations at the selection boundary. The terminal scope preserves every prior descriptor observation. A failed open leaves the
table unchanged. A successful open adds the lowest free slot and retires
that exact owner once, even when the local group is zero or the foreground
probe fails. The standard-stream probes see the restored table. A
returning close error is ignored under Linux's slot-retirement semantics.
The open cut and the raw group replies use the same descriptor history.
The shared std device open derives the GNU and musl request and the
interruption prefix from the fixed read-only terminal options. A returning
local group read can supply zero or a negative value. GNU on AArch64
returns minus one for errors. The other pinned routes return the raw
negative value. Every nonpositive local value selects a child-led group.
The scope assumes returning kernel replies, finite consecutive
interruptions and exclusive ownership of the opened slot. One decision
supplies the command's group argument and the supervision policy. Rust stores that
argument in the command and, if the fork child reaches the group step,
attempts `setpgid(0, argument)`. A successful call joins the selected
group or creates the child-led group whose number is the child's PID.
This assumes a truthful `/dev/tty` binding and that Rust carries the
stored field into the child. Terminal membership can change between
probes, and later command options, caller hooks, or the vendor may move
the child again. A failed group call preserves the previous group and
returns the original error to Rust's spawn branch.
[Native group refinement](../proof/native_group.rs) ·
[Linux controlling terminal](https://man7.org/linux/man-pages/man4/tty.4.html) ·
[Linux group operations](https://man7.org/linux/man-pages/man2/getpgrp.2.html)

The supervised launch reserves each missing standard descriptor before
Rust allocates its command resources. It probes slots 0, 1 and 2 in
order. A returning probe failure other than `EBADF` ends preparation
with that error. Each missing slot receives a temporary close-on-exec
path handle. A failed reservation preserves its error and releases
the previously acquired handles. Rust can attempt spawn only when all
three slots are occupied. Its returning result is preserved, and the
parent releases every temporary handle before supervision or reporting
the failure. Existing standard descriptors keep their bindings and
flags throughout. In the child, remapped descriptors get the redirection
selected by the command, and inherited placeholders close on exec.
This requires exclusive parent descriptor-table mutation during
reservation and spawn. Caller hooks that use descriptor flags to
distinguish a closed slot from a temporary path handle can observe the
reservation. An unexpectedly allocated slot reports a descriptor-table
conflict.

The wrapper's startup and launch probes address the numeric slot with
`fcntl(F_GETFD)`, including when it is closed. A success reports its
current close-on-exec bit and leaves the table unchanged. `EBADF`
establishes absence. At startup the restore hook uses `F_SETFD` with
`FD_CLOEXEC`. Success changes only that bit of the existing slot, and
failure preserves its binding and flags. The wrapper supplies an explicit
third argument of the type read by the pinned libc, a pointer-sized
word on GNU and an unsigned long on musl. The kernel ignores that word
for `F_GETFD`. Both libc routes return the successful kernel word or
store the exact error in the calling thread's errno slot and return −1.
The failure branch reads that slot before making another libc call.

On aarch64, reservation issues one `openat(AT_FDCWD, "/", flags, 0)`
attempt. On x86-64, it issues one `open("/", flags, 0)` attempt. In both
cases the pinned Rustix backend adds the architecture's `O_LARGEFILE`
bit to `O_PATH | O_CLOEXEC`. A returning Linux error leaves the table
unchanged and becomes the same OS error, including `EINTR`. A successful
reply is the lowest free descriptor, bound to the kernel's resolution of
`/` with close-on-exec set. The holder keeps that returned number and
binding until it closes. This assumes a stable, exclusively mutated
descriptor table during the guard.
Each guard probe and reservation preserves earlier descriptor samples.
Releasing a live placeholder removes only its owned slot and retains the
close reply in the native history. If Rust library UB checks are active,
the pinned destructor first probes that slot with `F_GETFD`. The kernel
ignores the unspecified variadic word on that call. The live ownership
premise excludes `EBADF` for the diagnostic, and the close can report a
late error after consuming the slot.
[Launch guard](../src/process/stdio.rs) ·
[Linux descriptor flags](https://man7.org/linux/man-pages/man2/F_GETFD.2const.html) ·
[Linux path handles](https://man7.org/linux/man-pages/man2/open.2.html)

For a successful spawn, the pinned Rust stdio setup uses each command's
specified stream or the inherited default. Each `Stdio::piped()`
requests a close-on-exec pipe. The parent receives the writer for
stdin and the reader for stdout or stderr. The peer to each endpoint
keeps its corresponding child stream in the spawn request. Verus
follows the process identity and the exact parent endpoints into
`Child`. The wrapper takes the stdin writer once and closes that
descriptor before entering supervision. It detects either output pipe
and uses the launch driver's rejection and cleanup path. Existing
file and null redirections provide child descriptors without an implicit
parent pipe. The child can reconfigure its own descriptors in caller
hooks or after exec. Rust's destructor scopes release intermediate
descriptors, with Linux honoring close on the owned slot. A returning
atomic `pipe2(O_CLOEXEC)` either adds the two ordered endpoints of a fresh
pipe or reports its errno with the descriptor table unchanged. The Rust
owners keep the identities of the two slots returned by Linux. Each
operation preserves all earlier descriptor observations.

GNU propagates `ENOSYS`. Musl follows it with `pipe2(0)` on AArch64 and
`pipe()` on x86-64. If this request fails, its errno is returned and the
table stays unchanged. If it succeeds, musl tries `F_SETFD(FD_CLOEXEC)`
on the read end, then on the write end, and returns success regardless
of either result. Each end is marked exactly when its own flag request
succeeds. Rust's pipe owners identify the slots and open descriptions.
The physical table carries each flag through the fork and the child's
standard-stream remapping. Parent retirement still closes the exact
owned description. An unmarked high descriptor that the child leaves
open survives exec. For example, an inherited copy of the stdin writer
can prevent EOF after the parent closes its copy. Hooks may close the
descriptor or change its flag. The wrapper forks after stdio preparation.
An unrelated concurrent fork could observe the fallback's intermediate
unmarked slots. Linux added `pipe2` in 2.6.27.
[Native pipe refinement](../proof/native_pipes.rs) ·
[Linux pipe allocation](https://man7.org/linux/man-pages/man2/pipe2.2.html) ·
[Linux flag update](https://github.com/torvalds/linux/blob/v6.12/fs/fcntl.c#L416-L442) ·
[Linux descriptor close](https://man7.org/linux/man-pages/man2/close.2.html)

Opening `/dev/null` for stdio records each native open and its exact
reply. Each interruption leaves the table unchanged and repeats the same
request. A successful open adds the returned close-on-exec slot. The
pinned musl success branch repeats the flag write on that slot and ignores
its reply. That write preserves the already-set bit and has its own place
in the same history. The Rust owner derives its description from the live
slot after those calls.

Rust prepares each redirection's source before the fork child modifies
its standard streams. An owned source in slot 0, 1 or 2 gets a duplicate
of the same open file description above 2, using `F_DUPFD_CLOEXEC`.
Borrowed sources also get owned duplicates. A pipe endpoint or null
redirection allocates above 2 under the reservation law. Capturing the
sources in advance preserves alias configurations such as exchanging
stdout and stderr. Different preparations can choose different live
slots. Once preparation returns, the fork fixes the selected sources.
For each standard slot, built-in hooks must leave the chosen open file
description in the installed image or preserve the caller's deliberate
closure. The child cannot select another admissible source. This law
assumes the two projections observe one fork of the same memory and
descriptor table. Arbitrary caller hooks can still change bindings.

On success, owned duplication adds the first free slot at or above the
minimum. The new slot shares the original open file description and carries
close-on-exec. Musl repeats the flag write on a successful atomic duplicate.
After `EINVAL`, musl retests with minimum zero. It closes any temporary
copy and returns the original `EINVAL`. If the retest returns `EINVAL`
too, musl tries ordinary duplication. With the implemented Linux commands,
true kernel replies and a stable soft descriptor limit, this second
`EINVAL` establishes a zero limit. Ordinary duplication then returns an
error, which musl propagates. Each returning branch preserves the original
bindings and prior slot samples. If an environment substitutes `EINVAL`
or changes the limit during the retest, an ordinary duplicate can reach
the separately failing flag write.

Before credentials, process-group setup or hooks, the child applies
stdin, stdout and stderr in order. An inherited stream makes no request.
Each interrupted `dup2` retries with the same source and destination.
The first returning non-interruption error retains its errno and the
descriptor table from the successful prefix. A successful distinct
source move installs its open file description with close-on-exec
clear. Linux leaves a valid same-slot move and its flags unchanged.
The guarded launch uses sources above the destinations, so no move
overwrites a later source. At exec, an inherited stream retains the
state it would have had before reservation. A redirected stream
retains the prepared source's description. This assumes truthful
descriptor effects, finite consecutive interruptions, fork preserving
the prepared handles, and no intervening changes to their bindings.
Caller hooks and subsequent executable startup can change descriptor
state.
[Native pipe refinement](../proof/native_pipes.rs) ·
[Linux stdio duplication](https://man7.org/linux/man-pages/man2/dup.2.html) ·
[Linux close-on-exec duplication](https://man7.org/linux/man-pages/man2/F_DUPFD.2const.html)

Keep the supervising thread's signal mask, the process's `SIGCHLD`
disposition, the child's wait status, and observed signals as separate
state. Signal setup captures the old values and attempts rollback if
installing the disposition fails. Restoration attempts both operations in
order and preserves error priority. A restoration failure during pre-exec
returns the error to the spawn protocol. The parent explicitly attempts both
restoration calls on each ordinary post-setup return. The report pairs the
primary outcome with both restoration results. A setup error carries either
an unchanged state or the result of rolling back the mask. Disarming the
guard requires both calls to have returned for the saved pair.
Each reached call extends the same setup history. A failed block ends
before replacing the disposition. A failed disposition install leaves a
rollback attempt for the saved mask. Successful setup records the actual
blocked set before launch. The fork receipt derives its entry mask from
that same observed set. Parent restoration follows the same child's
accounting and precedes the owning command's retirement.

### Parent signal restoration during unwinding

A panic that escapes the launch driver can reach the parent signal guard in
an unwind build. An armed guard takes the saved pair before attempting to
restore its `SIGCHLD` disposition and then its thread signal mask. A
returning error from the disposition call still permits the mask attempt.
The guard discards returning restoration errors and unwinding resumes
without a `RunReport`. An unarmed or already disarmed guard makes no
restoration request. A panic before arming can leave earlier setup effects
in place. A panic during explicit restoration before disarming can leave an
attempt in the observed prefix, and the armed guard starts with the saved
`SIGCHLD` disposition again when cleanup reaches it.

When the supervision call unwinds while the driver still owns the child
handle, its cleanup drops that handle before reaching the signal guard.
The guard's cleanup precedes the owning command's cleanup in `run_command`
and the producer's supervisor. A child handle drop alone supplies no
kill or wait observation. Reaching each cleanup requires that prior
cleanup returns. A nonreturning call can leave only a prefix, including
when Linux enters a handler during mask restoration. A second panic
escaping a cleanup destructor terminates the process. An abort build
has no panic cleanup requirement. The raw signal effects of these
requests use the native signal law.
[Compiler cleanup check](../nix/tests/editor-unwind.py) ·
[Guard refinement](../proof/native_delivery.rs) ·
[Raw signal requests](../proof/native_signals.rs)

### Wait and delivery effects

The waiter can observe no state change, stop, continue, terminal status,
or error. A public exit status is the full word from a consuming wait on
the handle established by fork. The same rule applies to a terminal
status reported during cleanup. Ordinary supervision uses
`WNOHANG | WUNTRACED | WCONTINUED`. Cleanup can obtain the terminal
word from its `WNOHANG` probe or its blocking final wait. Either read
must return the admitted PID and its initialized status. The handle
identity distinguishes successive children that reuse a PID.
A report that leaves the child outstanding or has lost ownership
contains no terminal observation. Child waits, raw synchronous receive
attempts, errno reads, forwarding and job-control effects share one
ordered history. The calling thread retains its raw action and mask
observations across fork admission. A failed initial block ends setup.
A failed SIGCHLD change adds the rollback mask attempt. On successful
setup the history continues through the child's returned wait or cleanup.
A rejected launch goes directly to restoration in this signal history.
Each raw mask or disposition reply supplies the errno on failure and the
requested saved value on success. A musl private unmask can precede the
disposition call. The disposition result comes from that call.

The [caller law](../proof/primary.rs) ranges over every position after
this command starts. Setup and restoration contribute only mask and
action effects. Without an implicit pipe rejection, supervision starts
with a poll. Each ordinary wait interrupted by `EINTR` retries immediately
on the same child with the same flags. A blocking cleanup wait does
likewise. Every error from the one-shot probe becomes `ProbeFailed`,
including `EINTR`. A different errno from an ordinary poll becomes
the primary cause. At the final wait it becomes `WaitFailed`.
No primary poll can skip a terminal
reply or continue past a non-interruption error.
Two adjacent ordinary polls require an interrupted wait or a shared-group
continue repoll that needed no send. Two adjacent raw signal waits require
a musl interruption. A completed, non-interrupted poll of a live child
usually leads to a synchronous receive, possibly after a stop protocol.
A shared continue repoll can instead lead to a send or the next poll.

For a returning spawned session, the absence of both implicit output
pipes and [fatal observations](../proof/primary.rs) is necessary and
sufficient for an ordinary terminal result. The fatal observations are
non-interruption errors in primary waits and receives, and errors in the
stop queue, disposition and single-signal mask operations. A failed
forward or musl's private unmask is outside this set. Setup, cleanup and
final restoration keep their own results.

Each [signal receipt](../proof/native_delivery.rs) uses the same libc
as the admitted child’s parent. Musl repeats the exact raw request
after `EINTR`. GNU returns that interruption and the wrapper reads
errno. Every other failed receipt contributes the corresponding errno
read and ends primary supervision with that cause. Each errno read
in this history follows a failed receive or a failed job-control syscall.
Linux supplies the raw result and initializes the status for a positive
wait result and siginfo for a positive receipt.

The [routing law](../proof/routing.rs) matches ordinary sends to
the successful `rt_sigtimedwait` that selected the signal. It checks
the request, watched set, original number and kernel origin code.
A received `SIGCHLD` or an interrupted wait creates no send. In a shared
job, kernel `SIGINT`, `SIGQUIT`, `SIGTSTP`, `SIGTTIN` and `SIGTTOU` rely
on terminal group delivery. A shared `SIGCONT` adds one child repoll,
including any interruption retries, before the forwarding decision.
The wrapper skips user `SIGCONT` without an outstanding stop in that job.
In a separate job the group address is the negative child PID. The
reserved address −1 yields no attempt. A failed send leaves its raw reply
in the history and does not end supervision.

The only other send to a process in this history is the cleanup `SIGKILL`
to the direct child after a nonterminal probe. On ownership loss the
wrapper performs no further child cleanup. Linux supplies truthful
initialized wait and signal replies and exclusive reaping.

A matching job-control stop installs the default action for that one signal.
It samples the process and calling thread identities, queues the selected
signal to that exact thread through Linux `tgkill`, and unblocks it only if
queuing succeeded. The first failed identity or send call supplies the
operation error. A filter denying `getpid`, `gettid` or `tgkill` can
therefore cause a returning stop failure. These calls leave the thread's
signal mask alone. During job control, SIGCHLD stays blocked with its
default disposition, and other stop operations preserve any pending
child notification until the synchronous receiver consumes it.
[Linux thread identity](https://man7.org/linux/man-pages/man2/gettid.2.html) · [Linux thread signal](https://man7.org/linux/man-pages/man2/tgkill.2.html)

A failed default install preserves the signal mask. After a successful
install, every returning path attempts to reblock the signal and restore
the saved action. An explicit unblock or reblock affects only the selected
bit on success and preserves the mask on failure. When restoration returns,
the selected signal is blocked exactly when reblocking succeeded
or when it was blocked on entry and queuing or unblocking failed. Musl's
disposition restoration can unblock its reserved signals 33 and 34 while
preserving the selected bit. A failed disposition restoration
identifies the affected signal and preserves the first earlier error, if
any. Otherwise the first operation error propagates.

A terminal wait status has a separate protocol. An exit code returns directly. For a signal death the wrapper
attempts to reset that signal to its default disposition. GNU uses a
singleton handler mask and reads the selected `siginterrupt` bit to choose
`SA_RESTART`. Musl uses an empty mask with `SA_RESTART`. Both request the
old action and pass the architecture-specific kernel action across the
same native boundary as supervision. A returning rejection preserves the
disposition. Both libcs request an all-signal block, acquire their abort
lock, change the `SIGABRT` disposition, release the lock and restore the saved mask. This
path runs only for `SIGABRT`. Its mask restoration can settle an eligible
pending occurrence before the wrapper reaches singleton admission.
At an admitted raw disposition change, Linux removes a pending occurrence
of a newly ignored signal. Its default-ignore class is `SIGCHLD`,
`SIGCONT`, `SIGURG` and `SIGWINCH` for both target architectures. `SIGKILL`
and `SIGSTOP` reject a request to install a disposition. The syscall-time
pending sample is distinct from the pending set observed after return. A
continuously blocked occurrence must be present in the pre-change
sample and, if it survives the disposition change, remains pending up
to unblock. This requires exclusive receipt and no external cancellation,
including replacement of a stop by a continue or vice versa.
Each private block saves the unfiltered kernel mask and each private
restore uses that exact word with no output buffer. The raw history must
place both operations around the protected action or send. These libc
helpers ignore errors. A failed private restore retains the full temporary
mask, including unrelated blocked signals. A successful send can then
remain pending. Valid storage and a successful private save are required
because a failed save need not initialize the word the helper restores. Returning lock operations require stable ownership.
The observation summarizes delivery of the selected
signal at each reached mask or send boundary. Its libc must admit the number
to a singleton set before applying that set or raising the
signal. A raw wait word can name a number from 1 through 126. GNU libc
rejects 32, 33 and numbers above 64. Musl also rejects 34. In particular,
musl `raise` can otherwise send one of its reserved signals even when
`signal` and `sigaddset` rejected that number. Rejection returns `128 + n`
without a mask application or a raise. An admitted request still reaches
raise after a returning mask error.

The explicit singleton unblock requests no saved mask. Its eight-byte
kernel argument names just the admitted number. Success removes only
that number from the calling thread's mask. A raw error preserves the
mask. Delivery uses the pending set sampled at the kernel effect, including
an occurrence arriving since reset. A blocked occurrence survives to
that sample under exclusive receipt without an intervening purge. A failed
unblock can leave the number blocked and allow another occurrence to
arrive after the sample. If delivery terminates the process before the
unblock returns, raise is never reached. No returning propagation
history can include a successful mask change exposing a sampled pending
signal whose installed action terminates the caller. This applies at
the private restore after reset, the public unblock and the private
restore after a send. An error at any other stage cannot excuse such
an observation. GNU libc uses `tgkill` with the
calling process and thread IDs. Musl temporarily blocks application
signals, uses `tkill` with the calling thread ID, and attempts to restore the saved
mask. Each returning send leaves one raw reply. Zero acknowledges a
send to that thread. A negative errno leaves the selected delivery
unrequested, even though the wrapper can return the same fallback byte.
The GNU identity queries must report the calling thread and process,
and the musl thread record must hold the current TID. On either path a
stopped process can return only after resumption.
SIGKILL and SIGSTOP ignore disposition changes and cannot be blocked.
The selected-signal law assumes an ordinary untraced process and stable
ownership of its disposition and calling-thread mask. It accounts for
expected job-control eligibility and returning operations. Asynchronous activity, handler changes to the modeled
state, or interruption of the process can affect which prefix returns.
The numeric return deliberately discards the libc errors. Its Kani ABI
harness checks the singleton buffer through admission, required call
operands, returning failures and the post-rejection early return.
[Wait decoder](../src/process/child.rs) · [Exit protocol](../src/process/completion.rs) ·
[Native signal refinement](../proof/native_exit_signal.rs) · [Kani ABI](../proof/exit_status.rs) ·
[Linux delivery](https://man7.org/linux/man-pages/man7/signal.7.html) · [Linux thread signal](https://man7.org/linux/man-pages/man2/tgkill.2.html)

The library standalone entry uses the entire target of `/proc/self/exe`
or returns the error from its first failed read. A full buffer is
inconclusive even when its size equals the target length. Each such
observation must contain the corresponding target prefix and requires
another read with greater capacity. This progress
argument requires a stable finite link target below the allocation limit
and successful growth. Launcher mode resolves its operand without this
lookup, even when the operand is missing.

For library invocations, launcher admission, inferred tool names and
diagnostic labels must use the same Unix file name for the same original
bytes. A named executable uses its parent directory. If the name or parent
is absent, the original path is the directory for any explicit tool name.
The [shared Unix cursor](../proof/path_coordinates.rs) keeps a leading
slash or initial dot and every normal or parent component. Its two
rightmost significant boundaries determine the name and directory.
For `/bin/./tool/.` they give `tool` and `/bin`. For `./tool` the directory
is `.`. A final `..` has no name. No symlink lookup occurs in this selection.

A returning `wrapper_main` failure attempts one line on the stderr
description live when it acquires the lock. The requested text is the
lossy label, ` wrapper: error: `, the original error's Display bytes and
one newline. The write follows the same fragment and failure law as
the report projection below. A callback can replace or close stderr
before returning. The lock observation supplies the current writer,
including its prior write history. Success adds no acquisition to this
invocation's reporting history. A returning failure adds exactly one.
[Library return law](../proof/library_entry.rs)

The report's CLI projection keeps an original setup or supervision error. A
restoration error becomes the returned error only if the child returned the
zero wait word. A reported launch failure attempts one stderr diagnostic with
the original launch error and returns 127 when the write attempt returns.
The requested bytes are the launch prefix, the original error's Display
bytes and a newline. Ordinary writer failure can leave a prefix. A missing
fragment followed by later text requires a suppressed EBADF on a write in
this very attempt. An ordinary returning failure requires a last failed
write or a zero-progress reply. The CLI ignores the write result.
Any other child result uses
the exact wait word for the separate exit protocol. This projection is used
after the caller obtains the complete report and releases its resources.

`run_then` supervises the given command with the optional lease borrowed
from its scratch owner. A launch failure attempts one diagnostic with the
logical tool name, the program from that still-owned command and the original
launch error. The diagnostic precedes command destruction, even when parent
signal restoration also fails. Other outcomes make no launch diagnostic.
`run_command` shares the supervision and destruction path with diagnostics
disabled. Both public output helpers pass the silent choice through the
[common gate](../nix/public-producer.nix). The diagnostic uses the calling parent's current descriptor 2, even
when the command configures a different child stderr. The pinned writer
retains the accepted bytes of each returning write on that description.
Without a suppressed `EBADF`, accepted bytes form a prefix of the diagnostic
and success delivers the entire line. Rust may suppress `EBADF` for a
formatter fragment and continue with the next one, so accepted bytes can
then omit the unwritten suffix of that fragment. For every such failure,
insert the remaining formatter buffer at that point in the accepted byte
stream. The result must be a prefix of the requested diagnostic, and the
entire diagnostic on reported write success. This law also applies when
several fragments fail or a later ordinary error ends the attempt. The
buffer here is the Rust slice before the syscall count limit applies.

The diagnostics leave the caller's `SIGPIPE` policy in place. In the
ordinary untraced Linux scope, a nonempty pipe write that reaches a
readerless check generates `SIGPIPE` for the writing thread. The kernel
effect is zero accepted bytes with `EPIPE`, or a positive count smaller
than the offered count if readers disappear after a partial write. With
an unblocked default disposition stable through delivery, the signal
terminates the process before userspace receives the write result. No
libc errno read, later formatter fragment or Rust unwind follows in the
calling thread. The diagnostic prefix consists of the accepted bytes of
the earlier attempts and the accepted bytes, if any, of that final write.
The terminal call records the kernel effect, while the returning writer
records only calls that returned to Rust. Blocked, ignored and
state-preserving handled signals admit the returning law. Standalone
forwarding requires its explicit `SIGPIPE` guard.
[Linux write](https://man7.org/linux/man-pages/man2/write.2.html) ·
[Linux signals](https://man7.org/linux/man-pages/man7/signal.7.html) ·
[Pipe write implementation](https://git.kernel.org/pub/scm/linux/kernel/git/torvalds/linux.git/tree/fs/pipe.c?h=v7.3) ·
[Writer refinement](../proof/native_diagnostic.rs) · [Terminal cut](../proof/diagnostic_exit.rs)

At a fatal launch diagnostic, the supervision report and restoration
attempts have occurred while the original command is still owned. Its
destruction and any scratch or callback retirement lie after the write.
A fatal scratch warning follows command destruction, the actual failed
removal attempt, and retirement of the original lease and reopened
descriptor. A setup or supervision error, or a restoration error after a
zero status, can already have destroyed the unused callback. On other
reports the unused callback is still owned at the warning. No callback
invocation, status propagation or later callback destruction follows
either fatal diagnostic. Process exit may close remaining descriptors
through Linux.
[Parent owner order](../nix/tests/editor-unwind.py) · [Completion cuts](../src/process/producer.rs) ·
[Scratch lease cut](../proof/scratch_public.rs)

The command retires before either the scratch owner or the callback is
consumed. Setup and supervision errors discard the callback before releasing
scratch. A restoration error after an exact zero wait word has the same
order. Other declines release scratch before discarding the callback and
projecting the report. Exact zero with successful restoration releases
scratch before invoking the callback once, and returns the callback's error
or zero. This order permits the caller's destructor and callback to observe
which prior resources have been released. [Public producer refinement](../proof/public_producer.rs)

`edit_output` snapshots the command's configured working directory before
passing the command to the producer. It
prefixes a nonempty relative output with that directory and retains every
component byte. An empty path, an absolute path or a command without a
configured directory keeps the original spelling. That same path labels an
error and is used for preflight, later lookup and cleanup. A failed preflight
prevents command launch. Only exact child success and complete restoration
authorize the direct editor.

| Linux observation | Input to the verified loop |
| --- | --- |
| `waitpid(child_pid, WNOHANG \| WUNTRACED \| WCONTINUED)` | No status gives `Unchanged`. The returned PID must match the requested child. A mismatched PID or unknown wait encoding produces `InvalidData`. A recognized raw word gives stopped, continued or the exact terminal status. The adapter retries `EINTR`. |
| `sigwaitinfo` returns an error | The native receipt decoder consults errno only on a negative return. `EINTR` requests another poll. Every other error propagates unchanged. A successful return permits reading `si_code` for a recognized number. Kani checks the boundary against the Linux ABI model, and Verus checks how the supervisor uses the classified delivery. [Receipt decoder](../src/process.rs) · [Classification](../src/process/supervision.rs) |
| `sigwaitinfo` returns `SIGCHLD` | No signal to forward. The loop polls the child again. A `SIGCHLD` notification alone supplies neither the child's identity nor its exit status. |
| `sigwaitinfo` returns a watched signal | The watched signal table classifies job-control stops, continue, terminal interrupts and other deliveries. The shared-group loop skips forwarding kernel-originated `INT`, `QUIT`, `TSTP`, `TTIN` and `TTOU`. Kernel-originated `HUP` and `CONT` can target the session leader alone and are forwarded even if the child may also have received them. |
| Sending a forwarded signal returns | The native adapter attempts one `kill(child_pid, signal)` for the child or one `kill(-child_pid, signal)` for its group. A group address that would encode the Linux broadcast sentinel `-1` is skipped. The adapter keeps the attempt independent of the supervision result by discarding the send result. |

The source-linked wait proof checks the actual poll adapter and pinned
rustix against the positive owned PID, all three flags, a fresh status slot
and null `rusage`. A zero return leaves the slot unread. A positive return
supplies the matching PID and exact status word. Each negative return
supplies its original errno. Only `EINTR` retries, and every attempt keeps
the same PID and flags. Under exclusive reaping, a successful kernel wait
sample at or after the child's waitability point reports its exact terminal
word. A nonterminal sample precedes that point. In both supervision and
cleanup, a consuming sample belongs to this run, at or after waitability
and strictly before control returns to the caller. Linux supplies the
sample and status initialization. Every returning wait attempt advances
the schedule, including an interruption. The [caller law](../proof/primary.rs)
orders all wait samples strictly within the half-open interval from
child admission to the end of supervision. That includes a cleanup
probe and every retry. The schedule orders observations without
assigning elapsed time to them. Until waitability that advance
alone bounds retries. From waitability each run of retried interruptions
must be finite. For a fixed sequence of replies, the [decreasing rank](../proof/native_wait.rs)
exists exactly when some reply differs from `EINTR`. A decisive error
suffices. This gives no fixed retry limit. The same argument covers
[internal musl receives](../proof/native_delivery.rs). Once a wait has
sampled a waitable child, no subsequent receive, stop protocol or send
can occur before child release. The one-shot cleanup probe reports its
first interruption and requires no retry assumption. A failed probe or
final wait carries the errno from the returning attempt. Neither failure
requires that the child was already waitable.
[Wait refinement](../proof/native_wait.rs) · [Pinned source](../nix/native-wait.nix) ·
[Linux wait](https://man7.org/linux/man-pages/man2/waitpid.2.html) ·
[Linux waitable child selection](https://codebrowser.dev/linux/linux/kernel/exit.c.html#1447)

The Linux wait fixture traces the actual `wait4` calls behind rustix
`waitpid`. The vendor reports its own PID. From an injected first `EINTR`
through the consuming reap, every call must name that PID and request
`WNOHANG | WUNTRACED | WCONTINUED`. The wrapper must propagate the
vendor's exit code 43. A separate implicit-pipe rejection uses a wait for any
child, including children in a different process group.
[Wait trace](../nix/tests/process_lifecycle.py) [Pipe rejection](../nix/tests/contracts.rs)

Kani executes the native watched-set constructor and receipt adapter on both
target ABIs. A C model checks the actual mask against Linux signal constants,
supplies one allowed syscall return and tracks reads of thread-local errno.
Success carries an arbitrary `si_code`. Failure can leave stale signal
information. The Rust result must preserve the error or classify the actual
signal and origin. Notification timing, coalescing and delivery remain kernel
assumptions exercised by the native process fixtures.
[Receipt harness](../proof/sigwaitinfo.rs) [C ABI model](../proof/sigwaitinfo.c)

Supervision queries its live PID once before blocking signals. It sends the
caller's command and borrowed lease to the launch driver with an unarmed
restoration guard and the watched set. The set contains HUP, INT, QUIT,
USR1, USR2, TERM, CHLD, CONT, TSTP, TTIN and TTOU. On both supported
LP64 ABIs, the GNU and musl constructors write this membership into the
first word. The Rust zeroed initialization supplies the unused words. A
successful spawn copies the exact set used to begin launch into the child
supervision state. Each receive reads that copy. The kernel supplies the
live process identity and the receipt or error for each wait.
[Entry and delivery refinement](../proof/native_delivery.rs)
· [Linux fixture](../nix/tests/process_lifecycle.py)

Verus interprets the four production `LinuxSignalIo` methods using the
successful and failed libc calls. The observed call sequence determines the
phase consumed by the existing setup and restoration drivers. A successful
block submits the watched set and saves the preceding mask. Installation
submits `SIGCHLD`, `SIG_DFL`, an empty action mask and zero flags and saves
the previous disposition. Returning restoration uses the exact saved
disposition fields, followed by `SIG_SETMASK` with the same saved mask.
The [return law](../src/process/signals.rs) observes the resulting kernel
action before any completion callback or exit. A failed block or failed
installation leaves the original action. Failed reinstallation leaves the
temporary default. Successful reinstallation applies the libc and kernel
projections to the saved action. The [round-trip proof](../proof/native_signals.rs)
recovers the original kernel action exactly if this libc installed it.
An action installed by other means can be normalized. A subsequent mask
error cannot change which disposition remains in force.
Each failed call carries the same errno sampled from thread-local storage.
Successful calls may leave stale errno, which the adapter never samples.
Successful setup derives a wait guard from the observed raw signal state.
The admitted watched mask includes SIGCHLD after libc normalization and
kernel filtering. The installed kernel disposition is default with neither
child-notification suppression nor automatic reaping. Returning spawn
carries that observation into the wait timeline of its exact new child.
The ordinary parent fork proof observes an initialized raw mask save
in every scope. GNU blocks the full set for its clone. Musl blocks the
application set around an inner full-set block and fork or clone. Both
restore the saved values in scope order. A failed internal restore may
keep additional signals blocked while preserving the wait guard. An
ignored save failure can leave the libc slot without an initialized mask.
The checked admission assumes each internal save succeeds and atfork
handlers preserve caller signal state. The forked child changes its own
separate copy. In the parent, neither
fork nor the wait to reap a failed exec child drains an already pending
SIGCHLD. This holds when the fork mask scopes keep SIGCHLD blocked, the
disposition remains in place, and no other receiver consumes it. A
successful spawn includes a due notification in the calling thread's
pending set when the newly admitted child's notification time has passed
at the return cut. A failed spawn can also leave a notification. A reaped
status alone supplies no notification time.

After a successful spawn, the calling thread supervises that child using its
own post-fork signal state. The same thread restores the saved state after
retiring the child handle. A returning stop may change the mask even when it
reports an error. The final restoration therefore starts from the mask left
by the actual supervision and any incidental libc mask change during
disposition restoration. A failed spawn or lease attachment restores from
the calling thread's state on that path. A failed initial block leaves
the entry mask unchanged. If disposition setup fails, rollback starts
at the blocked mask. In rollback and normal restoration a failed
`SIG_SETMASK` leaves the mask from immediately before that call. The
original mask and the mask left by fork can both differ from it.

One invocation fixes the caller PID, TID, libc family and target
architecture. The supervisor registers that PID. The PID of the newly
created child is a separate observation. A parent fork result belongs
to the caller whose blocked mask entered the fork. The parent consumes
it once on either return path, including a child error reaped before
admission. Failure before fork adds no fork mask transition.
These transitions assume that
callbacks, signal handlers and other participants preserve the calling
thread's signal configuration between the checked operations.
[Native signal refinement](../proof/native_signals.rs) · [Source connection](../nix/native-signals.nix) · [Child admission](../proof/native_parent.rs)

The mask law applies at each kernel observation. glibc strips its reserved
signals from the input on restore, and musl strips its reserved signals
when returning the saved mask. A raw-syscall caller can put such a bit in
the original kernel mask and lose it through this libc round trip. Linux
also excludes unmaskable signals. The contract assumes valid, initialized
libc storage, the documented Linux and libc operations, no intervening
change to the caller's disposition, and that any intervening handler
preserves the failed call's errno. Installed kernel representation follows
libc normalization. Signal arrivals, delivery, handler effects and reaping
between samples are Linux and caller behavior.
[Linux mask semantics](https://man7.org/linux/man-pages/man2/sigprocmask.2.html) · [glibc mask adapter](https://codebrowser.dev/glibc/glibc/nptl/pthread_sigmask.c.html) · [musl mask adapter](https://github.com/ifduyue/musl/blob/v1.2.6/src/thread/pthread_sigmask.c)

The setup and restoration ABI harness runs the production signal driver and
`LinuxSignalIo` on a supplied watched set. Each of the four operations can
succeed or fail with its own Linux errno. An arbitrary byte position in
each signal set checks the transfer of opaque mask values. The C side checks
the target, operation and saved disposition fields on installation and
restoration. If installation fails, the report retains the mask rollback result.
During ordinary restoration both independent results survive to the caller.
The CLI projection selects the first errno after an exact zero child status. The kernel supplies the actual masks and delivery effects.
[Signal ABI harness](../proof/signal_restore.rs) [C model](../proof/signal_restore.c)

Verus checks the source of the returning Linux stop adapter. It derives a
singleton set for the selected job-control signal, checks its use with
`SIG_UNBLOCK` and `SIG_BLOCK`, and follows the same saved action from
installation to restoration. From the shared suspension protocol it derives
the public result: the earliest errno is primary, and a failed restoration
separately records the signal and restore errno. A successful restoration
preserves any prior report. It uses the pinned raw mask and disposition
projection for the same native state as the supervisor. The selected
singleton input and any initial musl unmask keep SIGCHLD blocked, and
the disposition calls affect the selected job-control signal. The proof
uses exclusive ownership of the signal state and of blocked SIGCHLD
consumption.

The report's supervision history starts at the end of this run's setup.
A suspension needs both a stop status from this child and receipt of the
same signal after a poll in this history. A continued wait invalidates
both witnesses. A new stop status replaces the child observation. A new
stop or continue signal replaces or clears the request. The first live
poll with a known stop consumes the outstanding request, even for a
different signal or a failed disposition change. A match requires an
attempt to install the stop disposition. An intervening unrelated
receipt or interrupted poll cannot erase the obligation.
[Request history](../proof/job.rs) · [Caller](../proof/primary.rs)
A successful suspension protocol runs between a nonterminal poll and
the next synchronous receive. A failed suspension ends the supervision
prefix before cleanup. The queue prefix identifies the returning
`getpid`, `gettid` and `tgkill` calls up to the first error. The send uses those exact identifiers and the selected
signal. On a returning unblock the wrapper proceeds to reblock even
after an error. Actual stop and continuation depend on Linux delivery
and scheduling. If the process stops, progress requires its resumption.
A successful unblock alone establishes no interval spent stopped and
identifies no sender of a continue signal.
[Native stop refinement](../proof/native_stop.rs) ·
[Linux sigaction](https://man7.org/linux/man-pages/man2/sigaction.2.html) ·
[Linux sigprocmask](https://man7.org/linux/man-pages/man2/sigprocmask.2.html)

The job-control ABI harness runs the production stop adapter and its report
conversion for `SIGTSTP`, `SIGTTIN` and `SIGTTOU`. It checks how the adapter
builds the singleton mask, uses it on both mask changes and restores the
returned disposition. Every returning install, queue, unblock, reblock and
restore call has an independent outcome. The first attempted error reaches the
caller, and a failed disposition restore also retains its own errno and signal.
The model assumes valid set construction and a target libc that reports failure
with `-1` and thread-local errno. It describes the calls when control returns
to the wrapper. Actual signal delivery and resumption are Linux effects.
[Native stop](../proof/signal_stop.rs) · [C model](../proof/signal_restore.c)
· [glibc raise](https://codebrowser.dev/glibc/glibc/sysdeps/posix/raise.c.html)
· [musl raise](https://github.com/ifduyue/musl/blob/v1.2.6/src/signal/raise.c)

Successful restoration installs the effective mask and kernel disposition
projected from the saved values. After disposition restoration, the model
samples pending and blocked signals at the mask change. A successful mask
restore makes a pending, previously blocked signal newly eligible precisely
when the restored effective mask omits it. The supervisor derives its
SIGCHLD pending bit from membership in the same native set. The set is
the union of the calling thread's pending queue and the shared process
queue. A synchronous receive dequeues one signal. Another queue can still
hold that signal, and an arrival between the dequeue and return can make
it pending again.
Installing the default `SIGCHLD` action discards notifications present at
the disposition effect, even if spawn subsequently fails before creating
a child. Notifications that arrive after the effect can remain pending.
The sibling's waitable status survives. A sibling that exits while the
temporary action is installed can leave a waitable status even if the
caller normally requests automatic reaping with `SIG_IGN` or `SA_NOCLDWAIT`.
Restoring the action does not retroactively reap that sibling. The wake
theorem starts with a poll of the newly launched target, after setup.
[Linux signal action implementation](https://github.com/torvalds/linux/blob/v7.0/kernel/signal.c)
· [Linux child wait semantics](https://man7.org/linux/man-pages/man2/waitpid.2.html)

The parent-only fault fixture denies disposition and mask restoration
individually and together. The report retains the primary wait word or
launch error and each injected errno. Exact child success authorizes
completion only if both calls succeed. A failing status and a launch or
supervision error take priority for the CLI. A failed installation and
failed mask rollback also retain both errors. A failed job-control disposition restoration preserves the
affected signal, its restoration error, and any earlier stop or reblock
error. A caller that needs its original signal state can inspect
`RunReport::restoration_error` before continuing.
[Native failure fixture](../nix/tests/process_lifecycle.py) · [Report and projection](../src/process/launch.rs)

The proof's at-most-once property counts forwarding attempts for one
received observation. The source-linked forwarding check proves the
attempt's syscall number, signed address and signal for the production
adapter and pinned rustix linux-raw backend. It checks raw return decoding
for all Linux error encodings and then the adapter's best-effort projection.
It assumes a positive, representable child ID supplied by the owned handle,
Rust's wrapping negation semantics, Linux syscall register lowering and
the meanings of the `kill` operands. The child ID of a direct child in the
caller's PID namespace is greater than 1. Signal generation, permissions,
delivery and group membership depend on the environment. An explicitly
group-directed signal may reach a shared-group child directly and again
through the wrapper. [Supervisor](../src/process/supervision.rs)
[Forwarding refinement](../proof/native_forward.rs)
[Pinned source](../nix/native-forward.nix)
[Linux kill](https://man7.org/linux/man-pages/man2/kill.2.html)
[AArch64 syscall number](https://codebrowser.dev/linux/linux/include/uapi/asm-generic/unistd.h.html#360)
[x86-64 syscall number](https://github.com/torvalds/linux/blob/master/arch/x86/entry/syscalls/syscall_64.tbl)
[PID namespaces](https://man7.org/linux/man-pages/man7/pid_namespaces.7.html)

The wake model assigns the owned child one terminal wait word, a finite
position at which it becomes waitable by this parent, and a finite lag until
Linux makes its notification available. Every successful poll started after
that position reaps the terminal word. Verus links the same word to both the
ordinary and continue-repoll return paths. A returning fatal error remains
an alternate outcome. [The wait adapter](../proof/native_wait.rs) proves
that a non-error sample at or beyond waitability exists exactly when
the scheduled word decodes as terminal. For example, `0xffff` describes
a continued child. Even a serviced receive cannot make that word terminal.
These positions order execution events and give no
wall-clock bound. [Verified poll and supervisor](../src/process/supervision.rs)

The loop establishes a finite position at every receive by which `SIGCHLD`
is pending as long as no receipt has consumed it. Under weak fairness,
this service guarantee holds exactly when a notification is pending
or the scheduled notification lies strictly in the future. Otherwise
an execution with no further notifications can leave the caller asleep.
A sibling notification
consumed before the terminal notification permits a fresh pending bit.
A later receipt can consume the coalesced bit and leave none pending, but
the child's terminal word is already waitable at the next poll. The
readiness theorem assumes the schedule can reach the notification position
and that a continuously enabled receiver eventually gets service. It
allows Linux to return any watched signal or a returning error. Every
completed nonterminal iteration advances the rank, even if other signals
or interruptions keep winning. [Verified wake model](../src/process/wake.rs)
· [Linux synchronous signal wait](https://man7.org/linux/man-pages/man2/sigwaitinfo.2.html)
· [Linux notification implementation](https://codebrowser.dev/linux/linux/kernel/signal.c.html#3743)

The native receiver passes the watched signal set and writable siginfo
storage to Linux `rt_sigtimedwait`, syscall 137 on aarch64 and 128 on
x86-64. Both pinned libcs use a null timeout and an eight-byte kernel
signal set. GNU libc makes one returning attempt and maps successful
`SI_TKILL` to `SI_USER`, preserving the wrapper's `SI_KERNEL` comparison.
Musl repeats raw `EINTR` on the same request before converting the final
reply. Each raw attempt extends the supervised child's sequence, in
order with its waits and forwarded signals. Rust observes the final
thread-local errno exactly once after a negative libc return. A positive
return supplies a watched number and an initialized `si_code`.
[Native receive proof](../proof/native_delivery.rs)
· [Pinned libc branches](../nix/native-delivery.nix)

The transaction covers an ordinary returning libc cancellation point
with no cancellation-induced change to the raw reply, including no musl
masked-cancellation substitution of `ECANCELED`. Service and a finite
interruption budget are premises for progress through musl's retry loop.
Foreign cancellation and other signal consumers such as signalfd lie
outside this execution scope. The ordering and error law applies to
returning calls. It gives no wall-clock deadline.

Every observed `SIGCHLD`, including one for a sibling, wakes the
supervisor. Other deliveries retain the native number and the result of
`si_code == SI_KERNEL`. That code indicates kernel origin. Shared-group
routing uses a separate premise that the specified terminal signals were
sent to the shared group.
For a terminating signal on the CLI path, the native exit proof follows
the default-disposition attempt, empty-set initialization, singleton
addition, unblock and re-raise. The unblock uses the set left by
`sigaddset`, including an empty set when libc rejected the addition.
If control returns, the result is exactly the fallback byte. Normal exit
and an unrecognized status take no signal path.
[Native delivery and exit proof](../proof/native_delivery.rs)
· [Linux synchronous signal wait](https://man7.org/linux/man-pages/man2/sigwaitinfo.2.html)

The environmental premises are exclusive reaping and `SIGCHLD` consumption,
an eventually waitable child and notification, the supervision signal mask
and disposition, and scheduling for enabled work. The wrapper must also
resume after any job-control stop. Each native wait attempt must return
and retries require the finite interruption premises above. Cleanup after
a fatal error and restoration at the caller boundary have their own
returning-effect contracts.

The session owns the spawned handle. Wait and cleanup get their PID from
that handle. Forwarding gets the same PID and the target kind selected at
launch. A terminal poll or final cleanup wait retires authority to issue
another child access, including after an uncertain final wait. While
authority is open, Linux's PID reservation and exclusive reaping identify
the original process. Group sends select the membership at send time.
The admission preserves the handle's identity separately from its numeric
PID, which may be reused after a consuming wait. The native refinement
depends on Rust's `Child` owning the returned handle and the pinned
`rustix::process::Pid::from_child` obtaining its positive representable PID
from `Child::id`. Ordinary polling and cleanup use that positive PID and
interpret the same raw wait word. Verus checks that the launch driver
retains the original admission through release.
[Session contracts](../src/process/supervision.rs) · [Linux wait](https://man7.org/linux/man-pages/man2/waitpid.2.html)

On a fatal error it preserves the original error. An initial
`ECHILD` ends cleanup immediately. Otherwise a nonblocking raw wait can
reap a terminal child, fail, or observe an outstanding child. Linux can
report a traced stop even without `WUNTRACED`. A traced stop leaves the
child outstanding and permits direct `SIGKILL`. The final blocking wait
after a successful kill request or `ESRCH` retries `EINTR` and skips
nonterminal observations. It returns the complete terminal word or the
returning error. A failed cleanup call can leave the child alive or
unreaped. Cleanup runs before the parent restores its signal state.
[Cleanup driver](../src/process/reap.rs)
[Signal setup](../src/process/signals.rs)
[Supervision](../src/process/supervision.rs)
[Linux signal mask](https://man7.org/linux/man-pages/man2/sigprocmask.2.html)
[Linux signals](https://man7.org/linux/man-pages/man7/signal.7.html)
[Linux wait](https://man7.org/linux/man-pages/man2/waitpid.2.html)
[Rust `Child`](https://doc.rust-lang.org/std/process/struct.Child.html#warning)

The supervised child's pre-exec hook requests a parent-death `SIGKILL`,
then compares its current parent PID with the one captured before spawn.
On mismatch it calls `_exit(127)` before running the vendor. Linux associates
this signal with the death of the creating parent thread. A forked descendant
starts with this setting cleared, and credential changes or privileged exec
can clear it in the direct child. Verus checks the registered closure
and the pinned Rustix call selection. A successful registration precedes
the parent check. With a matching parent, the hook attempts the saved
disposition and mask in that order and retains the first returning error.
A Linux trace connects that order to the actual child
syscalls and the public launch result. It faults the registration and
supplies a zero parent PID in separate runs. An earlier fixture hook can
deny either child signal restoration or both with independent errnos. The
trace requires both attempts and the public report retains the first failed
call through Rust’s spawn channel. The child stops before exec and the parent
separately restores its own state. The process fixture also uses a barrier
before registration and a separate post-exec handshake to observe actual
parent death. [Linux seccomp filter replies](https://man7.org/linux/man-pages/man2/seccomp.2.html)
[Verified child hook](../src/process/launch.rs) [Native fixture](../nix/tests/process_lifecycle.py)
[Linux parent-death signal](https://man7.org/linux/man-pages/man2/PR_SET_PDEATHSIG.2const.html)
[Lifecycle proof boundary](./verification.md#lifecycle-proof-boundary)

The pinned Rust registration appends the closure with its owned setup and
selects the fork path. An earlier successful callback permits the next
callback. A returning OS failure during setup, SIGPIPE reset, any hook
or exec selects the failing operation's errno. The private eight-byte
packet must carry that errno even when the send fails. If this fork's
parent successfully receives the sent record intact, it waits for that
same child. A successful reap reports the selected errno as a launch
error. A wait failure takes the runtime panic path. Receipt of EOF
alone does not establish that exec succeeded. A hook that calls
`_exit(127)` closes the child's channel
endpoint without sending an error packet. The parent receives EOF and the
wrapper can reap a child status of 127. The refinement assumes fork preserves
the closure captures, the native signal and parent-death calls satisfy their
returning contracts and private endpoints stay isolated. On a successful
read, the observation must be the one queued record, or EOF once the
last writer closes with no queued record. This uses Unix sequenced-packet
boundaries and an explicit transport premise. A send acknowledgement
alone cannot establish a receive. A hard read error after a successful
send still follows the panic branch. The wait and read loops need
eventual decisive replies for progress. Earlier caller hooks and signal
handlers govern whether execution reaches these points.
[Unix sockets](https://man7.org/linux/man-pages/man7/unix.7.html) ·
[Send result](https://man7.org/linux/man-pages/man2/send.2.html) ·
[Receive result](https://man7.org/linux/man-pages/man2/recv.2.html)
[Child hook refinement](../proof/pre_exec.rs) · [Pinned source](../nix/pre-exec.nix) ·
[Rust pre-exec](https://doc.rust-lang.org/std/os/unix/process/trait.CommandExt.html#tymethod.pre_exec) ·
[Linux sequenced-packet sockets](https://man7.org/linux/man-pages/man7/unix.7.html)

The private fork socket owns two fresh endpoints, separate from the standard
descriptor slots. A failed allocation returns its errno before fork. On the
static musl path, an initial `EINVAL` or `EPROTONOSUPPORT` triggers one retry
without close-on-exec. Retry failure returns that errno. Retry success
independently attempts close-on-exec on each returned endpoint and preserves
both endpoints even when either flag write fails. The child closes the reader
and the parent closes the writer. A successful exec closes a marked writer
and inherits an unmarked writer with the same description. Until the child
and any inheritors close an unmarked writer or send a packet, the parent may
remain waiting for admission.
[Launch-channel refinement](../proof/launch_channel.rs) ·
[Verification inventory](./verification.md#lifecycle-proof-boundary)

### Supervised command admission

After the wrapper reserves the standard descriptor slots, Rust captures
the command's final environment. The inherited values used to build an
override are sampled at capture. A previously detected NUL in a command
word or directory, or a NUL in a final serialized environment entry,
reports `InvalidInput` before Rust prepares the native streams or forks.
An earlier reservation failure returns its own error.

In the parent's PID namespace, a successful fork returns a positive
child PID distinct from the caller's PID and thread ID. The child may
fail before the parent receives a handle. The birth identity still
belongs to this fork. Linux supplies the IDs and distinguishes births
even when a numeric PID is reused after reaping.

Fork retains the original command words, working directory, credentials,
and optional environment override in the child. The state inherited by
fork includes the live environment observed under the environment read
guard. The child retains the guard without unlocking it. Successful exec
installs a captured override after the hooks, or uses the then-current
live environment when the command supplied no override. An earlier hook
may change that live environment. The proof uses the pinned Rust
CStringArray pointer and allocation correspondence and the environment
lock's observation contract.
[Fork and exec refinement](../proof/launch_channel.rs) ·
[Native command admission](../proof/native_pipes.rs)

The by-value supervised call computes its report before destroying its
parent command. The report keeps the primary and cleanup observations and
the exact signal restoration attempts at their original point in time.
The returning call then drops the initialized callbacks and configured
owned streams of that same parent command. The supervisor callback owns
only its copied signal and parent data, so its parent destructor issues
no signals or descriptor operations. Caller destructors can observe those
earlier effects and can change the process afterward. If a destructor
does not return, the computed report is never delivered to the caller.
An unwind releases its still-initialized suffix under Rust's unwind
contract. Abort, exit, image replacement, and a pending destructor
expose only the prefix reached.

### In-place command admission

`Tool::forward` requests the vendor and the tool's argv[0] followed by
its current argument bytes. A prepared replacement changes those arguments
and appends its owners to the existing ones, preserving repetitions. If
execution transfers, the caller's PID continues in the installed image.
Every retained descriptor names its original open file description there.
The installed argument vector equals the requested vector except for the
GNU shell fallback after `ENOEXEC` described below. A returning failure
consumes the updated command before attempting a diagnostic and returns
127. A NUL in the vendor, argv[0] or any argument causes this failure
before stream setup or hooks.

A public in-place command captures its final environment override before
admitting a native execution. A previously detected NUL in a command word
or directory, or a NUL in a final serialized environment entry, reports
`InvalidInput`. This rejection occurs before descriptor preparation and
before an execution hook can run. Descriptor preparation uses inheriting
defaults and allows a configured stdin. A returning preparation error
ends admission with the original Rust error and restores the descriptor
table. Its errno comes from the failed operation for a configured stream
on the caller's ABI. Neither a libc probe nor subsequent cleanup replaces
that decision. An all-inherit setup has no such failure. Caller hooks
can still return a Rust error without an errno.
Each stage uses the same command's stored words, cwd, credentials,
environment edits, descriptors, process group, and ordered hooks.
Returning hooks can change their captured mutable state while retaining
their identities and retained owners. That state remains with the
command and controls its cleanup.

After successful preparation a failed execution leaves the descriptor
changes already made by the ordered remaps and returning hooks. Cleanup
retires the child's temporary stream owners, releases the read guard,
then retires the parent's temporary owners. The updated command drops
on that table. A returning diagnostic observes the resulting table and
retains the attempted command and its native execution history. This
covers the attempt and its teardown. Unrelated earlier syscalls need no
common process-wide history.

After all hooks return success, exactly one libc lookup uses the supplied
program and argv. Its observations include the current directory, descriptor
table and environment. A single lookup can issue several kernel attempts or
none. The linked libc determines PATH handling, script fallback and the
returned error. With an override, install the captured array before lookup
and restore the exact displaced pointer on error. Without an override there
is no installation or restoration. Replacement ends the trace at the
successful kernel attempt. [Search law](../proof/execvp.rs) ·
[Command refinement](../proof/supervised_command.rs)

An attempted descriptor lease hook arms its own captured owner before
the first descriptor flag request. The first failure ends this pass.
The hook returns that request's errno and remains armed. Each earlier
success clears close-on-exec on its slot. If a later occurrence of
the same slot fails, the bit stays clear. A hook that was never
called retains its previous state. A returning failure consumes the
same command, giving each armed hook a best-effort restoration pass.

On normal destruction the command consumes its initialized boxed
callbacks in registration order. A caller closure drops its own captures
under its invocation's external destruction contract. For a wrapper
lease closure, the installed destructor runs first. If armed, it requests
close-on-exec for each retained occurrence in order, even after an
earlier flag request fails. It then releases those owned occurrences. A
sibling strong occurrence keeps its descriptor open. The final strong
occurrence retires the numeric slot. The same callback array owns the
captured state from execution through this pass. Allocator operations
preserve process descriptors under the ordinary Rust runtime contract.
Panic, abort, replacement, and external termination during destruction
have their own observable prefixes and are outside normal completion.
[Rust destruction order](https://doc.rust-lang.org/reference/destructors.html)

Once the streams are ready, Rust acquires the environment read guard and
enters native execution in the caller process. Successful replacement
consumes the process without returning through the wrapper. A returning
failure preserves the prior native effects, restores an installed
environment override, and releases the read guard before returning the
original error. The wrapper then releases the command and projects the
returning failure to status 127. The command can retain staged owners
until it is released, so cleanup after a failed execution remains visible.
The [in-place outcome](../proof/supervised_command.rs) uses the failed
hook's ordinal in the supplied command to distinguish a caller closure
from a built-in hook. A returning native failure carries the operation's
OS error number. A caller closure supplies its own complete Rust outcome,
which survives recording the attempt and dropping stream owners.
The [public adapter](../proof/public_exec.rs) observes which outcome
occurred before [failure handling](../src/process/entry.rs) can run.
Its proof result records nonreturning outcomes for analysis. The Rust
API returns a status only for the error path.

A panicking caller hook follows Rust's unwind or abort semantics. If
unwinding reaches the guard and command owners, their normal drop
behavior applies. This branch has no returning execution diagnostic or
status-127 projection. Progress through the guard and a returning hook
depends on the environment lock and that hook's invocation contract.

In-place exec leaves closed standard slots available to Linux allocation.
For example, opening `/dev/null` for an explicitly configured stdout can
occupy fd 1 with close-on-exec still set. The source and destination of
`dup2(1, 1)` then coincide, so the flag remains set and a transfer removes
that slot. The retained descriptor and its flag, and the ordered effects of
the earlier assignments, determine the installed standard slots.

Stream preparation allocates distinct owned slots that were vacant at the
point of allocation, including low slots. It prepares stdin, stdout and
stderr in this order. Each stream's operations, including retries and
libc fallback, finish before the next stream begins. A failure stops
preparation at that stream. Earlier pairs retire in reverse stream order,
parent endpoint before child, restoring the original bindings.
The supervised path starts preparation with all three standard slots
occupied. There, separation from those slots follows from fresh allocation.
The original stream choices survive group selection, lease attachment
and hook installation. A failed reservation precedes stream setup. A
channel rejection, even one before fork, follows successful setup and
records those child endpoints. Admission consumes the parent stdin writer
if present. Its output peers belong to that same preparation.

After remap succeeds, stable commands apply the requested group ID before
the user ID. A requested user ID also attempts to clear supplementary
groups. Lack of permission for that one clearing call permits the user ID
attempt. Any other returning credential failure skips directory changes,
group setup, hooks, and exec. The projection records effective IDs and the
supplementary group list. Linux and the pinned libc govern authorization,
additional credential state, and delivery to other threads.

A configured process group requests `setpgid(0, group)` after the directory
change. Zero selects the caller's process ID and Linux rejects a negative
group with `EINVAL`. Absence preserves the group through this phase. The
stable runtime requests the default SIGPIPE disposition once after
successful group setup. The reply of each request determines whether the
next phase runs. Either failure leaves a specific errno and prevents hooks
and replacement. The signal reset preserves the descriptor table and
blocked signal set.

In the supervised child, a returning setup, hook or lookup failure is
reported on the private writer. The number must originate at the first
failing operation. A caller error without an OS number maps to `EINVAL`
on this channel. The supervisor can instead order a direct exit with no
packet. [Child prefix and writer](../proof/launch_channel.rs) ·
[Hook visitor](../proof/native_parent.rs)

A captured environment override owns one live C string for each selected
`key=value` row in byte-key order. Its array has one additional slot after
those strings, which is null. An empty override still owns that null slot.
The borrowed address denotes the array through native execution. Until then
hooks see the current environment cell and cannot access the uninstalled
array through that cell. The unchanged case passes no override and preserves
any raw row ordering, duplicate keys and unusual spellings at execution time.
After the last returning hook, installation changes the cell to the borrowed
array and lookup reads those exact rows. A returning lookup error restores
the pointer left by the hooks, after saving the lookup error.

### Program lookup and image replacement

An admitted native command passes libc its program bytes, argument vector
and the environment cell after any command-specific override. The current
directory and raw environment remain the same throughout one returning
lookup. The first live `PATH=` entry supplies the search path. An empty
value is present and an empty field tries the bare name relative to the
current directory. An absent value uses `/run/current-system/sw/bin:/bin:/usr/bin:/nix/var/nix/profiles/default/bin`
on the pinned Nixpkgs GNU libc or `/usr/local/bin:/bin:/usr/bin` on musl.
Each kernel attempt receives the same raw environment pointer and rows
that the native command installed or inherited.

A blank program name reports `ENOENT` with no execution attempt. A name
containing a slash starts with a single literal pathname attempt. Other
names at most 255 bytes are tried in search-path order. A nonempty field
contributes its bytes followed by a slash and the complete name. Both
libcs skip fields at least 4096 bytes. On the pinned GNU libc, skipping
an oversized field that ends in a colon also leads to a bare-name
attempt before the following field. The GNU stack-allocation guard can
reject the lookup with `ENAMETOOLONG` before the first attempt. A name
over 255 bytes is rejected with the same code. No normalization changes
the candidate spelling or `argv[0]`.

A successful kernel replacement ends the trace. During search both libcs
continue after `ENOENT`, `ENOTDIR` and `EACCES`. GNU also continues
after `ESTALE`, `ENAMETOOLONG`, `ENODEV` and `ETIMEDOUT`. Any
other returning error ends the search. On exhaustion a prior retryable
`EACCES` takes priority over the last returning error. When every field
was skipped, musl reports its initial `ENOENT`, and GNU retains incoming
errno. A literal pathname has no search retries.

A GNU kernel attempt that returns `ENOEXEC` gives the same pathname
to `/bin/sh` with shell argument zero, the attempted pathname, and
the original arguments starting at index one. It supplies the same
environment. A returning shell failure is the error for that candidate.
With a slash, it is final. In a search it follows the same continuation
and priority rule as other returning errors. GNU returns `E2BIG`
before the shell attempt if the argument count reaches `INT_MAX`.
Musl reports `ENOEXEC` without a shell attempt. The shell's behavior
after its image is installed belongs to that image.

The law assumes live finite C arrays and strings, the pinned libc and
ABI, a stable environment cell and its storage throughout lookup, and
the named effects of Linux `execve`. A returning `execve` attempt
supplies precisely its saved error. Successful replacement transfers
the current cwd, selected arguments and environment under the Linux
loader, descriptor, and signal contracts. A transfer receipt records
the pathname, arguments and environment submitted to the successful
kernel call. Linux supplies any interpreter's initial state, including
its script-specific argument projection. Permissions, format recognition,
mount and namespace resolution, and errors after irreversible teardown
belong to Linux. Lookup can reach a terminal outcome if each
attempt returns or transfers, the necessary internal storage is live,
and the environment observation makes progress.

[Linux exec family](https://man7.org/linux/man-pages/man3/exec.3.html)
· [Kernel execve contract](https://man7.org/linux/man-pages/man2/execve.2.html)

## Connecting the model to Linux

The native signal-receipt, setup, restoration and exit-status adapters run in Kani against
modeled libc calls. Linux traces observe the wait and descriptor syscalls
and inject errors. The partial-write fixture observes both the original
errno and the surviving file bytes. The producer fixtures trace file edits, sync
and rename through the public wrapper examples. See the [work tracker](./verification.md#completed-integrations).
[Checks and mutations](./event-audit.md#native-adapter-checks-and-consumer-behavior)
