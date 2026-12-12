# Design notes

The [simplification review](./simplification.md) identifies shared implementations and proof models, measures four subsystem redesigns, and records the results of disposable verification trials.

## Denotational design

The meaning of a pure operation is a value defined on its inputs. For an
operation that acts on the world, its meaning is the set of permitted
observations and successor states for a request and an entry state. An
observation can include a callback, a child stop, or an edit visible before a
later failure. A successful exec transfers control. It has no returning
result. These distinctions determine what a public type must express.

Derive an implementation by choosing a representation for those values, then
choosing operations that establish each required fact. A refinement proof
shows that the representation and the executable agree with the law. For a
total pure operation that means equality on all supported inputs. For an
effectful driver, every allowed execution must yield a permitted observation.
Include the admissible inputs for which success is required. Otherwise a
program that rejects everything can satisfy a conditional success guarantee.
Termination depends on the progress assumptions of the operation.

For composable operations, interpreting the parts and combining their
meanings should give the same answer as interpreting the combined program.
For example, the value after two byte edits is the second mathematical
splice applied to the result of the first, with positions taken in the
original input. This equation lets callers reason about the result without
knowing which bytes the builder has buffered. [Byte-edit law](../src/byte_edits.rs) · [Elliott, *Denotational design with type class morphisms*](https://conal.net/papers/type-class-morphisms/)

The previous end is zero before the first edit. A converted range
`start..end` selects a splice exactly when
`previous_end <= start <= end <= original_length`. Otherwise it selects a
panic and leaves the entire builder unchanged. A caller that catches the
panic can still finish the preceding edits. [Byte-edit decision](../src/byte_edits.rs)

### Domain laws

| Domain | Observable meaning | Refinement boundary |
| --- | --- | --- |
| Invocation and supervision | The command denotes a program, an ordered sequence of argument bytes including argv[0], and inherited resources. A supervised run has a child or launch outcome and a parent signal-state outcome. A returning supervision result is the owned child's exact terminal wait word or the first fatal supervision error. If the child becomes waitable and the environment services the wrapper's enabled calls, supervision reaches one of those outcomes. Only a reaped exit zero with successful restoration authorizes completion. A CLI chooses how to project a run to a diagnostic, signal or exit byte. | [Command](../src/process/command_words.rs), [launch](../src/process/launch.rs), [completion](../src/process/completion.rs), [CLI entry](../src/process/entry.rs). Linux supplies fork, exec, waits and signal delivery. |
| Response files and argument transforms | A list requests each field lazily, opens its decoded filename, and traverses the child before requesting the next field. Read attempts carry their occurrence address and resolved path. Each word starts with an empty staging collection. A replacement transfers its remaining owners before validation of the final prefixed bytes. NUL prevents a grammar call. Otherwise one verdict settles the edit. A failed operation determines its own error. An unrepresentable optional rebase matters only at the end of a changed frame. To stage a child, check each final word once through the first refusal, then encode only a fully accepted list. Caller effects on unrelated descriptors survive rejection. No replacement, a break or an error releases that collection before the next operation or destruction of the editor. Handles removed by the editor belong to the caller. On every normal return the walker drops the supplied syntax and then the callback while it still holds the accumulated files. It transfers those files on a successful change and drops them on a break, error or unchanged result. Borrowed callbacks stay under the caller's ownership. Each last strong occurrence causes one close attempt, in vector order. A temporary input descriptor occupies a free slot. Every previously staged file keeps its slot, open file and flags during the read. The temporary slot is released before returning, including on failure. A visit observes words without replacing them or requesting a stage. Only the two until variants can ask to stop. A stopped visit reports the break. A stopped rewrite and an unchanged rewrite both report no replacement, with different observable prefixes. Rewriting changes the requested original spans and retains owners of the staged inputs named by the resulting argv. Splitting leaves the caller's escape handler in the state reached at the first rejection or the end of input. Quoting has a round trip on its supported language. Joining two encoded path maps gives the later map priority wherever it matches. | [Traversal](../src/response/replay.rs), [GNU correspondence](../proof/gnu_expansion.rs), [byte edits](../src/byte_edits.rs), [path mapping](../src/path_prefix_map/remap.rs). Custom grammars and the identity and contents of files opened by the vendor must agree with the consumer. |
| File descriptors, leases and scratch | An argument naming a staged descriptor designates the same open file across launch. Flag changes preserve the other slots and the open files they designate. Cleanup is authorized by ownership of the lock and identity of the directory. | [Staging](../src/files/staged.rs), [descriptor inheritance](../src/files/inheritance.rs), [scratch cleanup](../src/scratch/cleanup.rs). Linux supplies descriptor lifetime, lock exclusion and namespace observations. |
| Artifact editing and archives | The input is a byte image. Each visit calls the supplied editor once on the original payload and passes its resulting state to the next visit. Declining a change suppresses the write. Successful writes preserve bytes outside their selected extents. A failed write can have modified part of the attempted range. A normalized regular or thin archive reparses with no pending metadata edits. A thin-member visit identifies original name bytes at a file offset. | [ELF editing](../src/artifact/sections.rs), [archive normalization](../src/artifact/metadata.rs), [thin archives](../src/archive/thin.rs). Positioned I/O, a stable file and the pinned reader's interpretation delimit the guarantees. |
| Store references | The detection predicate asks whether the original bytes contain a 32-byte base32 window. Blanking denotes the greedy fixed-width replacement in those original bytes and leaves no candidate. The caller decides where a potential reference is incidental. | [Window predicate](../src/nix_store/scan.rs), [rendered value](../src/nix_store/blank.rs). A file-backed scan requests consecutive blocks from the recorded image on the borrowed descriptor. A complete block may span several positioned calls. A short positive call advances its destination and offset, and an interrupted call retries the same request. EOF or a terminal error stops the current block. A completed match ends the scan before any later block is requested. [Positioned scan](../proof/store_scan.rs). |
| Direct output and staged publication | A direct editor acts on an output the producer has already written. A staged publisher attempts to make a particular edited file visible at the destination and establish its crash durability. Even on error, report what this invocation knows about installation. | [Direct edit](../src/files/direct.rs), [publication](../src/output/publication.rs), [filesystem assumptions](./io-model.md#publication). The destination may subsequently be replaced by another writer. |
| Installation | Until atomic exchange, the public name still runs the vendor. After exchange it runs the shim and the adjacent hidden name reaches the vendor. Completed syncs establish the promised durability under the filesystem assumptions. | [Installer contract](#adjacent-installation) · [Source proof](../nix/tests/installer-proof.py) · [Native fault fixture](../nix/tests/install-adjacent-wrapper.sh) |

The library wrapper captures the original words and preserves an empty first
word. Standalone mode resolves the installed executable and takes the explicit
name when supplied. Launcher mode consumes the longest leading run of words
beginning with `--`, then requires an absolute first operand with a Unix file
name. The following words are the callback's arguments. When argument capture
contains no first word, the selected name becomes the callback tool's
`argv[0]`. The tool retains the installed and vendor paths selected by the
command naming law and starts with no staged input owners.

The Unix file name is the last normal component after dropping trailing
separators and single dots. A final `..` has no name. For a named path the
directory ends at the previous significant component in the original bytes.
That prefix preserves a leading slash or initial `.` and can be empty for a
relative name. With no file name, an explicit override uses the whole
executable path as its directory. The same [component law](../proof/path_coordinates.rs)
determines admission, the inferred name, vendor directory and error label.

A startup error prevents the callback. A successfully constructed tool reaches
the supplied callback exactly once. A callback that returns successfully
supplies the low eight bits of its integer as the exit byte. Any returning
error is passed to one diagnostic attempt and produces byte 1. A diagnostic
uses the resolved launcher's basename, the explicit standalone name, or
`tool` when neither is available. These rules describe returning operations.
The callback controls its own effects and can replace or terminate the
process. [Library entry refinement](../proof/library_entry.rs)

For the installed pass-through, a successful transfer keeps the process ID
and replaces its image with the vendor beside the resolved shim. At the
vendor's kernel entry, argument bytes, environment, working directory
and signal mask agree with those at the shim's entry. Each standard slot
whose flag query succeeded carries its original open description. Each
terminal query error leaves that slot absent, even if the error concerned
a live descriptor. A successful SIGPIPE query preserves the original
disposition. A failed query selects the default. Capture retries interrupted
queries.

Consequently successful queries and EBADF for missing slots preserve
the inherited standard streams and ignored or default SIGPIPE setting.
This law assumes a stable installation, ordinary nonprivileged executable
images and no independent mutation of the inherited state. The kernel
closes other slots according to their close-on-exec flags. Vendor
initialization can make further changes.

When Linux supplies an argument array, every word, including an empty first
word, contributes one C string in the same order. Only the terminator is a
null pointer. If argument capture yields no word, use the installed basename
as the first word. The vendor pathname is separate from the first word in
both cases. Command preparation for this shim inherits the original
environment and all three standard streams. It supplies no separate working
directory, credentials or process group.

The packaged shim uses the byte value of `/proc/self/exe` to locate its
vendor. A full lookup buffer may contain a truncated name. The shim
continues with a larger buffer and uses the first complete value. An error
on any lookup is the startup error and prevents exec. This law assumes the
entry is stable during resolution. Each returning successful lookup supplies
the prefix that fit in its buffer.

After a successful SIGPIPE reset, the caller hook requests
`F_SETFD(FD_CLOEXEC)` once for each stream whose terminal flag query
failed, in slot order. Zero marks a live descriptor. `EBADF` confirms the
slot is already absent. Any other error, including `EINTR`, ends setup at
that slot. Once every slot is ready, the hook restores ignored SIGPIPE
if caller capture observed that disposition.

After thread setup, when runtime checks, path lookup, signal assignments
and these descriptor requests have no terminal failure, the shim must
issue exactly one vendor request. A failed setup keeps its first errno
even if reporting changes errno.

The first failing stage determines the outcome. A fatal Rust initialization
prevents lookup and dispatch. A failed lookup leaves no overlay attempt and
requires a startup report with its errno and byte 1. After a complete lookup,
the first failure of signal reset, a hook or image replacement determines
the overlay diagnostic and byte 127. A later error in reporting leaves that
byte unchanged. Once shutdown completes and Linux accepts the exit
request, an eligible reaper sees normal termination with exactly that byte.
The wait word is the byte multiplied by 256. Shutdown includes Rust runtime
cleanup and musl's ordered finalization. Every shutdown prefix preserves
the reporting PID and the application's completed lookup, SIGPIPE,
exec and diagnostic observations. Cleanup may have its own stream
effects. An abort or pending cleanup leaves its observed prefix without
a normal exit receipt. The linked exit-handler stub returns immediately
on this path under ordinary scheduling without external termination. A successful exec goes
directly to the vendor image. Its later termination belongs to that image.
[Normal termination proof](../proof/static_exit.rs) · [Linux exit group](https://man7.org/linux/man-pages/man2/exit_group.2.html)

A prefix map loaded from the environment uses the first row of the protected
Unix environment whose key is exactly `BUILD_PATH_PREFIX_MAP`. It parses the
bytes between that row's equals sign and its terminating NUL, including an
empty value. A missing row supplies empty bytes. A malformed encoding returns
the documented `Other` error. The bytes have no Unicode conversion. Rust
holds its environment read lock from before the libc lookup through the owned
copy. This requires all environment pointer and row changes to respect the
lock while the lookup is in progress. [Public value proof](../proof/public_values.rs) · [Guarded lookup](../proof/public_values_environment.rs)

A mapped working directory applies the prefix map to the exact bytes of the
observed current directory. It returns the absolute nominated path if the
followed metadata lookup of `.` and then the nominee report the same
device and inode. A failed cwd observation, absent or nonabsolute nominee,
or either lookup failure yields `None`. A stable cwd and namespace make
the two observations evidence of a directory alias. `same_file` compares
these same two fields from existing metadata snapshots. `special_file`
follows symlinks and returns true exactly when a successful lookup describes
a nonregular entry. The directory alias check, special-file query and
regular-input admission use the same status operation. For a byte path
without NUL it issues one followed status request relative to the live cwd,
with the original byte spelling. Local rejection of a NUL byte yields
`EINVAL` before any lookup. A failed lookup retains the original errno
through the shared operation. The alias and special-file APIs deliberately
project that failure to `None` and `false` respectively. A regular input
returns the error. Linux supplies pathname resolution, permission checks
and the metadata or errno for the single native observation.
[Public file helpers](../proof/public_files.rs) · [Native status](../proof/native_direct_output.rs)

The Unix cwd adapter returns the first complete NUL-terminated reply to
the current-directory query, excluding its terminator. A range error
requires another attempt with strictly more space. Any other error ends
the query and leaves the directory map's identity lookups untouched.
The Linux syscall count includes the NUL and bounds the initialized prefix.
Both libc routes accept a positive absolute reply in the supplied buffer.
GNU walks ancestors with the same buffer size after a zero or nonabsolute
reply or `ENAMETOOLONG`. The resulting suffix or terminal errno determines
the GNU reply. Musl reports `ENOENT` for zero or nonabsolute replies and
preserves other syscall errors. Both routes return an absolute path on
success. This law assumes truthful Linux buffer and namespace observations,
a stable caller buffer, and unmodified thread-local errno. Progress requires
returning queries and a finite range-error prefix with successful buffer
growth. Bind mounts can expose the same device and inode with distinct mount
contexts. [Native cwd refinement](../proof/public_files_cwd.rs) · [Linux getcwd](https://man7.org/linux/man-pages/man3/getcwd.3.html)

One GNU ancestor step opens `..` relative to the current directory
descriptor and samples the new parent's device and inode. It searches that
parent in observed entry order. The first pass uses the inode filter unless
the parent has a different device. EOF causes one rewind and an unfiltered
pass. A successful candidate has the current child's device and inode and
directory mode in the no-follow metadata reply. The step prepends one slash
and the selected name to the initialized suffix when they fit. Exhausted
search reports `ENOENT`, a read error preserves its errno, and insufficient
space reports `ERANGE`. A failure releases the current stream and any
unadopted raw descriptor while preserving the reported errno. Success keeps
the new stream for the next step.

The GNU fallback samples the device and inode of `.` and then `/`. It
stops at the first directory whose observed pair equals the sampled root
pair. A bind mount can share that pair even when its mount identity differs.
The result starts with a slash and joins the selected names in ancestor-first
order. Equal starting and root pairs yield `/`. A successful final close
precedes publication of these bytes. A failed lookup, scan, range check, or
close returns its original errno after releasing the walk's descriptor
ownership. Progress is conditional on returning native calls, finite
directory reads and a finite sequence of parent opens. A path spelling
for the caller's cwd additionally relies on stable directory, mount and
descriptor bindings and a first root-pair match at the intended root. [GNU ancestor proof](../proof/public_files_ancestors.rs) · [Linux readdir](https://man7.org/linux/man-pages/man3/readdir.3.html)

A scratch lease names a directory entry. Trailing separators on that entry
are redundant and are removed before anchoring. The last component must be
an ordinary name. Empty paths, the root spelling, `.` and `..` as the final
component are rejected before any lookup, lock or directory change. Keep
earlier components in order so the filesystem resolves them relative to the
caller's current directory and any links it encounters. Acquisition compares
the locked directory with the anchored entry. Release uses that same entry.

Release samples the directory identity through the live descriptor it
reopened and locked. That status observation preserves the open
description, the descriptor slot and the lock. Success returns the device
and inode from one initialized status record. Failure returns the errno
from that lookup. This descriptor observation does not depend on which
file the anchored name designates at the time. The separate no-follow
lookup supplies that name's identity for the comparison before removal.
On GNU Linux the descriptor query can try `statx` with the empty path and
`AT_EMPTY_PATH` before the legacy descriptor status route. Static musl
uses the legacy route. Each route terminates when the primitive calls
return. [Release](../src/scratch/cleanup.rs)

On reaching Rust's exec tail, a failed signal reset or hook supplies the
first error and admits no later hook or image transfer. The reset uses
only the errno from its own failure. The wrapper reads each failed libc
call's errno before another hook can run. Completed hook effects remain
observable if the overlay fails. A returning kernel error also prevents
the transfer. After an overlay returns, both the shim and
`Tool::exec` make one `signal(SIGPIPE, SIG_IGN)` call to guard the diagnostic,
even when the disposition already ignores the signal. A successful guard
requires a report attempt. Only a returned `SIG_ERR` suppresses it.
The startup diagnostic names the startup cause. The
overlay diagnostic uses the released command's program, resolved wrapper
label and first returning error. The diagnostic writes its formatted bytes
to stderr in order and does not replace either exit status. Stderr can
accept only part of the diagnostic. [Diagnostic effects](./io-model.md#process-effects)
A terminal interruption can stop execution at any reached
prefix. [Native process assumptions](./io-model.md#process-effects)

A returning `Tool::exec` attempts the supplied command once. It saves the
program bytes exposed by that command and consumes the same command. If a
staged-input hook armed itself, its destructor tries to make every captured
slot close-on-exec, including after a partial enable or restore. A successful
restore reinstates the captured bits when the retained slots are stable and
were close-on-exec before launch. Other hooks and destructors can leave their
own effects. The diagnostic uses the Tool's name, saved program bytes and
original whole `io::Error`. After destruction, a failed `SIGPIPE` guard
suppresses the wrapper diagnostic. A successful guard attempts the diagnostic
on the then-current descriptor 2. Its bytes can arrive in full or as a prefix
or lose fragments to Rust's `EBADF` handling. Every returning path yields 127.
Only a returned failure enters this continuation. Replacement, a caller
hook unwinding and abort each end the wrapper's ordinary path at the
observed event. Native failures preserve their OS number. A caller hook
can instead return a whole Rust error with no OS number.

`Tool::forward` supplies its current vendor, `argv[0]`, saved caller state,
staged inputs and argument words in that order to the shared command builder,
then applies the same overlay law. These are Unix bytes. The standard library
owns C-string admission and may reject those words. Its recorded program
spelling is the original vendor for a vendor without an embedded NUL.
[Public overlay refinement](../proof/public_exec.rs) · [Descriptor and diagnostic effects](./io-model.md#process-effects)

For a successfully decoded ELF layout, section row `i` originates at
`e_shoff + 64 * i` in the original image. Direct and extended numbering
choose the row count and the string-table row. The latter row's file extent
supplies the string table, so a nonempty name table must borrow from that
particular offset, even when another extent contains equal bytes. The
editor skips `SHT_NULL` rows when selecting sections. With a nonempty name
table, each other row's name starts at its declared byte index and ends
before the first NUL. An out-of-range index or a suffix without a NUL fails
before any payload callback. The pinned `object` slice reader supplies the
name from that table. An empty table permits only the unnamed index zero
for those rows. A file-backed section's payload coordinates come from the
same row as its name index. `SHT_NOBITS` has no payload to edit. A matching
compressed file-backed section is rejected. After layout validation the
editor visits the matching file-backed rows in their original order.
[Object adapter](../src/artifact/object_elf.rs) · [Verification inventory](verification.md#artifact-layout-and-byte-transforms)

The edit plan is the sequence of matching file ranges in section-table
order, including empty ranges. Every file-backed range must fit in the
image. A nonempty selected range must be disjoint from each other nonempty
section and from the ELF and table headers. Two unselected ranges may
overlap. Validation finishes before payload I/O or callbacks. After table
admission, validate the header ranges, then interpret and check each row in
table order. The first failed observation or reservation ends planning.
Check for overlaps after collecting the ranges.

A structurally admissible image has the ELF64 little-endian identification
with the current identification version, an accepted file version, an ELF
header of at least 64 bytes, and a section table whose first row is
`SHT_NULL`. `EV_CURRENT` is accepted and version zero is rejected. For any
other version the editor calls the supplied predicate once after checking
the identification, before it validates the declared header size and tables.
The predicate sees the little-endian object type, machine and file version,
and the two identifier bytes for the OS ABI and ABI version. The 64-byte
header is the only positioned request before this decision. A false reply
ends admission. A failed header read or malformed identification skips the
predicate. Images shorter than 64 bytes make no positioned request.
The direct section count must fall below `SHN_LORESERVE`. A zero count
selects row zero's `sh_size`, which must fit in `u32`. A direct string-table
index must fall below `SHN_LORESERVE`. `SHN_XINDEX` selects row zero's
`sh_link`. The resolved index must be nonzero and in range. That row must
have type `SHT_STRTAB`, no compression flag and an extent within the image.
A nonempty name table starts and ends with NUL. `PN_XNUM` selects row
zero's `sh_info` as the program count. The program-header offset is zero
exactly when the resolved count is zero. Section and program header strides
are 64 and 56 bytes respectively when those tables exist. The layout check
then applies the image bounds and edit-isolation law to the declared regions.
[Structural checks](../src/artifact/object_elf.rs) · [Layout policy](../src/artifact/elf.rs)

Once the file-version policy accepts the header, the order of structural
observations is the section table, the selected name index and its table,
then the program count from the pinned reader. Its result completes the
program region from the declared offset, count and stride. A nonempty
region must fit in the recorded image and remains protected from edits.
Resolving that region uses the header and, for extended numbering,
section zero. It issues no read or reservation for the program entries.
The first failed observation supplies the result. Row projection uses the
particular admitted name table even when another region contains equal bytes.
Each table admission step gives its decoded result and the logical requests
it uses to obtain it. The shared rule sequence derives both the ordered
request denotation and the executable calls. Composition appends a step's
requests before continuing with a successful result or returning the error.
A header read failure ends the prefix before the version predicate can run.
The header result uses the original positioned error when that read fails.
With a complete header, admission uses the ELF magic, ELF64 class,
little-endian data marker and current identification version. The declared
header size, section offset and count, and program offset and stride come from that
same header. The recorded file length comes from the artifact.
Each typed read of one record requests its wire width. A typed slice asks
for its element count times the wire width at the same offset. A count
whose byte length cannot be represented is rejected before any byte
request. On success the typed view starts at the first byte of the
returned interval. In a memory image that coordinate uses the original
slice's provenance and its start address plus the checked displacement.
The address calculation does not wrap. An empty byte interval retains
its declared coordinate, including the one-past-end address at EOF.
A zero-length file read needs no cache allocation.
[Shared admission and table selection](../src/artifact/table_driver.rs) · [Wire refinement](../proof/elf_wire_admission.rs)

A file edit starts with a status check on the admitted descriptor. Failure
ends the edit before any header read, reservation, or callback. On success,
the metadata reader carries the same open description, recorded length and
current seek position from its first request to its last. Planning consumes
only those observations. Each selected payload is read through that same
description at its original offset, and approval attempts a write at the
same offset. A metadata read error retains its original cause. A plan
failure adds no payload operations, and the first payload failure ends the
ordered prefix. The caller must keep the file contents and status flags
stable against other operations, including operations from either callback.
[Public file composition](../proof/elf_wire_admission.rs) · [Native Artifact](../proof/native_artifact.rs)

A borrowed-buffer edit has no descriptor or metadata cache reads. Each
metadata request borrows its checked window directly from the supplied
slice, preserving the declared address even for duplicate byte sequences.
It uses the same version and edit laws as a file. Validated payload writes
overwrite exactly the selected interval of the supplied mutable slice
and cannot fail. A planning failure leaves the slice unchanged. A later
failure to allocate a payload buffer preserves the earlier approved
disjoint edits.
[Borrowed edit composition](../proof/elf_wire_admission.rs) · [Artifact read](../proof/artifact_read.rs)

A file-backed metadata inspection denotes a prefix of positioned reads of
the image recorded by the descriptor. The reader asks for the ELF header,
section data needed to resolve counts and names, and the corresponding
tables. A request must fit inside the image. Empty requests and windows
already contained in one successful read issue no positioned read. The
chronological retained intervals determine their bytes in the fixed image.
A nonempty hit borrows from the first interval that contains the request,
at the difference between the requested file offset and that interval's
start. Equal bytes in another allocation do not change this choice. A
successful miss borrows at the beginning of the allocation filled by that
load. The cache retains both allocations across later requests.
Each request advances the same cache before the parser decides which observation
to request next. A miss attempts one allocation and exact read for that
interval, or rejects an unrepresentable length before allocation. A terminal
failure retains the previously cached bytes, ends the prefix and supplies the
original error to the editor. The failed interval is the final logical
request. The retained intervals followed by that optional failed interval
determine the physical load order. Compose their exact read and reservation
effects from the initial descriptor and allocator through the final state.
The stable image and the version policy determine the request sequence if
all physical loads succeed. The caller observes that sequence through its
first structural rejection or the first failed load, whichever occurs
first. A failed load must belong to the issued prefix and miss the cache at
the time of the request. A larger overlapping interval that would have
succeeded later imposes no condition on that failure.

An exact positioned transfer denotes the cursor obtained from its call
history. Every request starts at the cursor and supplies the remaining
suffix. A positive reply moves the cursor by that count. `EINTR` leaves it
in place. A terminal OS error reports its original errno, and a zero reply
with bytes due reports EOF on read or `WriteZero` on write. Success requires
the cursor to reach the end. The same law governs both directions. The read
relates the transferred bytes to the stable image. The write relates the
acknowledged prefix and any uncertain direct-I/O interval to the final image.
[Cursor law](../proof/transfers.rs)

#### Public positioned reads

An artifact read selects the half-open byte interval at the requested offset
and length, including an empty interval at the end. The requested interval
must fit inside the recorded artifact length. Rejection happens before
allocation or file access. A successful read owns exactly the selected
bytes. A borrowed artifact attempts its reservation and copies the selected
bytes without file access. A file artifact reads the selected interval on its
admitted descriptor using the exact positioned transfer above. It preserves
the descriptor's seek position and reports reservation failure or the first
terminal read error.

ELF identification asks whether the recorded image starts with the four
ELF magic bytes. A shorter artifact returns false without any file access.
For other artifacts the probe uses four bytes of local storage, so it needs
no heap reservation. It compares only the prefix, propagating a failed
prefix read unchanged. ELF structure and version admission belong to the
`object` reader.

#### Artifact file mutation

Construction observes the opened descriptor's mode and size, then reads
its status flags. A metadata error, nonregular type, flag error or append
mode ends the sequence at the first rejecting observation. Recorded size and
subsequent operations belong to the same live descriptor.

For direct or staged output, admission must also confirm the previously
observed length. A rejection skips the editor. Success calls it once with
a mutable file artifact backed by that descriptor. The reply belongs to
this callback even if it changes the artifact or replaces the argument.
A later close, cleanup, rename or sync cannot change which reply the editor
gave. A failed edit may have changed the file.
[Editor law](../proof/public_producer_direct.rs) · [Publication report](../proof/public_publication.rs)

Each returning call leaves the starting state for the next call on this
artifact. Admission performs no positioned transfer or buffer reservation.
A successful read after an edit observes the current bytes, including any
committed prefix or resize left by a failed edit. A failed direct write
still allows uncertainty within the attempted interval. The next read uses
the actual surviving bytes there. Earlier observations survive both
successful and failed calls.

An out-of-bounds write performs no file operation. An in-bounds file write
checks status flags on the recorded descriptor before the positioned request.
A failed check reports its exact error before any write. A successful check
licenses the positioned transfer and its acknowledged or uncertain prefix.

Rewrite checks edit mode before reading a file snapshot or calling the
editor. The editor's error and decision to keep the image end the prefix.
A replacement of different length checks edit mode again and requests a
resize. Resize can retry after interruption and preserves a terminal error.
Its success changes the recorded and actual length, truncating or
zero-extending the image before the first write. An error on the subsequent
flag check or positioned write leaves that resize visible. All calls preserve
descriptor identity and seek position. Stable descriptor bindings, status
flags and image contents outside this invocation are premises.

Admission issues at most six logical byte requests drawn from at most
four distinct metadata intervals. Their coordinates come from the fixed
header, section zero, the full section table and the selected name table.
The cache keeps successful blocks in place during metadata
inspection so later reads preserve outstanding borrows. Equal coordinates
occupy one slot. The editor projects the admitted rows into an owned layout and
uses it to derive the payload requests. A metadata failure returns its
original error before any payload read, callback or write. The format
diagnostic applies when the reader rejects the image independently of a
failed file read. This law assumes stable contents, length and descriptor
flags during the inspection.
[Positioned reader](../src/artifact/object_elf.rs) · [Editor](../src/artifact.rs)

Physical header visitation starts at the first byte after the archive magic. At
the file limit it returns `Continue`. A short tail returns `InvalidData`
without a read. Each other step asks the reader for the header at the current
file offset and uses the bytes returned by that particular call. A read error
is returned unchanged. A malformed header or member extent returns
`InvalidData`. A valid header is passed to the visitor exactly once. Its
`Continue` advances to the physical end of that member. Its `Break` or error
is returned unchanged. Every terminal result ends the trace of reads and
visits. The reader may change its answers between calls.
[Positioned cursor](../src/archive/layout.rs)

A thin-path visit preserves the archive kind and size on every return.
A regular archive needs no reads or callbacks. For a stable thin image,
layout or parser rejection precedes delivery. Given successful reads and
reservations, once the parser accepts the selected members, the visitor
receives every resolvable path in order up to the first unusable name.
That name ends delivery with `InvalidData` even if earlier calls took effect.
A path borrows the selected bytes of the live header or GNU name table.
Two equal names at different table offsets remain distinct slices.
Within one visit a table reference at offset `k` starts `k` bytes from the
destination of the corresponding table read. The wrapper keeps that exact
buffer through dispatch. This gives no right to reuse a pointer after the
borrow ends.
A visit with no selected members needs no parser and succeeds after the scan.
[Thin path law](../src/archive/thin.rs)

### Deriving staged publication

The report describes whether this invocation installed the edited file and
whether its persistence was confirmed. A failure identifies the operation
that ended the protocol and preserves its original cause. An editor error
means the callback ran. An error while preparing its artifact means the
callback was never called. A metadata read on the retained descriptor must
report a regular file. The following flag read on the same descriptor must
report append mode disabled. Its reported length must equal the length already
authorized by the direct-edit or publication protocol. The callback then
receives that descriptor with the authorized initial length. A standalone
`Artifact::file` records the metadata length without a prior authorization.
[Descriptor admission](../src/artifact/admission.rs)

A failed staged-file sync follows successful editing and leaves installation unattempted. A failed directory sync follows
successful rename and leaves the file installed with durability unconfirmed.
These observations remain distinct when every operation returns `EIO`.

A parent open or sync repeats the identical request after a returned
`EINTR`. Its first success or different errno ends the attempt with that
reply. When each attempt returns and the unchanged request encounters only
finitely many consecutive interruptions, the operation reaches that reply.
[Linux retry contract](./io-model.md#publication)

The four cases are known uninstalled with a cause, installation unknown
with a cause, installed with durability unknown and a cause, and durably
installed. The create-only policy permits installation only while the
destination is absent. The replace policy permits competing replacements.
Neither policy promises this artifact will remain the latest one. An NFS
server can perform a rename whose client sees an error, so a failed call
alone cannot establish that the old binding survived. [Linux rename semantics](https://man7.org/linux/man-pages/man2/rename.2.html)

For either producer, an edit requires the reaped child's exact zero wait word
and successful signal restoration. Direct editing authorizes the callback with
a new or changed pathname version and an open descriptor of that version.
When the editor fails, cleanup keeps its descriptor open. It may unlink
only when a fresh lookup identifies that same singly linked regular file.
Keeping the descriptor live pins the inode until the cleanup attempt returns.
The editor's error remains primary. A failed close reports its original error
and ends the operation at close, because the wrapper has released its handle.
Cleanup still requires a stable pathname between lookup and unlink.
A pathname containing a NUL byte is rejected during pathname conversion with
`EINVAL`. A direct lookup reports ordinary absence only after `ENOENT`.
The opened descriptor supplies its own metadata before any editor runs.

Staged publication authorizes rename
with a successful edit and sync on the opened file, a recheck of its pathname,
and approval of the destination in the directory used for rename. The final
sync uses that directory. A confirmed rename establishes visibility. A sync
acknowledges durability only when it succeeds after the rename and uses
the same open directory. The inference depends on that order and identity,
even if the history includes other operations. The staged descriptor stays
live from open through editing, sync and any rename attempt. The parent
descriptor stays live from open through the final lookup, rename and its
sync. Every return releases each acquired descriptor once, in reverse
acquisition order, before the outer reservation is cleaned up. Implicit
descriptor-close replies do not retry or change the publication outcome.
After reservation succeeds, a returning operation reports the one removal
attempt on the retained directory independently of the producer or publication
outcome. A failed removal can leave part of the original staging tree. Before
reservation succeeds there is no owner to close. Preparation failure ends
the publication trace before the editor runs. The report follows from the
native receipts in invocation order. An operation can
contribute several syscall replies, one returning callback, or a pathname
conversion error before Linux receives a request.
[Composition](../proof/lib.rs)

The Linux implementation needs evidence for these transitions. It edits and
syncs the identified private file before attempting installation. A successful
rename establishes visibility. Syncing the directory used for that rename
establishes durability under the stated storage assumptions. Once visibility
has been established, a later error cannot justify a report of noninstallation.
The proof tracks file and directory identities so it can rule out credit
for syncing a different directory.

The publication and direct-edit protocols each state the ordered requests
and the decisions on their replies once. In production this definition
issues the requests to the filesystem adapter. In Verus it checks the
observed prefix, using the same request arguments, branch decisions and
terminal result. The caller laws independently constrain those traces:
publication must sync the directory used by the rename, and a direct edit's
unlink must retain the descriptor passed to the failed editor. In both protocols,
each metadata observation carries identity, size,
version and link count together.
[Publication](../src/output/publication.rs) · [Direct edit](../src/files/direct.rs)
· [Caller laws](../proof/lib.rs)

The [verification inventory](./verification.md#work-status-and-next-steps)
records the current refinement and the open obligations for each domain.

### Deriving regular input observation

A regular input has two distinct observations. A followed pathname lookup
authorizes an attempt to open the supplied spelling. The descriptor must
itself report a regular file before the library hands it out or starts a
read. The descriptor's stat supplies the returned version, including its
device, inode, length and times. A failed descriptor check releases that file
and preserves its original error. Bounded inspection measures and rewinds
that same descriptor and accepts only a complete read of the measured
length. The length recorded in stat and the later seek measurement have
their own sources. Agreement with a vendor's later read requires stable
input contents. [Regular input](../src/files/read_budget.rs)
· [File version](../src/file_identity.rs)

A read error answers two questions. Which operation failed, and what did
it observe? Preserve the first failed operation and its cause. Distinguish
a path rejected before open from an opened descriptor that fails the mode
check. A refused length carries the remaining budget. A mismatch carries
the measured length and the count actually collected. If rewind or read
fails, the earlier measurement still belongs to that operation. No failure
spends bytes from this read. A successful read spends its bytes even if a
later decoding or editing step fails.

Conversion to `io::Error` preserves the original I/O value for a failed
read. A structural read rejection carries its measurements in a
`ReadError` payload. A response diagnostic carries the outer response
error, including the location and cause. These two direct downcasts
are mutually exclusive. Both boxed values use the domain error's kind
and have no outer OS number. An OS cause inside them retains its code.
[Returning conversions](../proof/response_diagnostic.rs)

A standalone caller supplies the path. A response traversal also reports
the spelling it resolved for that occurrence. A staged rewrite has three
possible failure sites. The read must succeed to call the editor. Only
a requested replacement permits a store. Two identical errors at different
sites are different results. The read releases its slot before the editor
runs or drops unused. Both the call and the destructor may change the
table. A replacement must use a slot free after the call. A failed store
preserves every binding at that point. [Rewrite law](../proof/public_files.rs)

### Retaining an input

The caller asks for either a writer or a finished byte image. An empty
image is already finished. Success adds one owner of the named slot
above stderr. A writer also gives the caller a separate descriptor for
the same open file description. Both descriptors start at offset zero.

Failure identifies the first failed operation and its original I/O cause.
The operation fixes what has already happened, even when the errno is
identical. Creation failed before the caller acquired a file. A failed
fill left a strict prefix of a requested image. A failed duplicate
followed either an empty writer or a completed image in a standard slot.
The latter two failures release the candidate once. None appends an owner
or changes a preexisting binding. These guarantees start after any editor
or encoder effects. [Retention law](../src/files/staged.rs) ·
[Descriptor and write observations](./io-model.md#anonymous-input-failures)

### Deriving store path recognition

Store path recognition compares whole Unix path components in order.
An initial root or relative `.` is a component. Repeated separators
and later `.` components do not contribute. Parent components remain
in the sequence, including those in a caller-supplied store prefix.
The first remaining component must be an ordinary hash-name and no
remaining component may be `..`. Compare the original component bytes
and preserve arbitrary Unix names. This is a lexical observation and
requires no filesystem access. [Store hash](../src/nix_store.rs)
· [Unix cursor](../proof/path_coordinates.rs)

### Deriving quoted diagnostic paths

A quoted Unix diagnostic path reports the supplied spelling. It starts and
ends with a double quote. In between it renders each valid Unicode scalar
with Rust's double-quoted debug escape rules and each malformed byte as
`\xNN`, using two uppercase hexadecimal digits. Rendering stops at the
first formatter error. The text already accepted by the destination is a
prefix of the complete diagnostic path. File-edit, response and scratch
diagnostics use the same path representation. The nested error retains
its original formatter and source chain. [Quoted path adapter](../src/files.rs)

### Deriving command descriptor inheritance

The command selects the descriptors visible to the executed image. A
standard slot recorded as closed stays absent across an ordinary exec,
even when the command configured a redirection there. A staged argument
keeps its descriptor and open file description across that same exec.
These requirements apply to disjoint slots. Staged inputs and lease
duplicates are always above stderr.

A supervised command with a borrowed lease appends one command-owned
close-on-exec descriptor for the same open file description. The slot is
above stderr and distinct from the borrowed slot. The launch driver passes
the same mutable command through configuration, attachment, supervision
hook installation and spawn. Failure to duplicate returns the original
error and attempts both parent signal restorations without spawning a
child. A successful attachment moves the duplicate into just one callback.
On ordinary destruction this callback attempts its close, even when
launch failed after attachment. Only the inert supervisor and the
configured streams follow it. The wrapper's copy is then gone. The
caller still owns the original and a forked child can keep the same
lock alive. [Launch](../src/process/launch.rs)
· [Lease capture](../src/files/inheritance.rs)

A pre-exec hook also runs while spawn may still need its private error
channel. Rust can allocate that channel in a free standard slot. The
standard-slot hook therefore sets close-on-exec on each selected slot in
order. An already absent slot satisfies the same condition. Changing the
flag preserves the binding until exec, allowing a later hook or a failed
exec to report its original errno. The first other error stops the hook
before later slot changes or SIGPIPE restoration. Successful exec consumes
the flags. A failed in-place exec can leave those flags set in the caller
until it exits.
[Caller-state hook](../src/process/invocation.rs) · [Staged descriptor hook](../src/files/inheritance.rs) · [Rust Linux spawn](https://doc.rust-lang.org/src/std/sys/process/unix/unix.rs.html#77-150) · [Linux exec](https://man7.org/linux/man-pages/man2/execve.2.html)

### Deriving native signal state

A returning mask call changes the calling thread's set using the kernel's
union, subtraction or replacement rule. GNU libc removes its internal
signals 32 and 33 from the input, then returns the kernel's previous word.
Musl passes the input word and removes its internal signals 32, 33 and 34
from the previous word it reports. Linux removes SIGKILL and SIGSTOP from
the requested word. Both pinned LP64 paths pass an eight-byte signal set.
A successful restoration installs the effective mask projected from the
saved value. If the original mask already excluded the affected internal
signals, that projection restores the full original set. The mask law
describes the kernel transition before eligible pending handlers run.
The pending set at that effect is the union of the thread and shared
queues visible to the caller. A signal becomes newly eligible exactly
when this set contains it and the transition removes it from the mask.
[Linux sigprocmask](https://man7.org/linux/man-pages/man2/sigprocmask.2.html)

A saved action supplies the original handler, active mask and supported
flags. Restoring it means restoring those effects under the libc's
trampoline convention. GNU aarch64 forwards a caller's restorer when its
flag is set. GNU and musl x86_64 select their real-time trampoline. Musl
aarch64 selects a trampoline based on `SA_SIGINFO`. A prior action
installed through the same libc has the same kernel projection after
saving and successfully restoring it. Musl may first attempt to unblock
signals 33 and 34 on the first installation of a caught handler in a
single-threaded process. It can attempt that change even when the
subsequent action syscall fails. Ignoring SIGCHLD, including its default
disposition, discards that signal's pending instances. The return laws
assume valid disjoint input and output storage, uninterposed libc and
exclusive access to the disposition through the save and restore
operation. Pending sets describe the transition before eligible handlers run.
[Linux sigaction](https://man7.org/linux/man-pages/man2/sigaction.2.html)

The parent may use the child notification as a wake only after the effective
mask contains SIGCHLD and the kernel disposition is default with neither
`SA_NOCLDSTOP` nor `SA_NOCLDWAIT`. Successful setup supplies those facts
from its actual mask and disposition. Returning spawn in the same calling
thread preserves that configuration, assuming exclusive changes to it.
The returned private launch receipt supplies the direct child identity and
Linux wait schedule. The configured mask and disposition constrain this
schedule from the first poll onward. Unblocking a selected job-control
signal and any incidental musl unmask leave the SIGCHLD bit in place.
The action changes in that sequence only target the selected job-control
signal. At each returning transition the notification can become pending,
and only the synchronous receiver can consume it under the exclusive
consumer premise.
[Process effects](./io-model.md#process-effects)

Each returning command accounts for every child or group signal attempt
during that invocation. An ordinary send belongs to a single receipt.
Repeated receipts of the same signal remain distinct and retain their
order. The only other permitted send is direct-child recovery after a
failed supervision and a live ownership probe.

In a shared job, the terminal already addresses the group for kernel
interrupts, quit and terminal stops. A shared `SIGCONT` requires another
poll. A terminal word or a failed wait ends supervision first. With a
nonterminal reply the wrapper forwards a kernel `SIGCONT` and forwards
a user `SIGCONT` only with a current stopped observation. A private job
receives signals at the group address when the child PID names one
unambiguously. Forwarding records the Linux reply even on failure.
Whether the recipient acts on it is external.
[Caller proof](../proof/routing.rs)

A matched stop belongs after the selected child's stopped wait observation
and before the next synchronous signal receipt or failure cleanup. The
calling thread's history retains the raw attempts in their execution order.
The action installation comes first. After it succeeds, the identity and
send prefix stops at its first failure. Only a successful queue permits
the explicit unblock. Each returning path after installation attempts the
reblock and action restoration in that order. A libc-internal mask change
is part of the same history, at the point the libc attempts it. It uses
the same mask transition and pending-set sample as an explicit request.
[Job-control effects](./io-model.md#process-effects)

A parent that returns from an ordinary fork has the entry signal mask
when every enclosing mask scope successfully restores what it saved.
A successful save blocks additional signals and saves the preceding
mask atomically. A failed restore can leave additional signals blocked.
With initialized saved masks, a signal blocked on entry stays blocked
through the parent branch, including after a failed restore. The fork
itself copies the mask into a different process. The parent keeps its
own pending set. On a continuously guarded parent interval, fork and a
status wait preserve a pending SIGCHLD and allow new arrivals. A successful
spawn admits a new child's notification time against the returning parent's
clock. A failed spawn keeps the prior epoch even when the launch path reaped
a child after an exec error. This law assumes atfork handlers and other
participants preserve the calling thread's mask and process disposition
and leave blocked SIGCHLD for the wrapper to receive. An ignored save
failure can leave a scope with no initialized mask to restore and
invalidates this guarantee.
[Native signal and fork boundary](./verification.md#lifecycle-proof-boundary)

### Deriving process completion

`Tool::supervise` uses the vendor program, configured argument zero and
the tool's stored arguments in their original order. It carries any staged
input owners and the caller-state restoration hook from command construction
into launch. An invalid argument is still an error in command construction
or launch according to the native command protocol. At an admitted fork,
the child sees the original program, argument vector, credential requests,
working directory and ordered caller hooks. A borrowed scratch lease adds
one hook with its actual duplicated owner before the supervisor's final
registration. Without that lease only the supervisor hook is added.

Before opening the launch channel, a failed descriptor reservation or
stream setup reports the OS error of the deciding operation. A later
close, descriptor validity check on drop or libc feature probe cannot
replace it. A NUL in the supplied command or its captured environment yields
invalid input without an OS error only after this attempt has checked or
filled all three standard slots. A successful check in an earlier attempt
cannot justify that result.

When the parent rejects a launch with an OS error, the library report
carries the same raw number. For a child's error this requires the same
fork and private endpoints, an intact error packet and a successful reap.
The error remains primary even if restoring the wrapper's signal state
also fails. The CLI projects launch failure to 127. A returning parent
admits the same child for supervision when there was no packet. A child
can close its writer on exec, exit without sending, or fail to send.
Only the status from supervision distinguishes how an admitted child
terminated. A hard read error or a failed internal reap ends this part
of Rust's launch protocol at a panic.

Before the first hook the supervised child resets SIGPIPE to default. The
first reset error stops launch. When only the built-in hooks run, successful
exec inherits SIGPIPE ignored exactly when the caller requested it. Slots
selected for closure stay closed across later lease setup when the lease
descriptors are above stderr. The supervisor neither changes these slots
nor touches SIGPIPE.

The built-in restoration callback carries the observed caller state by value.
It marks the selected standard slots close-on-exec in ascending order, treating
an absent slot as closed, then restores an ignored SIGPIPE if requested. A
failure returns its errno, leaves the completed prefix marked and stops later
hooks. No other descriptor changes at this cut. Dropping the capture has no
effect. Arbitrary user callbacks have their own behavior.

Supervision uses no scratch owner. Its completion performs no effects and
succeeds, so a returning call preserves a supervision error, projects launch
failure to 127 or returns the code projected from the observed wait status.

An exact zero wait word with successful restoration allows the completion
callback after scratch release. A nonzero wait word reaches status
propagation only after command retirement, scratch release and destruction
of the unused callback. The same caller thread and its earlier signal
observations carry through to that point. The effects before propagation
can change the live signal mask, dispositions and pending set, or prevent
the wrapper from reaching propagation. On return to the propagation arm,
signal reproduction uses the live state at that point.

A returned signal status requests reproduction in the calling process. The
wrapper first attempts to set that signal's default disposition. Both pinned
libcs temporarily block signals around changing `SIGABRT`. A successful
restore reinstates the original mask and may deliver a pending fatal
`SIGABRT` immediately. Failure leaves the temporary block in place. If its libc admits the
number to a singleton signal set, the wrapper attempts to unblock
that set in the calling thread and raise that signal in the same thread. A
mask application failure is independent of admission and the raise is still
attempted. If libc rejects the number, the numeric fallback is returned
without unblocking or raising it. GNU libc reserves 32 and 33. Musl reserves
32 through 34. The Linux signal range ends at 64 on both supported targets.
SIGKILL and SIGSTOP are admitted despite their immutable dispositions and
unblockable state. Every returning signal case yields `128 + signal`, while
a terminating delivery ends the observation at the mask change or self-send
that delivered the selected signal. The triggering request and kernel effect
remain visible. The caller gets no status byte and makes no later request,
even if the delivery preceded the public unblock or the send. The producer
and report projections must preserve this distinction for the exact wait
word of the reaped child. A terminal delivery consumes the participating
thread. Only a returning projection gives it back to the caller.

For an admitted signal whose default action terminates the caller, a
returning fallback requires a failed operation in this propagation attempt.
The self-send or its final mask restore can fail. An unblock failure
can leave a signal blocked from entry or from a failed private restore
during reset. A failed reset can preserve a nondefault disposition. An error
from an earlier phase cannot explain this return. In particular, a failed
reset alone cannot account for survival with an already fatal default.
If that signal was already pending and blocked when propagation began,
a failure during raise cannot by itself explain survival either. Under exclusive
receipt and continuous blocking up to the unblock, that occurrence must
reach the unblock regardless of the outcome of any later send.
[Linux effects](./io-model.md#process-effects)


A caller waiting for a probe needs two answers. What happened to the command?
What signal state did the wrapper restore before returning control? An exit
status describes the first answer. Two children can both exit zero while
only one parent successfully restores its mask. Running the editor in both
parents can leave it running with cancellation blocked.

The command outcome has four cases. Failure before spawn carries its
original setup error. Failed spawn carries its original launch error.
After spawn, fatal supervision carries its primary error, what cleanup
observed about the child, and any unrestored job-control disposition.
Terminal supervision carries the exact wait word. A cleanup wait can
recover a terminal status while the outcome still carries the primary
supervision error. A launcher can report an error while an executed program
can exit with status 127.

The scratch directory contributes one original lock owner. Supervision
borrows its file to install a separate inherited description reference.
The command owns only the fresh copy. Every returning launch, including
a rejected one, leaves the original slot bound to the same description
through the end of command destruction. Completion uses that owner and its
anchored path after any earlier callback disposal. A returning disposal
may change the namespace before cleanup starts. The scratch operation makes
its own binding observation during cleanup and uses the same held descriptor
to reopen the directory. A duplicate in the vendor or a descendant can keep
the lock and prevent removal.

The report carries caller signal restoration alongside the command outcome.
Signal setup saves the ABI mask and child disposition before changing them.
Restoration submits those same values and reports the results independently.
Installing a disposition that ignores `SIGCHLD` can discard a pending
notification. A successful mask restore changes which still-pending signals
are eligible at that instant. Caller-visible mask membership follows the
target libc's conventions for reserved bits.
[Linux signal effects](./io-model.md#process-effects)
After signal setup both restorations must be attempted, so each may carry
its own error. One decision governs command completion, direct edit, and
staged publication. An exact zero wait word with successful restoration
admits the callback. Every other case returns the original report. A
returning CLI projects that report to a diagnostic, an error, a signal, or
an exit code.
[Run report](../src/process/launch.rs) · [Restoration](../src/process/signals.rs) · [Composition](../proof/lib.rs)

The standard Unix status view preserves all 32 bits of the wait word in
both directions, including for values constructed by a caller. Formatting
a cleanup observation attempts one diagnostic. A reaped child supplies its
full wait word to the Unix status formatter. Lost ownership supplies a
literal diagnostic. A failed probe, kill or wait selects that operation's
text and supplies its original error. The formatter's returned result is
the result of the attempt.

Each successful spawn introduces one direct child. Supervision and any
cleanup share that child's identity until the last wait that can release
it. A group send addresses the membership at the time of the send.
The session owns the child handle from spawn through its final observation.
Polling and forwarding operate on that owner. Across primary supervision
and recovery together, the history contains a consuming observation
exactly when the report contains a terminal word. It is unique and
carries that word. A returned wait for any other handle is inadmissible.
A [producer](../proof/public_producer.rs) invokes its callback exactly
when this invocation reaps zero during ordinary supervision and restores
the caller's signal state successfully. A zero reaped during cleanup
leaves the supervision error in force. On primary failure the unused
callback is dropped without propagating a cleanup status. A nonzero
primary status reaches propagation even if restoration fails.
On the authorized path `run_then` releases its scratch owner and
calls the supplied closure once. The caller receives that closure's
result, including an error with an arbitrary user payload. A failed launch
can produce a diagnostic here. The two output-editing helpers instead
leave launch diagnostics to the caller. [Completion](../proof/native_completion.rs) ·
[Return law](../proof/primary.rs)

The caller can also characterize successful supervision by the observations
alone. Given a returned spawn and a completed session, ordinary supervision
reports the scheduled terminal word exactly when there are no implicit
output pipes and no fatal observation. These include a wait or receive
error other than interruption, a failed attempt to queue the stop, or
failure to change its disposition or the mask of that signal. A best-effort
forward, musl's internal unmask before changing a disposition and the
parent's final restoration have separate effects. Their failure leaves
a successful wait in the report.

At a live poll the latest outstanding job-control request and the child's
current stop determine the next effect. If the signals match, the wrapper
must attempt suspension before receiving another signal. The first such
comparison consumes the request even on a mismatch. Either witness may
arrive first. A newer stop request replaces its predecessor and a continue
receipt or continued wait clears the request. [Decision law](../proof/job.rs)

Every wait, including an interruption, samples a distinct position
between admission and completion. If the child was already waitable at
admission, or a wait has sampled it at or beyond waitability, the remaining
child history contains waits alone. An interrupted retry keeps its flags.
A failed primary poll other than `ECHILD` or `EINTR` then leaves one
ownership probe. That probe never retries. No further signal service
is needed. [Returned interval](../proof/primary.rs)

A terminal poll ends polling and forwarding. Failed supervision opens
cleanup only for the same child. A final cleanup wait closes access even
when its result is uncertain.
While that authority is open, the Linux reservation premise binds the
handle's PID to the original child. The group decision selects either that
PID or the group with that number. Group sends act on membership at send time.
A shared-group continue must also see a nonterminal poll after receipt.
The receiver requests precisely the blocked set used for supervision.
An interrupted receipt consumes no modeled child notification. The linked
libc determines whether the receiver retries internally or the wrapper
starts another iteration. Other receipt errors preserve their errno. A received
`SIGCHLD` consumes a notification without identifying which child changed.
A received cancellation signal retains its number and the distinction
given by Linux's `si_code`. This distinction affects terminal broadcasts
and the shared-job continue decision.
An error during supervision retains its original cause. Given that cause,
the latest cleanup observation determines both what can happen next and
what the caller learns. A successful command or a primary `ECHILD` issues
no cleanup operations. A probe either consumes a terminal word, fails, or
admits termination. A traced stop remains an outstanding child.
Termination success or `ESRCH` admits a final wait. Every other
termination error ends cleanup. The final wait skips nonterminal
observations and reports the terminal word or error. Either report closes
the wrapper's access to the child. The current
observation establishes which earlier steps admitted it and determines the
reported outcome.
[Cleanup](../src/process/reap.rs) · [Linux PID and group assumptions](./io-model.md#process-effects)

Launch admits effects in order. Once the original signal state is saved,
one group selection determines both the command configuration and the
forwarding target. Lease installation must succeed before the hook is armed
with the original signal state and parent identity. A successful spawn
introduces a session owning the handle. The admission consists of that
handle's PID, the requested process-group configuration, the blocked mask,
the output pipes the parent holds and the end of this run's signal setup
history. That position excludes old stop and signal observations even
when their numeric values recur. The parent closes any stdin pipe after
spawn.
An output pipe admits cleanup with the pipe diagnostic. With neither output
pipe, the same child and group enter supervision. Actual membership when a
signal is sent depends on Linux and any intervening caller or vendor changes.
Releasing the handle retains the admission and the result established by
its last observation.
A successful result requires a consuming wait with the exact terminal word.
On failure the report retains the primary error and separately records
what cleanup established and any unrestored job-control disposition.
Both restorations for the original signal state precede release of the
parent guard. Earlier effects are certified by admission to the current
stage. The application uses the reaped status and restoration results
directly to decide whether completion is permitted.
[Launch protocol](../src/process/launch.rs) · [Composition](../proof/lib.rs)

The kernel wait word is the status value throughout the library. A report
returned by command supervision, direct edit, or staged publication carries
the same word, including the signal and core-dump bits. Conversion to
Rust's `ExitStatus` is available when a caller needs its platform API.
[Wait status](../src/process/child.rs) · [Producer gate](../src/process/producer.rs)

### Deriving a normalizer

A file scan starts at byte zero of the current artifact, including after
a failed edit. It preserves the resulting image and rewrite records. Its
blocks extend the descriptor's existing read history. Only the block
schedule starts afresh. A failed block retains any short transfers and
ends the scan with their terminal cause. No match is reported from an
incomplete block. [Positioned scan](../proof/store_scan.rs)

The store-reference scanner supplies a predicate on bytes. A normalizer
must preserve length, remove every candidate, leave an already-normal
input byte-for-byte intact, and report exactly whether it changed the input.
Those laws alone allow excessive edits. The rendering equation fixes which
bytes change by consuming the leftmost remaining 32-digit window and
emitting 32 copies of a byte outside the alphabet. A mismatch lets the
implementation skip starts up to the first non-digit. The proof must show
that this optimization produces the same bytes as the one-step equation.

Idempotence then follows at the public API. The first call establishes that
the candidate predicate is false. On the second call the return value must
therefore be false and the bytes must be identical. Choosing a replacement
from inside the alphabet breaks this argument even if the renderer and the
implementation both change together. [Scanner predicate](../src/nix_store/scan.rs) · [Normalizer](../src/nix_store/blank.rs) · [Client laws](../proof/lib.rs)

For a known hash the same rule selects only windows equal to that hash.
Both constructors establish that all its bytes are Nix base32 digits.
An edit removes every occurrence of the selected hash and reports whether
the bytes changed. Repeating the same edit preserves all bytes and returns
false. Other candidates can remain. [Known hash](../proof/public_values.rs)

## Dependency evaluation

| Need | Crates and findings |
| --- | --- |
| Find mutable ELF sections | The pinned `object` ELF reader resolves the ELF64 headers, extended numbering, names, and section file ranges. The wrapper supplies positioned reads and validates edit isolation before invoking callbacks. [Object adapter](../src/artifact/object_elf.rs) [Edit policy](../src/artifact/elf.rs) |
| Adapt positioned I/O | A prototype with `positioned-io` 0.3.5 used `SizeCursor<Slice<&File>>` in `ReadCache` and passed the seek-offset regression test. It removed 35 local lines and added four lockfile entries, including three Windows-only packages. The current implementation uses `std::os::unix::fs::FileExt`. [SizeCursor](https://docs.rs/positioned-io/0.3.5/positioned_io/struct.SizeCursor.html), [Slice](https://docs.rs/positioned-io/0.3.5/positioned_io/struct.Slice.html) |
| Other ELF and debug readers | `elf::ElfStream` is a viable smaller API for an ELF-only consumer. It opens a seekable input and reads both section and program headers. `goblin`'s convenience ELF parser expects a byte slice, and a mapping through `memmap2` requires the file to remain valid for the lifetime of the map. `gimli` can read or rebuild standard DWARF if a future feature needs to interpret it. Arbitrary DWARF path changes can change section sizes and references, so that requires repacking the artifact and validating the resulting metadata. [elf](https://docs.rs/elf/latest/elf/struct.ElfStream.html), [goblin](https://docs.rs/goblin/latest/goblin/elf/struct.Elf.html), [memmap2](https://docs.rs/memmap2/latest/memmap2/struct.Mmap.html), [gimli](https://docs.rs/gimli/latest/gimli/) |
| Raw byte text | `bstr::ByteSlice` provides byte-preserving delimiter searches and splits. `memchr` is already part of the `object` dependency graph. `regex::bytes` and parser combinators become more useful with larger grammars. [bstr](https://docs.rs/bstr/latest/bstr/trait.ByteSlice.html), [memchr](https://docs.rs/memchr/latest/memchr/), [regex bytes](https://docs.rs/regex/latest/regex/bytes/), [winnow](https://docs.rs/winnow/latest/winnow/) |
| Command-line parsing | `lexopt` and `clap` suit shims that expose their own options. A transparent adapter needs to forward unknown vendor arguments in order. See the response-file notes below for vendor-format parsing. [lexopt](https://docs.rs/lexopt/latest/lexopt/), [clap](https://docs.rs/clap/latest/clap/) |
| Archive headers | The editor uses `object::archive::Header` for the record layout and derives the date offset with `offset_of!`. `ArchiveFile::members` skips special members such as the GNU symbol table. The editor walks the headers itself so it can normalize that member and leave the archive layout and offsets intact. [object archive layout](https://github.com/gimli-rs/object/blob/master/src/archive.rs), [object archive reader](https://docs.rs/object/latest/object/read/archive/struct.ArchiveFile.html) |
| External archive paths | GNU thin archives refer to files by name. After checking the physical layout, the reader validates ordinary names supplied by `object` against the original bytes. A nested member's name field supplies the table index of its containing archive. The caller chooses how to resolve each path. [Archive reader](../src/archive.rs) |
| Linux primitives | `rustix` supplies owned anonymous descriptors, typed open flags and PIDs, retries on interrupted opens, and parent-death and foreground-group operations. The standard library supplies file locking, positioned I/O, and process launch. Reproducible scratch directories also need a repeatable path, ownership checks, and a lock inherited by vendor subprocesses. [rustix FS](https://docs.rs/rustix/latest/rustix/fs/), [rustix process](https://docs.rs/rustix/latest/rustix/process/), [Rust File API](https://doc.rust-lang.org/stable/std/fs/struct.File.html) |
| Process supervision | `libc::sigwaitinfo` exposes signal origin, which the wrapper uses with the signal number to avoid repeating foreground keyboard and job-control signals while forwarding session-leader hangups. Rustix puts the libc-level signal APIs outside its supported surface. `process-wrap` can manage process groups and `nix::sys::signalfd` can expose sender information, but the wrapper still needs the original descriptor and signal state, the inherited scratch lease, and propagation of the child's status or terminating signal. [rustix signal API boundaries](https://docs.rs/crate/rustix/latest/source/src/not_implemented.rs), [process-wrap](https://docs.rs/process-wrap/latest/process_wrap/), [nix SignalFd](https://docs.rs/nix/latest/nix/sys/signalfd/struct.SignalFd.html) |
| Prefix maps | The core implements reproducible-builds escaping, last-match precedence, and path-component matching on byte paths. Adapters choose which inputs use the map. Rust's own remapping flags affect rustc-generated paths. [BUILD_PATH_PREFIX_MAP specification](https://reproducible-builds.org/specs/build-path-prefix-map/), [rustc remapping](https://doc.rust-lang.org/rustc/remap-source-paths.html) |

## Adjacent installation

The setup hook copies the shim into a private file in the program's directory
and syncs its bytes and mode. It then claims `.<name>-wrapped` for that copy
with a same-directory hard link. An occupied name makes the claim fail.
While both names exist they address the same synced file. The hook unlinks
its private name and syncs the directory. The original program stays public
until the hook atomically exchanges the public and
hidden names with `mv -T --exchange --no-copy`. A final directory sync
acknowledges the installed pair. A vendor symlink moves as a directory entry and retains its original
target spelling. [Setup hook](../nix/install-adjacent-wrapper.sh)

For every execution prefix the public name reaches the original entry, or
the public name reaches the synced shim and the adjacent hidden name reaches
that same original entry. The only transition between those outcomes is the
atomic exchange, after the shim file and its original hidden binding have
been synced. A zero return confirms the installed pair and the subsequent
directory sync. When preflight permits installation, the directory stays
uncontended, and every command returns success, the hook returns zero.

| Observation | Public name | Hidden name | Returning status |
| --- | --- | --- | --- |
| Preflight rejects the request | Original if present | Entry unchanged | 1 |
| Temporary allocation reports failure | Original | Absent or competing entry | Allocation status |
| Allocation reports success with an incomplete private pathname | Original | Absent or competing entry | 1, with no cleanup |
| Copy, byte comparison, file sync or reservation reports failure | Original | Absent, competing entry, or shim after an unacknowledged reservation | 1 |
| Reservation is acknowledged, private unlink or preparation sync reports failure | Original | Cleanup may remove the reserved shim | 1 |
| Exchange reports failure | Original or shim | Shim or original, paired with the public name | 1 |
| Exchange is acknowledged, final directory sync reports failure | Shim | Original | Sync status |
| Final directory sync succeeds | Shim | Original | 0 |

A helper's nonzero status leaves room for a completed effect. Its process
can die after the syscall. Cleanup before an acknowledged reservation targets
only the unique temporary pathname after the hook has validated its complete spelling.
Cleanup of the hidden entry requires an acknowledged reservation and a
failure before the exchange is attempted. If the private unlink fails, its
name may survive even after cleanup removes the hidden name. The release command
requires the acknowledged private alias to exist. If an external actor has
already removed it, the hook reports failure and attempts hidden-name cleanup
before any exchange. An interrupted
claim can leave both aliases. Once the exchange has been
attempted, the hidden name may hold the only original entry. An installer
interruption stops later commands. Its current helper may still finish the
operation. Cleanup failure and interruptions can leave temporary or hidden
entries. A later invocation refuses an occupied hidden name.

These laws assume Bash resolves the setup hook's commands and variables with
ordinary Nix build semantics. The program, wrapper, and directory bindings
are stable apart from this installer and competing no-replace claims on a
vacant hidden name. Each `mktemp` candidate replaces exactly the eight trailing Xs with ASCII
letters or decimal digits. A collision retries without establishing ownership.
Positive creation uses exclusive open with mode 0600, subject to umask. A
subsequent descriptor-close failure can leave an unreported file. A pathname
output error triggers one best-effort unlink. A late stderr failure can leave
the complete printed name and the file while the command returns failure.

Bash can terminate the pipe read before consuming the entire report. Under
ordinary quoted-variable expansion and returning prefix reads, the shell accepts
the literal directory and basename prefix followed by exactly eight characters.
Incomplete reports stop before any copy or cleanup. The trailing printed newline
is distinguishable because every candidate ends in an ASCII letter or digit.

The `install -T --` command treats the staged operand as a file and applies
the GNU default mode 0755. With two admitted regular-file descriptors, the copy
path first attempts a clone. On a clone I/O error it attempts to unlink the
new destination. Other clone errors select the copy-to-EOF path after a successful
destination stat. GNU install checks the mover’s return, private mode setup,
both descriptor closes and final chmod. A failed copy can leave the private name
absent, empty, partial, complete with unconfirmed mode or fully installed.
GNU Coreutils 9.12 can diagnose a failed sparse-hole seek, return zero and
leave a shorter file with mode 0755. Before syncing or claiming a name, the
hook runs `cmp -s --` on the source and the exact staged entry. A byte mismatch
or comparison error returns 1 after attempted private cleanup. The original
stays public. A wrapper argument spelled `-` is read from `./-`.
Equal distinct ordinary files usually require a second full read of both files.

On stable regular files shorter than `INT64_MAX`, the GNU comparison’s zero
status implies equal byte sequences. Known unequal sizes reject immediately.
Otherwise its buffered comparison fills each side through short reads, compares
every common byte and checks for unequal end positions. Open, transfer and
explicit close errors can report trouble. Identical pathnames and matching
regular-file identities can return early. The law assumes stable path bindings
and contents through publication, trustworthy descriptor lengths and identity,
Linux read/seek behavior, allocated aligned buffers and native memory comparison.
Hooks may lose acknowledgements. The model preserves the permitted private
states until known-name cleanup. A successful claim requires hard-link support
for the regular staged file. Linux supplies atomic link creation and `mv --exchange --no-copy`
uses atomic exchange on the stated entries. A successful `sync` confirms the
specified file or directory. Unlink acts on exactly the requested entry.
Persistence assumes a previously durable vendor and storage that honors the
syncs. Recovery before the final sync depends on the filesystem.
[Bash status semantics](https://man7.org/linux/man-pages/man1/bash.1.html) · [Rename semantics](https://man7.org/linux/man-pages/man2/rename.2.html) · [Linux fsync semantics](https://man7.org/linux/man-pages/man2/fsync.2.html)

For ordinary nonempty pathnames outside Bash’s special `/dev/fd/` and
`/dev/std` prefixes, the preflight proof checks both conditions from the hook’s
tokens through the pinned Bash parser and evaluator. The first failing regular-file
or effective-execute check stops the remaining calls. If the hidden entry’s
target stat fails, Bash checks for a symlink with lstat. Two failed lookups
permit allocation even when the hidden entry exists but cannot be inspected.
The no-replace link resolves that uncertainty. The syscall results, quote
expansion of the three path variables, and diagnostic writes are premises.

For each returning cleanup on an admitted non-directory FTS root, GNU `rm -f`
issues one `unlinkat` with the root’s directory descriptor, access path and
zero flags. On `EROFS` it retries metadata with no final symlink following.
GNU accepts `ENOENT`, `ENOTDIR`, `EINVAL` and `EILSEQ` as missing, including
`ENOENT` from that probe. Success therefore does not certify removal. A
stream read or close error can follow an applied unlink. Bash’s `|| :` and
explicit `return 1` preserve the installation failure for every returning
cleanup status. This check assumes FTS supplies the requested root and a
normal Bash function-return transfer.
[Staging refinement](../nix/tests/installer-stage.sh) · [Preflight refinement](../nix/tests/installer-admission.sh) · [Cleanup refinement](../nix/tests/installer-cleanup.sh)

The process gate restricts the actual Bash source to the modeled syntax and
derives its command graph, including the literal path operands and failure
branches. The proof enumerates the finite quotient of entry identities,
primitive effects, helper acknowledgements and sync facts. Each primitive
observes only the relevant classes. Path spellings, executable contents,
and the nonzero value of a helper status are arbitrary within those classes.
The safety law holds at every prefix, including before and after an
unacknowledged effect. CBMC checks the pinned Coreutils hard-link path for
the hook’s exact options and positional operands. Across arbitrary returning
stat and link errors, that path tries at most one physical link and leaves
an occupied name intact. The check assumes normal option parsing, stable
operands, diagnostics that preserve the namespace, and Linux’s link and stat
contracts. The pinned `sync -- PATH` proof checks that opening either
mode reaches the same operand and that the utility clears only `O_NONBLOCK`
before issuing `fsync` on the opened descriptor. Its normal success also
requires a successful close. A close failure can follow a completed sync.
The pinned Coreutils `unlink -- PRIVATE` calls libc unlink once on the
private operand and requires its success. The Linux libc refinement identifies
the selected primitive as `unlink(PRIVATE)` on x86-64 or
`unlinkat(AT_FDCWD, PRIVATE, 0)` on AArch64. For two distinct existing
entries admitted by Coreutils metadata and overwrite checks, the `mv`
projection follows the option branches, ordered operands and returned status
through gnulib and glibc. It issues one Linux `renameat2` with
`(AT_FDCWD, HIDDEN, AT_FDCWD, PUBLIC, RENAME_EXCHANGE)`. Unsupported calls
fail without copying or removing either entry. This result assumes normal
option decoding, successful utility finalization and the named syscall
contracts. The exchange projection starts after Coreutils admits its two operands. Command
startup remains external.
A process can still fail or lose its status after issuing the filesystem
operation. Native tests check that the pinned tools issue the
corresponding Linux operations, apply injected errors and distinguish killing
the installer from losing only a helper's reply.
[Source proof](../nix/tests/installer-proof.py) · [Link refinement](../nix/tests/installer-link.sh) · [Sync refinement](../nix/tests/installer-sync.sh) · [Release and exchange refinement](../nix/tests/installer-exchange.sh) · [Linux unlink refinement](../proof/native_unlink.rs) · [Installer fixture](../nix/tests/install-adjacent-wrapper.sh)

## Response-file reuse

A regular file can report zero length and still yield bytes. GNU libiberty
seeks to determine how many bytes to consume, while the Nixpkgs response
expander reads to EOF. Inspection checks that both approaches agree before
interpreting arguments. [Bounded reader](../src/files.rs)

A response-file inspector can flatten the parsed words to find the effective
output or other options. An adapter that changes an argument and then invokes
the original tool must also retain the outer argument positions and nested
file boundaries. Replaying a large expanded list as argv can exceed the
kernel's size limit. The API already shares temporary input storage and
descriptor ownership across grammars.

- `winnow_args::response::expand` handles recursive GNU-style `@file` input and
  yields borrowed byte words for inspection. Its public expansion returns a
  flat list. Its independent `split` function takes UTF-8 text.
  [winnow-args response API](https://docs.rs/winnow-args/latest/winnow_args/response/index.html)
- `argfile` expands a single prefix and reads the file as UTF-8 before invoking
  its parser. It fits applications that own a compatible response-file format.
  [argfile implementation](https://docs.rs/argfile/latest/src/argfile/lib.rs.html)
- `shlex::bytes` is useful for a deliberately POSIX-shell grammar. GCC
  supports recursive `@file` and both quote types with its own quoting
  and escaping rules.
  [shlex byte API](https://docs.rs/shlex/latest/shlex/bytes/index.html),
  [GCC response-file rules](https://gcc.gnu.org/onlinedocs/gcc/Overall-Options.html)

In a local probe, winnow-args 0.6.5 and GCC 13.3 agreed on the quoted values
from a nested `@file`. Winnow-args also preserved a non-UTF-8 input word
that argfile rejected. The POSIX shell parser treated an unquoted `#` word
as a comment.

The core shares traversal, limits, and replay across grammars. A grammar
supplies option grouping, response-file spelling, and quoting. The GNU parser
handles the common subset of libiberty's quoting rules and reports ambiguous
backslash sequences as inspection errors.

For an empty word list, `option_group` returns `Empty` without invoking
the classifier. For a nonempty list it calls the classifier once with the
name before the first equals sign. An equals sign suppresses lookahead,
even for an empty inline operand. Otherwise the classifier sees the second
word if present, including a zero-length word. Plain options consume one
word unchanged. An operand consumes the suffix after the equals sign or
the next word. A missing required operand carries the original name bytes.
A classifier refusal preserves its cause, even if it describes a missing
operand too. [Grouping law](../src/response/option.rs)

For the four response operations the first terminal observation determines
the public result. A break is successful. A failure identifies the operation
even if two hooks returned identical I/O errors at the same path. A load
distinguishes resolution, reading, decoding and preparation. Resolution
failure names the requested spelling. Subsequent failures name the path
used for the read. A decoder or preparation failure leaves the bytes charged.
A grammar error identifies the rejected group, field, replacement or
structural check. An editor error retains the original callback error.
Storage failure and a refusal to encode a word have separate cases.
[Public error](../src/response/issue.rs) · [Failure law](../proof/response_walker.rs)

The optional filename and original I/O cause are recoverable independently
of the displayed text. A diagnostic writes the quoted filename first when
present. If that succeeds, it delegates once to the underlying error or
prints the structural reason. A failed write can leave a prefix. A failing
filename write suppresses the delegated call. The wrapped formatter can
run user code, so its own output and reply belong to this invocation.
[Diagnostic law](../proof/response_diagnostic.rs)

Inspection-only adapters can reuse the traversal and launch with the original
arguments. Replay supports working-directory and including-file lookup bases.
When a file-relative response is relocated, its unchanged nested references
become absolute. Grammar hooks materialize additional file-local syntax such
as Clang's `<CFGDIR>`. [Libiberty parser](https://github.com/gcc-mirror/gcc/blob/master/libiberty/argv.c) · [Clang configuration files](https://clang.llvm.org/docs/UsersManual.html#configuration-files)

Grouping sees the complete remaining suffix of this occurrence's input
and its source path. At the root these are the caller's original arguments
and no path. In a child they are the prepared words and the load's path.
Earlier edits never feed back into lookahead. An ordinary group supplies
its own typed word to the next callback, which sees the state left by the
preceding call. A visitor has no replacement channel. A rewrite transfers
its proposed owners only with an accepted replacement.

Each group supplies its original extent, prefix, and either an ordinary
callback or an include list with its scanner and encoder. The denotation
of a run gives its ordered effects, emitted values, required owner
occurrences and conditions for success. Consecutive parts concatenate
their effects and values, unite their owner sets and require both parts
to succeed. Fields emit splices at original byte offsets. An include group
renders those splices in its final word. Each group emits the preceding
words unchanged. A finished frame's argv is exactly the concatenation of
these emissions, and the caller retains every staged occurrence it names.
The same run determines whether any callback selected a change, including
a replacement equal to the original bytes.

A changed child is staged. Its final words determine the possible calls.
The walker asks `Syntax::can_encode` once per occurrence in order. A first
refusal ends that prefix, reports the zero-based position at the child's
path and skips both encoding and storage. Otherwise it calls `Syntax::encode` once
on the whole list, even for zero words. Storage uses that reply. On failure
the staging call preserves earlier owners and reports the failed
[operation and cause](#retaining-an-input) at the same path. The enclosing walk releases pending owners on error. These
rules govern returning callbacks. The adapter owns their side effects.

The built-in GNU grammar reports unsupported quoting at decode. It rejects
a replacement that would introduce another include at validation. Both
supply `InvalidData` with distinct source messages. Each exposes a
string payload through `io::Error::get_ref`. Empty-path and zero-write
errors also have fixed messages, but `get_ref` returns `None`. None
of these errors has a raw errno or directly downcasts to a typed
wrapper error. [I/O observations](../proof/response_diagnostic.rs)

The structural NUL check precedes validation. It cannot receive the validator's message.

For the GNU grammar, successful decoding of any input yields words the
encoder accepts. Re-encoding and decoding them preserves the argv and the
pinned C-locale tokens. The second rendering is byte-for-byte equal to the
first rendering. Quoting and whitespace in the original input may differ.
For arbitrary words the GNU decoder rejects their rendered image exactly
when a word contains NUL. [GNU word law](../src/quoting.rs) · [Canonical rendering](../proof/response_walker.rs)

An unchanged relative child is rebased during replay, and other unchanged
fields retain their original bytes. A failed
rebase is consequential only if replay would relocate the containing frame.
The driver reads each field before advancing to the next, so an error or
break exposes only the effects reached at that point. The shared driver
returns a break, the first error, or a completed walk with optional edited
arguments and their owners. A visitor exposes the break. A rewriter discards
pending output on a break and returns no replacement.
[Composition law](../src/response/model.rs) · [Field denotation](../src/response/paths.rs)

`visit` supplies one observation per reached word and has no early-stop
reply. `rewrite` can supply a replacement, absence or error, and likewise
has no early-stop reply. Both use the same input and limits as their
early-stop variants and preserve the first error. `Limits::default` admits
15 active include levels and a total of 67,108,864 input bytes. A caller
can choose other limits.

The optional `publish` feature uses `tempfile::TempDir` for private sibling
directories and normal-return cleanup. Keeping the producer's basename
preserves extension-based behavior. `NamedTempFile::persist` can rename an
already-created temporary file atomically. The producer here gets a fresh
path, then the wrapper validates, edits, syncs, and renames the resulting
file. [tempfile builder](https://docs.rs/tempfile/latest/tempfile/struct.Builder.html), [NamedTempFile::persist](https://docs.rs/tempfile/latest/tempfile/struct.NamedTempFile.html#method.persist)

## Rust implementation choices

The response-file rewriter uses `Cow<[Argument]>` to borrow argv until
the first replacement. Nested files already have owned token lists and can
be edited in place. The process supervisor uses `rustix`'s typed child PID,
signals, and process-group delivery helpers. It keeps the signal mask and
sender check tied to the Linux wrapper's invocation protocol.

The response walker uses `slice::subslice_range` to locate replacement spans
in the original bytes. Scratch leases use standard library file locking.
The process and scratch code use edition 2024 let chains.
[Rust slice API](https://doc.rust-lang.org/stable/std/primitive.slice.html#method.subslice_range),
[Rust file locking API](https://doc.rust-lang.org/stable/std/fs/struct.File.html#method.lock),
[Rust let chains](https://blog.rust-lang.org/2025/06/26/Rust-1.88.0/)
