# Design

## Denotational design

Start with what a caller can observe. A pure operation denotes a value for
each input. An operation with effects denotes the permitted histories and
resulting states for each request and starting state. Describe returns,
image replacement and termination. Include the observable prefix when the
operation has yet to finish.

1. State both when success is required and what failure leaves behind.
   A law about successful calls alone lets an implementation reject every
   input. State which assumptions allow the next operation to finish.
2. Compose operations by feeding the state left by one into the next.
   Preserve the order and identity of observable events, including earlier
   writes and callbacks when a later step fails.
3. Represent each fact once. Derive executable cases and public reports
   from it. If execution needs another representation, establish its
   correspondence where it is constructed.
4. Check the production entry point against the independent law. Record a
   change the check rejects and the assumptions it needs in the
   [verification inventory](./verification.md#work-status-and-next-steps).

### Domain laws

The [API index](./public-coverage.md) links the intended semantics to the
production proofs. The [Linux model](./io-model.md) gives the assumptions
behind native observations. The [wrapper guide](./wrappers.md) shows how to
use the interfaces.

Paths and arguments are Unix bytes. Offsets count bytes from zero and ranges
exclude the end. A path names an entry at a particular lookup. A descriptor
number names an open file only while its binding survives. Equal device and
inode numbers identify a match at the two observations. The binding can
change again before the next call.

## Byte transformations

**Ordered edits.** [ByteEdits](../src/byte_edits.rs) uses original input
coordinates. Let `x` be the input, `y` the value after earlier edits and
`d = len(y) - len(x)`. Replacing `a..b` with `r` gives

```text
y[..a+d] + r + y[b+d..]
```

The previous end starts at zero. Require `previous_end <= a <= b <= len(x)`.
After range conversion, a violation panics with the builder unchanged.
Insertions at the same position appear in call order. `finish` returns
`None` exactly when no edit was accepted.

**Quoting.** [Splitting](../src/quoting.rs) recognizes separators outside
quotes. For each backslash escape the handler receives the current quote and
escaped byte once. Skipping the byte still creates a word. Rejection stops
at that escape. Unclosed quotes and a final backslash fail at EOF. The
caller retains the handler's state. Double quoting escapes backslashes and
double quotes. With those escapes accepted literally and double quotes
enabled, splitting the quoted lines on unquoted newlines recovers every
word, including empty ones.

**Path maps.** [PathPrefixMap](../src/path_prefix_map.rs) uses the first
`BUILD_PATH_PREFIX_MAP` row from one protected environment read. Absence
gives an empty map. Ignore empty entries between colons. Each other entry is
`target=source`, with `%#`, `%+` and `%.` encoding percent, equals and
colon. Malformed entries fail. The last matching source wins even over a
longer one. A source prefix must end at the end of the path or on either
side of a slash. An empty source matches every path. Replace just the
matched bytes. No match gives `None`.

**Store references.** A [candidate](../src/nix_store.rs) is any 32-byte Nix
base32 window. Scan the sampled length of the selected file description from
offset zero. A length shorter than 32 needs no read. Otherwise, scan complete
blocks until the first match or read error, counting matches across blocks.
Block order fixes the offset and requested length from the sampled size.
A successful block contains the corresponding range of the admitted image.
Its successor is eligible only while the preceding image prefix has no
candidate. On failure the returned error belongs to that block and retains
its raw transfer prefix on the same description.
Strip the supplied store directory as a Unix component prefix. The first
remaining component must contain a candidate, hyphen and nonempty name. No
later `..` is allowed.
The caller decides which references are incidental.
[Blanking](../src/nix_store/blank.rs) replaces leftmost nonoverlapping
matches in the original bytes with 32 copies of `e`. Match either a
particular hash or any candidate. Length is unchanged and the result reports
whether any bytes changed. Repeating the same operation changes nothing
because `e` is outside the alphabet.

## Artifacts

### Public positioned reads

An [Artifact](../src/artifact.rs) denotes an open regular file
with its recorded length. File admission rejects append mode. Keep the open
description, flags, length and bytes stable outside the requested edits,
including through aliases held by callbacks.

Admission observes the borrowed descriptor in order. An unsuccessful
status request or a nonregular file ends the attempt before any flag
query. Otherwise query the flags of that same descriptor. Report the
first system error or reject append mode before comparing an expected
length. A standalone borrow accepts the observed length. A producer
supplies the earlier length and requires a match. Neither path changes
the descriptor table. The same description and the observed flags and
length must describe the bytes lent for positioned operations.

A range fits exactly when `offset <= size` and `count <= size - offset`.
This admits an empty range at EOF. An invalid range causes no allocation or
file operation. A successful read owns the selected bytes. A whole-file
snapshot is the same read at offset zero with the recorded size. `read` and `is_elf`
borrow the artifact mutably for the operation. Both preserve its bytes,
recorded size and seek position, including on failure. `is_elf` tests just
the four magic bytes and skips the read on a shorter input.

### Artifact file mutation

A write replaces its interval. File writes check append mode before
transfer. A failed buffered write may leave a prefix applied. Direct I/O can
leave the attempted interval inconsistent. A later operation sees the
surviving bytes.

A whole rewrite offers one complete snapshot to the editor. A read failure
skips it. An editor error or `Ok(None)` causes no write. A replacement may change
the file length. A successful resize updates the
recorded length immediately, even if the later write fails.

### ELF sections

The [editor](../src/artifact/table_driver.rs) reads little-endian ELF64
fields from fixed-width records. Identification must be current. File
version zero is invalid and `EV_CURRENT` is accepted. Neither consults the
version policy. Any other version calls the caller's `FnOnce` exactly once,
after reading and identifying the header and before validating the tables.
Use the answer returned for those fields. Refusal yields an unsupported
version error without another read. A later failure preserves the effects
of the call. All admitted versions share the [layout rules](../src/artifact/elf.rs).

If the mode check fails, neither callback runs. Retire the unused editor
before the unused policy on that path. Once the mode check succeeds,
admission consumes the policy or drops it before planning and before the
editor runs or is dropped. For `EV_CURRENT` the unused policy lives through
the metadata reads but not the first planning allocation. Callbacks and destructors must preserve the
stable image and file status used for admission.

[Metadata admission](../proof/artifact/elf_wire_tables.rs) requires a header of at
least 64 bytes and a direct section count below `0xff00`. The section table must
have a nonzero offset and 64-byte rows. A direct count of zero selects
`sh_size` of row zero, which must fit in 32 bits. Require a complete
nonempty table starting with a null row. Resolve an extended string index
and program count (`0xffff`) from `sh_link` and `sh_info` of this row.
Direct string indices must be below `0xff00`. The resolved name index must
select a string table after row zero. Reject compression before checking
the table's bounds or the program headers. The string table must fit and
be empty or begin and end in NUL.
A nonzero program count requires a nonzero offset and a complete table of
56-byte rows. A zero count requires offset zero. The ELF header and both
table spans must fit the sampled image. Planning uses those endpoints and
the same sampled length.

For a stable image, inspect at most four metadata ranges, in order.
Read the first 64 bytes only when present, then the first section row only
for an extended section count, then the complete table, then its strings.
These are separate requests, even if their ranges overlap. An out-of-bounds
request rejects the format without allocation or I/O. A valid empty range
needs no I/O. File reads keep the first allocation or transfer error and
issue no later request. Each nonempty request supplies a distinct owned block.

Each nonempty metadata borrow starts at its declared offset. Names run from
the row's index to the first NUL. An empty table permits only index zero
for unnamed sections. Use the same row's payload coordinates. File-backed
ranges must fit the sampled image. An empty range may start at EOF.
Skip `SHT_NULL` and exclude `SHT_NOBITS` from editing. Reject a matching
compressed file-backed section. A nonempty selected range must be disjoint
from the headers and every other nonempty section. Unselected sections can
overlap one another.

Finish validation before any payload callback. Visit matches in table order
using their original names and bytes. Each approval writes back to the same
offset and length. Success reports whether any callback approved, even for
an empty or identical payload. The first failure stops the visit. Earlier
approvals survive and bytes outside approved ranges stay unchanged.

### Archives

[Archive](../src/archive.rs) and metadata normalization share one archive
format decision. A short or unrecognized input gives `Ok(None)` when
opening and leaves metadata untouched. A header visit follows
physical member extents, including special members. A break or error leaves
later headers unread. `date` trims ASCII padding.

For a stable image, thin visits and normalization use the same physical
header rule. EOF and a short trailing header issue no further read. A rejected
full header consumes exactly the read that exposed it.

[Thin member visits](../src/archive/thin.rs) on an ordinary archive return
`Continue` without reading. On a thin archive walk physical headers from
byte eight. Only `/`, `/SYM64/` and `//` have stored data. Skip symbol tables.
At the first `//` load the declared name bytes once, without the pad byte.
An empty table requires no allocation or read. Reject another `//`, a
short layout, an unrepresentable length or a failed allocation before
issuing the corresponding table read.

For each external member call the visitor once with the physical header
offset and the borrowed path, in order, including repeats. GNU inline
names end at the first slash or, if absent, the first space. `__.SYMDEF`
is an ordinary filename. Reject BSD `#1/` names. A GNU reference needs an
earlier name table. Parse its decimal offset and check any nested decimal
member offset after `:`. A nested member names its containing archive.
Require the start of a whole entry ending in `/\n`. Empty names and NUL in
a name are invalid. The path borrows from the current header or the selected
offset in the loaded table.

A break, callback error, read error or format failure stops immediately.
Earlier callback effects survive. No later header, table or callback runs.
A new visit starts again at byte eight.

[Normalization](../src/artifact/metadata.rs) plans all changes before
writing. A failed read returns the original I/O error. Only the bytes of
a successful read can establish a malformed header. Set date, UID and GID
to padded zero in physical order. Preserve
blank GNU name-table metadata and leave nonarchives untouched. After success
a second normalization needs no writes.

## Files and owners

### Regular inputs

[open_regular](../src/files.rs) requires both the followed path and the
opened file to report a regular file. A failed or nonregular lookup stops
before open. The name can change between probes. Only the descriptor
sample supplies the device, inode and length of the returned `FileVersion`.
Empty means that length is zero. The caller receives the sampled owner
on success. A refusal after open releases that owner, even when the
descriptor sample fails. A close error leaves the original result intact.

`read_regular` measures that file, checks the budget, rewinds and
reads up to one byte beyond the measurement. Success spends exactly the
returned length. For a stable stream, success returns the whole file.
A short file stops at EOF. A long file stops one byte beyond the measurement.
Either mismatch leaves the budget intact. A later parse failure keeps the
charge. Errors preserve the failed operation and cause or the mismatched counts.

Read, staging, rewrite and response failures retain each supplied `io::Error`
intact. Its OS code, category and any custom payload remain observable through
`io_error` or the stored source. A diagnostic conversion for a read or input
rewrite returns that same error when present. For a structural read refusal it
wraps the typed `ReadError` instead. A response conversion always wraps the
complete response error, including any path and original cause. The outer
category follows the original error or the structural reason. Only an
unwrapped OS error exposes its code at the outer level.

`same_file` compares device and inode. `special_file` requires a successful
followed lookup of a nonregular entry. A mapped working directory requires
an absolute replacement for the observed cwd and matching identities for `.`
and that replacement, in that order. A failed observation gives `false` for
the special-file query or `None` for the alias.

### Retaining an input

An [anonymous file](../src/files/staged.rs) starts empty, seekable and
close-on-exec. Its `/proc/self/fd/N` spelling depends on the descriptor
table of the process resolving it. [InputFiles](../src/files/staged.rs)
retains each staged image at a slot above stderr. `reserve` instead gives
the caller a separate writer sharing the retained file description.
Creation, write and duplication errors remain distinct. A failed positioned
write leaves the acknowledged prefix on the private file until retirement.
On a low slot, finish writing before duplicating and release the original
after the duplication attempt. Failure releases any candidate, adds no
owner and preserves the existing bindings at every step. A late close error
neither replaces the primary error nor permits another close.

`stage_rewrite` releases the input before invoking the editor on a complete
read or dropping it unused. Only a requested replacement goes to storage.
Use the descriptor table as the editor left it, including on failure.
For example, if the editor takes the last free slot, creation of the
replacement fails. The editor’s file is neither closed nor registered.

### Scratch leases

[ScratchDirectory](../src/scratch.rs) anchors a relative path at
acquisition. A relative spelling observes the working directory once,
including a possible failure. An absolute spelling needs no such
observation. Both the lease and output reservation use the path returned
by that call. Resolution preserves the caller's live descriptors.
Require an ordinary final directory name and a single ordinary
marker component. Open the anchored entry after creation succeeds or reports
`EEXIST`. A subsequent open returning `ENOENT` retries without a lease.
Other terminal errors preserve the original cause. Check for the effective
user and permission bits `0700` on the same open directory before and after
the blocking lock. The next lookup of the anchored entry must match the
post-lock identity. Each attempt starts where the preceding one ended.
An open miss has no descriptor to close. A missing or changed binding
after locking requires closing that candidate before trying again.
Preparation uses the matching descriptor. Failure retires it before
returning the original cause. A refused mode or owner ends the checks
at that observation. Accept an unmarked directory only if empty. Inspect the
marker entry itself. It must be a regular empty file with the same owner and
one link. A valid marker allows clearing old entries in enumeration order.
Each successful non-marker visit removes that child before requesting
another entry. A repeated marker is harmless. Under the [listing
assumptions](io-model.md#directory-streams-during-recursive-removal),
end of stream leaves only the marker. Read each selected entry's type
before removing it. A type error leaves that entry untouched.
A removal error returns the original cause and can leave a
pruned subtree. Progress requires eventual lock acquisition and stable
bindings. A metadata failure after creation can leave the new marker.

Acquisition returns the anchored path and locked file together. Command
setup borrows that file to make an inheritable duplicate. Release consumes
the original lease. A returned I/O failure retains the error from the
failed operation. The errno describes the kernel reply when available.

Release reopens `.` relative to the lease and closes the original even if
reopening failed. It may remove the tree only after acquiring an independent
lock and matching the reopened directory to the anchored entry. Every exit
closes any reopened descriptor. A descendant can keep
the original lock alive. The report distinguishes a busy lock, a detached
name, failure before removal, possible partial removal and success. Drop
attempts release without a report. Keep the bindings stable and the tree
free of unrelated data, including mounted subtrees. Only a failed
removal produces a drop warning. Explicit release returns that error
and leaves no second cleanup or warning for drop.

[StableId](../src/scratch/stable_id.rs) renders the 64-bit FNV-1a hash of
the ordered fields, each followed by NUL, as 16 lowercase hex digits. Use
NUL-free fields. The identifier alone cannot establish ownership.

## Response-file reuse

One [walk](../src/response.rs) starts with the caller's entire argument
list, no enclosing file, no staged owners and the supplied depth and byte
limits. The defaults are 15 active include levels and 64 MiB of file input.
Depth bounds the number of active includes on one path.
Returning to a sibling restores the depth available at its parent. Each
successful file read spends bytes from one shared budget, even when a
sibling names the same file. Exhausting the budget preserves the prefix
already delivered to the callback.

The callback chooses `Keep`, `Replace` or `Stop` for each effective argument.
A completed file needs staging exactly when its subtree contains a
`Replace`, even if the bytes are identical. A staged child supplies the
path its parent must spell. Otherwise a file-relative grammar may be
asked to spell a rebased reference when the child returns. Refusing
that spelling matters only if the parent needs relocation. With only
`Keep` and `Stop` there is no stage and no ownership transfer.

```mermaid
flowchart TD
    item{Next group or include field}
    item -->|None| finish[Finish this level]
    item -->|Word| callback[Call the editor]
    item -->|Include| load["Load, decode and prepare the file"]
    load --> child[Walk the child to completion]
    child -->|Changed| stage[Stage the child and replace its include]
    child -->|Unchanged| item
    stage --> item
    callback -->|Keep or valid replacement| item
    callback -->|Stop| stop[Discard changes and return Break]
```

- **Grouping.** Group the unedited suffix in its original source context
  (`None` for argv, the source path inside an included file). Deliver the
  exact typed word from that group to the callback. An inline equals sign
  suppresses lookahead even for empty operands. Plain include fields take
  consecutive nonempty runs between separators.
- **Replacement.** A replacement owns its bytes and the inputs that
  those bytes need. Append exactly those owners in order before checking
  the prefixed word, even when the replacement bytes are unchanged. Reject
  NUL before calling the validator. Keep every transferred owner live through
  the editor's destructor on a returning error. `Keep`, `Stop` and callback
  errors transfer no files. Inputs the callback retains or drops remain
  its responsibility. Earlier replacements and internal stage owners stay
  private and occupied throughout each callback. Reopening a staged path
  yields a separate owner and may allow changes to the contents.
- **Replay.** Preserve group positions and file boundaries. Stage a file
  only from the completed, changed replay of that occurrence. A replacement
  at index `i` changes the sequence `w` to `w[..i] + [new] + w[i+1..]`.
  Keep the original argv borrowed until the first replacement. Retain the
  supplied bytes for that word and copy only the surviving words. Rebase
  unchanged relative references on relocation.
  Validate final words in order to the first refusal. Encode a fully accepted
  list once, even if empty. The supported [GNU decoder](../src/response/gnu.rs)
  recovers those words. Child replay needs compatible syntax and stable files.
- **Stop or error.** `Stop` returns `Ok(Break(()))`. A completed traversal
  returns `Ok(Continue(None))` if unchanged and `Ok(Continue(Some(args)))`
  with the prepared command if changed. Break and error discard pending
  changes and release all transferred owners once in retention order.
  Earlier callback effects survive. A failed write can leave a prefix. The
  first failure keeps its phase, available path and cause or refusal position.
  At the depth limit report the requested target after any file-relative
  rebase, not the including file. An unspellable staged name has no source path.
  Format the cause only after writing the quoted path, when present.

The reply ledger records the depth-first prefix, including completed siblings
and the group or field where traversal stopped. The raw cursor identifies
one call to the field parser. The selected span can start later. Its start,
together with the parent occurrence and group position, identifies the
child's read, return and any subsequent spelling of its path. The parent
asks for that spelling only after the child returns. The field parser's
resume cursor need not be the end of the span.

A staged path takes priority over rebasing the original name. An unencodable
staged path fails immediately. Refusing an optional rebase leaves that field
intact and matters only if the enclosing file finishes with an edit. A stop
or earlier error takes precedence. The [interval law](../src/response/chronology.rs)
uses the frame's original source and words, the edits in the completed
prefix and the actual encoding replies. No second list of visits or stages
is needed. Each successful stage identifies its position among all retained
owners, including those transferred directly by callbacks.

For GNU syntax the classifier takes one word at a time. A nonempty
include has a single field. Its occurrence is the path of group indices
and field positions from the root. Two references with identical spelling
can therefore have different edits. Compare the original expansion to
the callbacks up to the cut. After completion, compare the installed
expansion to the accepted words. For an unchanged walk, pass the original
arguments, not an empty list or the expanded words. This requires the tool's
arguments still to be the ones walked. A changed walk instead supplies its
own arguments and owners. Only a stage for that occurrence can replace its
original file evidence. The [file assumptions](io-model.md#response-files)
also delimit agreement with the vendor.

## Commands

### Entry and transfer

[Standalone mode](../src/process/invocation.rs) looks up `/proc/self/exe`
once, including any buffer growth. Use that path and an explicit name or
its basename. Launcher mode skips the lookup. It consumes leading `--`
options and requires an absolute launcher path with a file name. Keep
private options out of vendor arguments. Preserve the captured `argv[0]`,
even if empty. Only a missing word defaults to the selected name.
The [argument cursor](../src/process/arguments.rs) supplies these words once.
The [launcher partition](../src/process/command_words.rs) supplies the
admitted path and both command word lists. Both modes construct a
[Tool](../src/process/tool.rs) directly from that path. The normal vendor
path is `.<name>-wrapped` beside the shim.

Startup failure skips the adapter. Otherwise call it once. A returning
success supplies the low eight bits of its integer. A startup or adapter
error gets a diagnostic attempt and byte 1 if the attempt returns. A
caller-supplied formatter can act during the attempt.
[Diagnostic effects](io-model.md#reporting-and-completion)

Tool keeps the vendor path, installed path and argument zero distinct.
`command_prepared` takes the replacement words and owners for that command,
or uses the Tool's current words if the replacement is absent. The built command
keeps its files for repeated spawn attempts. Each new prepared command supplies
its own owners. Every command uses the selected program, argument zero and
argument bytes in order. `forward` supplies the Tool's current words.
Successful exec replaces the image at the same PID. A returning exec failure
retains completed hook effects and the original Rust error. Copy the program
name as Unix bytes before releasing the command. After release, attempt to
ignore `SIGPIPE`. Only success permits a diagnostic with the wrapper name,
program and error. Either returning path yields 127.

The [static shim](../src/bin/tool-wrapper.rs) captures argv before one
`/proc/self/exe` lookup. The absolute target supplies the parent and
filename. Failed lookup and missing name each call for one diagnostic,
no exec and status 1. With a name, skip the startup diagnostic. After
successful setup, attempt the adjacent vendor with the original argv,
environment, cwd and signal mask. A returning setup or exec error yields
127. Normal shutdown exposes the chosen byte to the reaper. Abort,
interrupted shutdown and successful transfer leave different histories.

### Deriving command descriptor inheritance

A supervised launch checks standard slots in order from zero. The guard
reserves any missing slots before the one spawn attempt and releases the
reservations on return. A reservation failure prevents the spawn.

A reservation preserves what exec would inherit from each standard slot.
An absent slot stays absent in that view even while the guard holds a
placeholder. In the child, closing the private channel reader precedes
stream setup. Each redirection takes the description selected at fork
from a slot above stderr. No standard stream move can change a later
source or the private writer. An inherited stream keeps the caller's
exec view. These are the bindings at hook entry. Subsequent hooks can
change them, including the restoration below.

Command construction observes the saved caller state before converting
a caller-supplied argument iterator. A conversion may itself change the
saved state. Register any required restoration first, then the staged
files in argument preparation order. An empty batch adds no hook.
Rejection of a word containing NUL persists across later additions.

The pre-main hook records standard slots whose flag probes failed and
whether `SIGPIPE` was observed ignored. Interrupted probes retry. Other
probe failures count as absent slots or default `SIGPIPE`. Before exec, mark
the selected slots close-on-exec in order, even after redirection. An
already absent slot qualifies. Each successful mark preserves the open
description and any directory binding. The first other error leaves the
earlier marks in place, reports that errno and prevents further marks,
signal restoration, later hooks and transfer. Deferring closure keeps a
spawn error channel usable until exec. Restore an observed ignored
`SIGPIPE` after the slot checks.

[Staged inputs](../src/files/inheritance.rs) must retain their open
descriptions across exec. Enable in order, stopping on the first failure
and reporting its errno. The successful prefix stays inheritable until the
command drops unless a later hook changes those flags. Dropping the staged
callback closes its slots once in order, without further flag changes,
even after partial setup or no invocation. Those closes precede later
capture destructors, the SIGPIPE guard and any diagnostic. This requires
exclusive control over the slots and a Linux close that consumes its
descriptor.

A borrowed scratch lease adds a command-owned duplicate above stderr. A
caller hook may close or replace the source slot in the child. The child
must still inherit the original open description. Hooks must preserve the
private duplicate and any staged slots they follow. A child or another
owner can retain an alias after command retirement.

Run the ordered caller and file actions before the saved child setup. A
failed action stops this prefix before parent-death registration. The child
attempts the saved signal setup once after all actions succeed.
The fork records the saved setup separately from the actions whose owners
the parent retires.

### Deriving native signal state

[Supervision](../src/process/launch.rs) requires a single-threaded caller
with exclusive control of signal state, receipt and child reaping. Block the
watched set and install a waitable `SIGCHLD` disposition. Changing the
disposition can discard a pending notification, even if launch fails. A
later notification may concern another child. Only a wait establishes what
happened to the supervised child.

With `SIGCHLD` blocked and waitable, a pending notification survives fork,
including rejection. It must appear in the sample before restoration unless
a receive could have consumed it. Restore the saved disposition before the
mask. Failed setup can require mask rollback. Record each result separately.
Restoration can discard or deliver a pending notification. See the
[libc-specific rules](./io-model.md#process-effects).

The child registers for parent death before querying the visible parent.
A registration error returns unchanged. An absent or different parent
ends the child with status 127. Neither case attempts signal restoration.
Only a matching parent permits both calls, using the pair saved before
launch. A failed disposition change still requires the mask attempt.
The child returns the first error to the launcher. The supervising parent
keeps both replies in its report.

### Selecting the launch group

Share the caller's group exactly when the controlling terminal opens,
the local group number is positive and either that group is foreground
or a standard stream has a positive foreground group. Request the local
number when sharing and zero for a child-led group. This is a request.
The child can still fail to set its group.

The order matters. A failed open ends selection. After a successful
open, sample the local number and query the terminal owner only for a
positive number. Close the owner even if the number was invisible. For
a visible group with no foreground match, probe stderr, stdin and stdout
through the first positive reply. An error or zero cannot establish a
match. A vacant stderr can hold the temporary owner, so probing it before
close would observe the wrong object.

The [selector](../src/process/group.rs) and the [native history](../proof/process/native_group.rs)
use the [same reply order](io-model.md#process-effects). The caller's
descriptor bindings must survive the complete operation.

### Reporting child preparation

Under exclusive descriptor access, keep internal allocations above
stderr without changing what an inherited standard stream names at exec.
Hold a close-on-exec placeholder for each missing slot. On any ordinary
return, retire those owners in reverse order. A reservation failure
prevents spawn and preserves the failing operation's errno.

One ordinary fork has a birth identity, a command, prepared streams and
two private channel endpoints. The child closes the reader and attempts
stream remapping, credentials, the working directory and the process
group in that order. The first fatal reply ends preparation. Earlier
effects remain visible. Later preparation steps and callbacks are skipped.
Cleanup can still close temporary stream owners before the child reports.

When the child reports that failure, the writer sends its errno. On a
returning parent path, delivery of the packet requires a wait for that
birth's PID before the reader closes. The launch report must preserve
the first fatal errno, even when restoration also fails. A successful
wait can describe a traced stop. If sending fails, EOF can instead admit
the child for supervision. Neither EOF nor a numeric PID identifies a
successful image replacement. See the [channel assumptions](io-model.md#supervised-command-admission)
and [distinguishing checks](verification.md#process-lifecycle).

### Deriving process completion

[RunReport](../src/process/launch.rs) keeps the command outcome separate
from restoration. Setup and launch failures retain their original errors. An
accepted spawn identifies one direct child. Silence on the private error
channel alone cannot establish that the vendor ran.

- A terminal wait consumes that child once. Preserve the full wait word,
  including signal and core-dump bits, through Unix status conversion.
  Request job events with `WNOHANG | WUNTRACED | WCONTINUED`, probe
  cleanup ownership once with `WNOHANG`, or block after the termination
  request with no flags. Retry `EINTR` when monitoring or reaping.
  An interrupted ownership probe ends cleanup with its error.
- A successful synchronous receipt supplies one Linux signal number and
  its origin. A child change wakes the waiter. A forwarded signal must
  have the exact number received, including which stop was requested.
  Forward to the private group or, in a shared job, the child. Skip a group
  request for PID 1 because Linux interprets `-1` as a broadcast. Make at
  most one attempt per receipt and continue on a send error. In a shared
  job, skip kernel interrupts, quit and stop broadcasts and poll
  again before forwarding continue. A user-sent continue in that job needs
  a current child stop. A matching stop request and observed child stop
  require a suspension attempt before the next signal receipt. A live
  wait with a current stop consumes the request even if the signals differ.
  A continued wait clears the stop and the pending request.
- Implicit stdout and stderr pipes are fatal. A fatal supervision error
  stays primary even if cleanup reaps the child. Report cleanup and any
  unrestored stop disposition separately.
  `ECHILD` ends access. Otherwise probe ownership before attempting to
  terminate a live child. A successful termination request or `ESRCH`
  allows a final wait.
- Progress assumes the child eventually becomes waitable, fair scheduling
  and notification, returning calls, finite interruption runs and resumption
  after stops. Once a wait samples a waitable child, finishing requires no
  further signal receipt.

[Completion](../src/process/producer.rs) starts after command retirement.
Release scratch on every outcome, then invoke the callback if and only if
the child returned the exact zero wait word and restoration succeeded.
Otherwise drop the unused callback. Keep the report alive through both
steps. This gives the same order to the callback's captured destructors
on wrapper errors and child failures. A nonreturning destructor prevents
all later effects. A completed callback supplies zero or its own error.
A refusal uses the CLI projection below.

The configured command determines what runs. A raw run needs only the
command and an optional lease. The output helpers run the supplied or
prepared command without a lease or an implicit launch diagnostic.
They borrow the report to decide whether to edit and drop an admitted report
before editing. On refusal, direct editing discards the editor without another
lookup. Staged publication attempts directory cleanup before dropping the
editor and then the staged path. Both return the original report in
`ProducerReturned`. A cleanup failure stays separate from that report.

`into_cli_status` maps setup and supervision failures to their primary
errors, launch failure to a diagnostic and 127, and a zero word with failed
restoration to the first restoration error. Other terminal words retain priority
over restoration. A normal exit supplies its code. A terminating signal
requests reproduction in the wrapper after resource release. Reset the
disposition first. Only admission to the singleton set permits unblocking
and raising that same signal. A returning unblock error still permits the
raise. Termination during any of these operations ends the history there,
with no returning status. If propagation
returns, the fallback is `128 + signal`. A caller-supplied word with neither
exit nor signal status yields 1.

## Outputs

Both routes require finished writes and exclusive access. The [shared admission
step](../src/artifact/checked.rs) checks for a regular file of the expected
length with append clear. Pass that same file and its observed length to
the editor once. Preserve
its reply through artifact replacement or cleanup failure. Rejection by the
artifact admission step destroys the unused editor while the wrapper's file is
live. The staged route can reject an inspection earlier and close the file
before dropping the unused editor. An editor panic can leave writes. Unwind
drops the descriptor and attempts staged cleanup. Direct unlink and staged
rename require a returning editor.

### Direct editing

[GeneratedFile](../src/files/edit.rs) records absence or a singly linked
regular file before production. `edit_output` resolves relative names in the
command's cwd. Require a new or changed version and a matching opened file.
If the opened file fails the version check, release it before dropping
the unused editor. If the subsequent length or flags check fails, drop
the unused editor while the file is live.
After successful editing, an interrupted close counts as release. Other
close errors return `CloseFailed` and keep the path. A rejected open or editor
admission releases any acquired owner without replacing the primary error.

After editor error, keep the descriptor open through cleanup and then release it. Unlink only if a fresh lookup
finds the same singly linked regular file. Assume a stable binding from
lookup to unlink. Report the primary error and cleanup separately. Existing
handles may still see earlier writes after unlink.

### Deriving staged publication

[PendingOutput](../src/output.rs) inspects the full resolved destination
spelling during reservation. It retains the validated parent and basename
for the commit. Require a singly linked regular output. Initial absence
selects create-only rename. An existing regular file permits replacement.
Use the same open parent for the destination check, rename and directory sync.
Keep the staged entry and parent stable. [Filesystem assumptions](io-model.md#staged-output)

```mermaid
flowchart TD
    prepare["Check, edit, sync the file and recheck bindings"]
    prepare -->|Error| refused["NotPublished · rename was skipped"]
    prepare -->|Success| rename[Rename]
    rename -->|"Error, including EEXIST"| unknown["PublicationUnknown · installation is possible"]
    rename -->|Success| sync[Sync the parent directory]
    sync -->|Error| visible["PublishedDurabilityUnknown · rename succeeded"]
    sync -->|Success| durable["PublishedDurably · both syncs succeeded"]
```

Read `PublishReport.outcome` first. A declined producer gives
`ProducerReturned(report)`. Direct `PendingOutput::publish` gives
`Ok(())` on durable installation. Later writers can replace the file.
Check `cleanup` independently. A returning call reports the removal attempt
after every successful reservation.

The [publisher](../src/output/publication.rs) borrows one open file for
inspection, editing and sync. Its [proof](../proof/output/publication_commit.rs)
follows those operations on the native descriptor history. Only the
interval from the destination lookup to retirement of the parent can
contain the publisher's rename. The editor can have effects of its own.
A failed rename leaves all three outcomes possible for this installation.
A failed directory sync after a successful rename allows visibility with
or without durability.

## Adjacent installation

The [setup hook](../nix/install-adjacent-wrapper.sh) keeps the vendor public
until an atomic exchange. It compares the private copy with the source shim,
syncs the copy, claims `.<name>-wrapped` without replacement, releases the
private alias and syncs the directory. Exchange makes the shim public and
moves the original entry to the hidden name. Success requires a final
directory sync.

A returning failure propagates the status of `mktemp` or the final directory
sync when one of those commands fails. The other refusal and failure paths
return 1. The preflight checks report their own diagnostic. Utility failures
can leave diagnostics from the utilities themselves.

A helper can lose its reply after performing the operation. Once exchange
has been attempted the hidden name may hold the only original, so cleanup
must leave it alone. Failure can leave temporary names or an installed pair
with uncertain durability. The law assumes the [installer effects](io-model.md#installer-effects),
including stable bindings and contents, atomic claim and exchange, and
storage that honors successful syncs.
