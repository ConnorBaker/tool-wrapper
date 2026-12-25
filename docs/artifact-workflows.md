# Editing a producer's output

[Production storage](#production-storage) now uses the real artifact for
section edits and concrete file operations for whole rewrites. The
comparison below records how much the earlier prototypes left unproved.
The [two-consumer comparison](consumer-runtime.md) evaluates the ordered
plan with both process implementations, a new scratch lifetime and file authority.
The first artifact-only prototype on `review/ordered-artifacts` saved
478 filtered lines. The
[second comparison](#restoring-the-proof) recovered the format proofs
and traced the remaining 249 lines to storage and its callers. The
smaller storage implementation on `review/artifact-storage` still lacks
the native proofs. A [third experiment](#where-the-native-proof-composes)
on `review/elf-selection` shares selection with the native proof at
unchanged filtered size. All three local branches start at `ce9d0362c723` and keep the
public API and dependency graph.

## What has to survive

Two CUDA adapters need a successful producer's output edited in place.
`nvlink` accepts little-endian ELF64 and the adapter's particular legacy
CUDA versions. It blanks possible Nix hashes only in `.note.nv.tkinfo`.
A non-ELF output containing a candidate is an error. `nvprune` normalizes
dates, UIDs and GIDs in physical archive order. A GNU name table with
blank fields keeps its padding. Unrecognized files pass through.
`nvcc` also needs whole-text replacements that can resize a PTX file.

The [artifact law](design.md#artifacts) and [direct-output law](design.md#direct-editing)
give these consumers four distinct observations.

1. A failed producer keeps its report and whatever it wrote. An unchanged
   or unsuitable output cannot be edited as a new result.
2. A late format error forbids even the first payload edit. The supplied
   version predicate can already have run.
3. On success, each approved fixed-size replacement affects its own
   range. For disjoint ranges the final byte value is independent of
   write order. Callback effects, including approval of identical or
   empty sections, still follow table order.
4. On failure, earlier approvals survive. A failed buffered write can
   leave a prefix of that interval. Other handles still see those bytes
   after a successful cleanup unlink. Direct I/O has the weaker
   [interval guarantee](design.md#artifact-file-mutation).

The assumptions include stable file contents outside these edits, stable
flags and length, ordinary regular-file semantics, and a stable cleanup
binding. Rust borrowing alone cannot impose those conditions on another
descriptor or process.

## Where the implementation goes

The inventory for `ce9d0362c723` charges each filtered line in the library with `publish`
enabled once. The grouping describes responsibilities. It doesn't
estimate the size of a particular linked binary or the savings from
removing a feature.

| Responsibility | Lines | Evidence of demand |
| --- | ---: | --- |
| Process and diagnostics | 1,938 | Both consumers launch tools. Tujob distinguishes a supervisor failure with uncertain child state. |
| Artifact, archive, Nix scanning and file coordinates | 1,442 | CUDA writes both formats. Tujob's `core/src/entries.rs` needs external thin member paths and `tools/src/shared.rs` needs physical header dates. |
| Response files, quoting, prefix maps and byte edits | 1,143 | CUDA reconstructs arguments and PTX paths. Tujob uses option grouping and GNU syntax. |
| Files, installed opens, identity, inheritance, read budgets, regular inputs, staging and Unix paths | 1,094 | Both inspect ordinary files. CUDA also tracks fresh outputs, stages inputs and retains anonymous files. |
| Scratch | 582 | CUDA's `nvcc` keeps an owned directory across the command. |
| Staged publication | 540 | The public API and example require installation and durability outcomes. Neither examined client calls it. |
| Shared byte and decimal helpers, invocation and remaining items | 56 | Used across the above paths. |
| **Total** | **6,795** | |

Removing archive traversal would force a reader back into tujob.
Publication has a different audience and a separate failure contract.
The comparison keeps both. It targets the 1,005 lines in `artifact`
itself, including the bridge from the public editor to storage, ELF
inspection and archive mutation.

## Competing designs

The **whole-image** API gives every editor an immutable byte slice and
takes back an optional replacement. Both direct editing and publication
use the same operation as a text rewrite. This removes the public
artifact handle, positioned candidate scan, and incremental payload
transfers. It changes which reads, writes and allocation failures can
happen.

The **ordered** API keeps the file or slice as the authority for reading,
resizing and committing. An ELF or archive selector gets a read-only view
and a function for emitting one destination. The collector owns the
sequence. It gives the executor a single-use plan holding the mutable
borrow only after validation succeeds. An ELF destination is a range
whose bytes go to the callback. An archive destination is an offset for a
constant 24-byte field. A single ordered fold stops at the first error
and accumulates approvals without skipping later visits. The existing
archive visitor supplies the physical offset and field bytes together.

Only the overlap check needs address order. It sorts a separate set of
extents, including unselected data and headers. At a nonempty span, any
earlier selected end beyond its start prohibits admission. A selected
span must also clear the furthest earlier end of any kind. Empty spans
do not obstruct later spans. The two end positions summarize all earlier
constraints for a sorted input.

| Version | Library | CUDA library | Sum | Change in sum |
| --- | ---: | ---: | ---: | ---: |
| Current | 6,795 | 1,115 | 7,910 | 0 |
| Whole image | 6,073 | 1,114 | 7,187 | −723 |
| Concrete storage with original format machinery | 6,536 | 1,115 | 7,651 | −259 |
| New selectors with original storage | 6,433 | 1,115 | 7,548 | −362 |
| Both, with a detached destination list | 6,163 | 1,115 | 7,278 | −632 |
| Bind the list to its source and check overlap compositionally | 6,186 | 1,115 | 7,301 | −609 |
| Reuse the existing wire decoder | 6,291 | 1,115 | 7,406 | −504 |
| **Ordered, with append-only selection** | **6,317** | **1,115** | **7,432** | **−478** |

These are [filtered compiler expansions](measurements.md#redesign-size).
The two single changes isolate costs. The selector change includes
switching to the pinned `object` record types. Their implementation
lives in a dependency. Keeping the existing byte decoders costs 105
lines and retains the independent `object` oracle and the wire proofs.
The ordered design has 530 filtered artifact lines, down from 1,005.
The archive header grows by one line and removing an unused byte-loan
helper saves four. There are no CUDA source or lockfile changes in this
version. The two controls use the same caller source as the baseline.

Physical Rust lines under `src` go from 30,059 to 27,882 in the ordered
prototype. The artifact files account for 3,214 and 1,045 respectively,
including contracts, tests and comments. The separate `proof` tree grows
from 32,960 to 33,059 because the old proofs remain for comparison.
Some no longer build. These counts cannot establish an equivalent
reduction in verification effort.

On the AArch64 release builds, the `size` text column for `nvlink` changed
from 462,416 to 461,832 bytes and for `nvprune` from 449,992 to 451,720.
The source-bound version using `object` measured 467,810 and 453,930.
Every stripped file measured 529,304 bytes. Source size and installed
size answer different questions.

## Experiments that changed the decision

The tests built the real adapter binaries from CUDA wrappers at
`c6ca4fdb3137` with the common API migration applied. A controlled
adjacent producer installed a prepared inode. A second handle stayed open
across wrapper exit. The 37 cases covered version boundaries, extended
numbering, overlaps, compression, late failures, repeated matches,
argument and response-file selection, both archive forms, producer
failure, short writes and sparse inputs. Tujob at `a71ac7eccaf9` supplied
reader requirements by source inspection. This comparison ran on
AArch64 Linux without a GPU or a vendor linker.

* The first ELF match starts at 640 and the second at 512. A file-size
  limit permits 13 bytes of the first write. All versions report the
  write error and unlink the path. The whole-image version also changes
  the lower section. The original and ordered versions leave it intact.
  The [native regression](../verification/tests/producer_effects.py)
  uses two three-byte matches and a one-byte transfer, then checks both
  matches without the limit.
* The original and ordered versions edit a 1 GiB sparse ELF and a 1 GiB
  sparse archive under a 96 MiB address-space limit. The whole-image
  version returns an allocation error and unlinks each output.
* An internal caller applied a detached archive selection to an unrelated
  byte buffer. The bound interface rejected redirection, replay and a
  competing mutable borrow. A selector that sorted destinations by offset
  still passed the overlap proof and the executor check. It failed the
  native regression. Giving the selector only an append function made
  that attempted sort fail to compile. A selector could still choose to
  enumerate rows incorrectly.

## Verification boundary

The prototype's `proof/selection.rs` checks the shared field decoders,
archive header traversal including the physical offset, and pairwise
isolation for an arbitrary number of well-formed spans sorted by start.
Verus rejects supplying the next header position and treating touching
ranges as overlapping. Kani checks the actual collection and execution of
up to two arbitrary destinations, including refusal, approval, first
failure, order and visit count. It rejects reversing the collected list.
The earlier execution-only harness covered up to four destinations and
rejected short-circuiting after an approval.

Neither result connects every input row to the right emitted destination.
Whole-ELF Kani trials exceeded their time budgets. The larger collection
trial was stopped for resource use. There is no positive result for
those trials. Native tests distinguish the exhibited failures but
cannot quantify over all inputs or kernel behaviors.

The old proof crate first fails at the removed `owned_read.rs` import.
The prototype still needs the connection from ordered metadata reads to
selection, error and allocation precedence, correspondence between
sorted extents and emitted slots, and unbounded composition through
callbacks and partial file transfers. Admission, editor retirement and
the compiled caller checks also need reconnecting. Reversing the lookup
of the input rows **before** collection passed both focused checks.

## Restoring the proof

What does a single mutable borrow buy? Take the entry image, the
caller's requested name, the actual version decision and the two
reservation budgets. The observed metadata requests must form an
admissible prefix. They determine either the first error or the stable
sequence of selected ranges. Only that sequence can supply the payload
reads, callbacks and writes. For archives, use physical member order and
the separate 24-byte normalization rule. A second successful pass must
leave no work.

The experiment moved admission, selection and editing into one production
function, `sections::run`. The caller supplies the output, name and two
callbacks. It cannot substitute a plan. The proof equates the metadata
snapshot with the payload image on entry, then uses the result of each
operation directly in the next. This works for a source implementing
both interfaces under their contracts. The mutable borrow alone says
nothing about the file behind a descriptor or the allocator's replies.

| Configuration | Filtered library | With CUDA | Rust in src | Rust in proof | Verus scope |
| --- | ---: | ---: | ---: | ---: | --- |
| Baseline | 6,795 | 7,910 | 30,059 | 32,960 | Full root |
| Ordered collector | 6,317 | 7,432 | 27,882 | 33,059 | Isolated checks |
| Restore ELF drivers and join them | 6,530 | 7,645 | 28,835 | 33,063 | ELF under contracts, archive traversal |
| Restore archive normalization too | 6,546 | 7,661 | 29,311 | 33,082 | Both formats under contracts |
| Same joined driver with original storage | 6,805 | 7,920 | 30,113 | 32,960 | Full root |
| End the table borrow before editing | 6,795 | 7,910 | 30,085 | 33,021 | Full root with shared selection |
| Rescan protected rows for each match | 6,784 | 7,899 | 29,930 | 32,960 | Full root, changed reservations |
| Single traversal with headers as declarations | 6,803 | 7,918 | 30,034 | 32,960 | Full root |

These counts use the same expansion filter as above. The CUDA library
stays at 1,457 physical lines and 1,115 filtered lines. Physical counts
include disconnected proofs. The baseline has 6,772 further lines under
`verification`. The native prefix regression adds 34, and adapting the
compiled ELF check for the joined driver adds four. Together the three
trees shrink from 69,791 to 69,203 lines for the storage prototype.
That comparison includes the missing coverage described below.
Independently, on the production tree the descriptor harness adds 65
lines under `proof` and the stronger compiled check adds nine under
`verification`.

Restoring ELF costs 213 filtered lines. Replacing the remaining shared
collector with the archive-specific driver costs just 16 more. Holding
the format code fixed, restoring storage, admission, reads and whole
rewrites costs 259. This last difference agrees with the independent
storage experiment above. Keeping the entire original proof root while
joining the driver adds ten lines. The new composition theorem does
not discharge the old native simulation. It assumes the very connection
that simulation must establish.

The same 37 predictions held for all six new configurations and the
baseline. The following changes distinguish the scope of the evidence.

| Deliberate fault | What caught it |
| --- | --- |
| Reverse the row lookup or swap two successful destinations before returning the plan | Verus rejected both in the restored ELF planner. |
| Replace the requested name with the empty string | Verus rejected the change inside the joined driver and accepted it at the public call. The compiled ELF check caught the latter. |
| Run the original public editor with an empty name or send its valid plan to a different output | Both passed the previous MIR check. The stronger production check rejected both with unwind and abort. |
| After the mode check, write to a second file with identical initial contents | In the joined ELF experiment both CUDA adapters exited successfully and changed only the decoy. Holding both inodes open exposed this. The generic proof still passed. |
| Substitute a different descriptor after a successful flag check | The focused proof still passed. The new Kani harness rejected the substitution on both the original and reduced storage paths. |

The last two controls test different claims. Kani observes the first
native write request for 1 through 24 ELF bytes or the entire archive
field. A symbolic byte index checks the payload, and a terminal
`ENOSPC` checks propagation. File identity still needs a stable open
slot. Arbitrary transfer lengths and progress after a short write
remain obligations of the native model.

## Where the native proof composes

The joined driver requires `witnessed()` on entry and keeps the entry
record unchanged. For the prototype’s native `SectionEditor`, that witness includes
the completed metadata history. Immediately after the flag check, the
metadata slot is empty. A separate Verus lemma on the original storage
version proves that such an editor cannot satisfy the precondition.
The generic theorem still holds for implementations that meet its
premises. It cannot replace the existing native composition as written.

On `review/elf-selection`, the production `elf::select` consumes the
wire observations, name and reservation budgets. It proves the ranges
fit the image **from the admitted table**. It no longer needs the
payload editor to be ready or to have a second view of the image.
The memory and file proofs call this same function. Once the table borrow
ends, the editor gets the state left by the last metadata operation,
including any failed read. The payload proof starts there. The existing
native `finished` and `progress` laws are unchanged.

Verus rejected restoring the kernel state from before the metadata
reads, converting an admission failure to malformed input and reversing
the section lookup. The
compiled check rejected a substituted input and a substituted name
under both panic strategies. The full root verified 1,569 items with
420.8 million solver units. Two public Kani admission harnesses and
the native producer, response and CUDA cases ran on AArch64. The
two-architecture package results for production do not extend to this
branch.

Relative to production with the new checks, this adds 26 physical
lines in `src`, removes four in `proof` and adds five in `verification`.
That is 27 extra lines for a more direct connection to the executable.
Only the reservation and validation work can ignore the live payload
state. Descriptor identity and earlier effects still have to cross the
boundary.

## Removing a proof by changing the algorithm

For each selected row the rescan implementation consults the immutable
table again to check all protected extents. The first invalid row or
failed destination reservation takes priority over any overlap. The
specification uses row indices and the number of preceding matches.
This eliminates the sorted copy, its permutation argument and a layout
projection, saving 129 physical lines but only 11 filtered lines. It
also eliminates an observable reservation failure for protected data.
The single traversal alternative keeps both budgets. It counts the
three headers as the first declarations, then reserves each region
before its destination. The change saves 25 physical lines and adds
eight filtered lines.

| Matches among 32,768 sections | Baseline | Rescan | Single traversal |
| ---: | ---: | ---: | ---: |
| 0 | 111 µs | 63 µs | 214 µs |
| 1 | 536 µs | 85 µs | 642 µs |
| 8 | 527 µs | 360 µs | 632 µs |
| All | 917 µs | 1.34 s | 918 µs |

The public entry point processed valid in-memory ELF images with
permuted one-byte sections. A declining callback checked the visit count.
Values are medians of five batches of 16 calls, one call per batch for
the dense case. Release builds ran on AArch64 Linux pinned to CPU 8,
with one-minute system loads of 0.81 and 1.46 at batch start. The dense
rescan takes quadratic work. File I/O and real vendor workloads could
change the sparse timings. Full-root Verus solver counts on CPUs 6–7
were 422.8 million units for the baseline, 416.8 for rescan, 418.6 for
single traversal and 422.7 for the joined driver with original storage.
These individual runs give little evidence for a large proof saving.

## Production storage

The smaller `review/artifact-storage` branch still lacks the full native
proof. Production now removes the generic positioned and section editor
interfaces. [Admission](../src/artifact/admission.rs) reports the first
failed observation directly. [The section loop](../src/artifact/sections.rs)
takes a planned range, reads the artifact, visits the callback only after
a successful read and writes only a selected payload. The loop keeps one
callback history and a possible terminal read or write failure. The
[effects law](../proof/artifact/elf_wire_admission.rs) relates that history to
actual allocations and transfers, including a failed write's prefix.
No intermediate editor state has to simulate the transfer sequence.

[Whole rewrites](../src/artifact/rewrite.rs) still need a complete snapshot,
the distinction between a rejected and a consumed editor, and separate
resize and write outcomes. The [native model](../proof/artifact/native_artifact.rs)
keeps descriptor identity, mode, image and reservation observations for
these operations. The [checks and counts](measurements.md#response-artifact-lease-and-supervision-changes)
include this cost. The filtered artifact module fell from 957 lines at
`0c38e00` through 893 at `408beb4` to 847. The prototype's 755 lines
remain an incomplete comparison.

Both [public ELF functions](../src/artifact/sections.rs) now run in the
proof. A borrowed image supplies the section and name tables. The
[selector](../src/artifact/elf.rs) needs no file handle. The proof
records the actual requests and the end of the borrow, so the first
payload operation starts from the descriptor state left by metadata
inspection. The [compiled check](../verification/tests/editor-unwind.py)
ties those borrows to the original output and follows the answer back
through the wrapper under both panic strategies.
