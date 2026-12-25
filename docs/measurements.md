# Historical studies and measurements

For current guarantees, checks and missing connections, use the
[verification inventory](verification.md#work-status-and-next-steps).
For the decision on further redesign, see the
[architecture comparison](architecture-comparison.md#decision-pause-the-migration-search).

* [Runtime studies](#runtime-studies) and [file runtime study](#file-runtime-study)
* [Target and consumer checkpoints](#target-and-consumer-checkpoints)
* [Redesign size and counting method](#redesign-size) and [revision table](#response-artifact-lease-and-supervision-changes)
* [Response occurrence experiment](#response-occurrence-experiment), [producer report ownership](#producer-report-ownership) and [process interfaces](#process-interfaces)
* [Earlier measurements](#earlier-measurements)

These results apply to the named revisions, not necessarily to the current
tree. The `review/*` branches and `study/` scripts are local experiments,
not prerequisites for the [production checks](verification.md#build-selection).
Links to code use its current location; paths quoted from a study refer
to its own checkout.

## Runtime studies

The [architecture comparison](architecture-comparison.md#earlier-comparisons)
examines child supervision and response-file ownership. It records
which distinctions survive a change of representation, the size and proof
cost of each design, and the errors each verifier detected. These
experiments leave the production contracts unchanged.

The [artifact comparison](artifact-workflows.md) examines a common
operation for ELF and archive edits. Two smaller prototypes use focused
proof roots. The [shared selector](artifact-workflows.md#where-the-native-proof-composes)
uses the full native root. The [inventory](verification.md#work-status-and-next-steps) describes the shipped code.
Preserve the read and write prefixes, including the order of writes
through a descriptor that outlives cleanup, in any replacement.

The [second prototype](artifact-workflows.md#restoring-the-proof) rejected
reversed input rows and swapped destinations under its source contracts.
It left native storage and retirement unproved. On `review/elf-selection`,
the native proof called `elf::select` and passed the final metadata state
to the payload editor. Verus rejected restoring the earlier kernel state.
The compiled check still had to establish that both borrows referred to
the same output.

The [consumer runtime study](consumer-runtime.md) uses CUDA and tujob.
The [controlled substitutions](consumer-runtime.md#isolating-the-process-change)
on `review/consumer-runtime` initially saved 1,435 filtered lines with production's
process implementation or 1,914 with the connected job at `c1f0eeb`.
The branch's `study/supervision.md` states the law and `study/README.md`
links the implementation and checks. The old compact runner failed on
a trace stop during cleanup and a panic after signal setup. The new
runner keeps [production supervision](../src/process/supervision.rs)
and [cleanup](../src/process/reap.rs). `study/shared.sh` checks identical
sources and verifies the parent root. A missing shared CONT repoll fails
the forwarding precondition. This proves the policy under its child
contract. The new native adapter still needs to establish that contract.

The [connected checks](consumer-runtime.md#who-constructs-the-report)
start from a child outcome and [signal ABI](../proof/platform/abi/signal_restore.c).
Kani executes the parent operations and the public edit path. The
[PID-order check](../verification/tests/process_lifecycle.py) exposed a
query after blocking. The revised identity stub rejects that order.
Losing a repair error at public return passed both
separate checks and fails the connected runner check. `study/repair.py`
distinguishes a forbidden edit after an injected EIO. Other controls catch
a skipped producer gate, a wrong staged name, skipped substitution and
omission of the independent lock. The latter checks assume a recursive
child result or an acquired lease. Open work includes the native child
and completion path, composition through arbitrary nested inputs and
exec, acquisition and partial removal. Publication is outside the study.
The [shipped obligations](verification.md#open-connections) still apply.

### File runtime study

The [file comparison](consumer-runtime.md#isolating-the-file-changes)
at `ba5fb8f` on `review/consumer-files` keeps the production process tree. Its
`study/runtime` also keeps production scratch. The compact alternative
is `475aaf7:study/runtime`. They save 1,068 and 1,419 filtered lines
respectively. In the table below, unlinked `src/` and `proof/` paths are
relative to `study/runtime/` at the corresponding revision. In particular,
`proof/release.rs` belongs to `475aaf7`. Links point to shipped operations.

| Law | Refinement and check | Distinguishing failure and scope |
| --- | --- | --- |
| A completed input retains one usable owner. A reservation keeps an independent writer. | [Production staging](../src/files/staged.rs), candidate `src/files.rs`, `proof/stage.rs`, `study/boundary.py` and `study/chain.rs` | Unconditional duplication fails Kani and the real fatbinary adapter with one free slot. GNU chains check capacities and lifetimes through exec. General recursive composition remains open. |
| Preparation requires a valid entry and a newly inspected locked directory. | [Production acquisition](../src/scratch/acquire.rs), [preparation](../src/scratch/prepare.rs), retained `proof/native_scratch_open.rs`, compact `proof/release.rs` and `study/boundary.py` | A trailing slash previously allowed deletion through a symlink. Omitting post-lock privacy fails Kani. Native checks exercise a rebind, chmod, interrupted reopen and a second unlink failure. The compact proof begins at claim and separately at release. It lacks a general preparation and removal proof. Mode change before release distinguishes the two policies. |
| A successful producer and matching admission authorize one edit. A close consumes the descriptor exactly once. | [Production admission](../src/artifact/admission.rs), [close](../src/files/open.rs), compact `proof/authorization.rs`, `proof/direct_close.c`, `study/length.py` and `study/close.c` | Assuming the same length at both reads masked a missing comparison. Independent replies catch it. The nvlink fixture checks real close and immediate slot reuse on EINTR and EIO. The editor check assumes a producer report. The runner check assumes a launch reply. |

The [evidence and assumptions](consumer-runtime.md#which-repetitions-matter)
keep native examples separate from general claims. The checked Linux
target was AArch64 with glibc. Publication and the production verification
matrix remain outside this experiment.

## Target and consumer checkpoints

All four [suites](verification.md#choice-of-verifier) passed on AArch64 and x86-64 Linux
at the rewrite checkpoint and after [group selection](launch-groups.md),
[launch](launch-lifecycle.md) and [process interface changes](#process-interfaces).
The [lookup test](../src/files.rs) compares the reported error for a non-UTF-8
name with the filesystem's own reply. [Scratch traces](../verification/tests/process_lifecycle.py)
recognize direct `lstat` as well as no-follow `*at` calls. The
[package](../nix/package.nix) permits RPATH fixup on both images and forbids
store references in both.

All four suites also passed with the [production artifact checks](verification.md#artifact-layout-and-byte-transforms)
on both architectures. The experimental branches had
[narrower coverage](artifact-workflows.md#restoring-the-proof).

The published `a99117f9a09a` pin passed the installed tujob launcher checks
and 16 CUDA checks on AArch64, including real CUDA 12.6 and 13.5 tools.
Those runs apply to the published pin. The rewrite keeps configured
commands because [tujob](https://github.com/ConnorBaker/nix-tujob/blob/a71ac7eccaf9780d3579c2dcc073a4754cc80aef/rust/tujob/src/lib.rs#L659-L678)
installs a pre-exec callback and [nvcc](https://github.com/ConnorBaker/nixpkgs/blob/c6ca4fdb3137df151afadb09d1c80427006c6697/pkgs/development/cuda-modules/wrapper/rust/src/adapters/nvcc.rs#L306-L325)
can redirect stdout before choosing exec or supervision. Restricting the
API would leave those responsibilities with the adapters.

Separate exports of those consumer revisions used the [new APIs](wrappers.md#migrating-existing-adapters)
and updated lockfiles. The installed tujob launcher passed three AArch64
smoke cases on the stock fallback path. Both the checkpoint and the
revised selector passed 606 tests in an AArch64 guest and 607 serially
on x86-64.
Host namespace restrictions and changes to the shared build directory
affected ordinary test runs. The full consumer check still stops at
Clippy diagnostics in unchanged tujob code.

The AArch64 CUDA migration passed eight static adapter tests, all 17 CUDA
13.5 checks and the vendor-independent 12.6 fixture both at the checkpoint
and after group selection changed. This run did not exercise a real 12.6
toolkit or GPU execution. Neither project's published pin changed.

After the [launch pass](launch-lifecycle.md) and the [process changes](#process-interfaces),
the same AArch64 CUDA checks passed again. The packaged tujob launcher passed the three stock
fallback cases for byte preservation, a missing builder and an invalid
launcher option. These passes did not repeat the full tujob workspace tests.

## Redesign size

At the [decision checkpoint](architecture-comparison.md#decision-pause-the-migration-search)
`798c4d1`, tracked files under `src/` (26,292), `proof/` (27,324) and
`verification/` (6,981) totalled **60,597 physical lines**. With the same
40,303 lines of pinned caller sources the total was **100,900**. These
counts include tests, manifests and inline proof code. Compiler expansion
and solver work are separate measures.

The last four columns below track the rewrite on `a99117f9a09a`.
The ownership pass simplified reports, regular reads and staging. The API
pass changed the interfaces listed in the [migration guide](wrappers.md#migrating-existing-adapters).

| Scope | Start | `37ad688cc7c5` | `a99117f9a09a` | Before ownership changes | Before API changes | Before boundary checks | After boundary checks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Compiler-expanded library, `publish` | 9,383 | 9,108 | 9,226 | 9,245 | 9,197 | 8,191 | 8,187 |
| Filtered expansion | 7,759 | — | 7,735 | 7,756 | 7,668 | 6,958 | 6,954 |
| Rust under `proof/` | 41,045 | 37,453 | 36,529 | 35,588 | 35,517 | 33,271 | 33,300 |
| Rust under `src/` | 29,569 | 31,584 | 32,336 | 32,652 | 32,729 | 30,538 | 30,482 |
| Physical Rust total | 70,614 | 69,037 | 68,865 | 68,240 | 68,246 | 63,809 | 63,782 |

The API changes reduced the filtered estimate by 710 lines (9.3%). Artifacts
and file coordinates account for 234, archives for 213, process code for 131,
response files for 116 and file handling for 21. Other modules grew by five
lines altogether. Physical Rust, including inline contracts, tests and
comments, fell by 4,437 lines (6.5%).

The boundary checks alone left the pinned compiler's `publish` expansion
byte-for-byte unchanged. Using the verified defaults directly saved four
filtered lines. Process code accounts for 2,067 of the remaining 6,954.
The pass removed 56 Rust lines under `src/`, added 29 under `proof/` and
added 56 lines to the Python and shell checks. Including those checks,
the source grew by 29 lines. The case for these changes is the additional
mistakes the checks detect.

The two-architecture checkpoint adds four Rust test lines and eight Python
lines to these figures. It has 63,786 Rust lines and the same expansion.

The [group selection comparison](launch-groups.md#comparison) starts at
that checkpoint (`71344418b3b4`). The selected implementation has 8,156
expanded lines, 6,928 filtered lines and 63,630 physical Rust lines
(30,326 in `src/` and 33,304 in `proof/`). The MIR check grew by two
lines. Across `src/`, `proof/` and `verification/` the net reduction
was 154 lines.

The [launch pass](launch-lifecycle.md#measurements) starts at `7b26b6bbd7ef`.
That version had 8,107 expanded and 6,879 filtered lines. It contained
30,229 Rust lines in `src/` and 33,160 in `proof/`. The 241-line Rust
reduction includes the new preparation proof. Checks under `verification/`
grew by 62 lines, for a net reduction of 179 lines.

For the earlier boundary checks on AArch64 Linux, pinned Verus
`f823b28` with six verifier threads
reported 767,399,616 SMT resource units before these checks and
430,455,339 afterward (43.9% fewer). Restricting
predicate unfolding in [two publication proofs](../proof/output/native_publication_io.rs)
alone brought the first figure to 513,158,661. The helper lemmas suffice
without raising either proof's resource limit. Sharing the induction in
[command retirement](../proof/process/command_drop.rs) reduced the combined count
for `prior_drops`, `preserved_binding` and `uncaptured` from 29.2 million
to 0.96 million. Applying just those two proof changes to the earlier
tree gave 484,947,556 units (36.8% fewer), with three fewer proof lines
and no change to the library or recursive traversal contract. The figures
measure solver work. They vary with the verification context and do not
measure elapsed time.
To repeat the measurement, add
`--num-threads 6 --time-expanded --output-json` to the
[Verus invocation](verification.md#build-selection) and read `times-ms.smt.rlimit-run`.

A separate experiment kept pipe allocation and duplicate outcomes while
omitting the detailed libc call histories. It saved 88 proof lines, left
the library unchanged and lost the specific musl case where plain
duplication succeeds but setting close-on-exec fails. The [detailed
contract](../proof/process/native_pipes.rs) remains in the proof.

Use the pinned development shell to measure the library with proof and
test code disabled.

```sh
RUSTC_BOOTSTRAP=1 cargo rustc --lib --features publish --frozen -- -Zunpretty=expanded
find src proof -name '*.rs' -print0 | xargs -0 cat | wc -l
```

Count nonempty expansion lines whose trimmed text starts with neither
`//` nor `#`. For the filtered estimate also skip the items beginning with
`#[automatically_derived]`, `macro_rules!` and `const _:` through their closing
delimiter. Expansion is a source size estimate sensitive to rustc's printer.
The verifiers consume the original source.

### Response, artifact, lease and supervision changes

The first row predates the ownership and API changes. The consumer
comparison starts at `ce9d036`. The next row includes the direct
length and write checks. The physical
columns count every tracked file in each directory, including tests,
contracts and manifests. Filtered counts use the pinned expansion above.
The two measures overlap.

| Tree | Filtered `wrapper` | Filtered `publish` | `src/` | `proof/` | `verification/` |
| --- | ---: | ---: | ---: | ---: | ---: |
| `a99117f` | 7,133 | 7,735 | 32,336 | 37,390 | 6,307 |
| `ce9d036` | 6,233 | 6,795 | 30,059 | 33,804 | 6,772 |
| `721355b` | 6,233 | 6,795 | 30,066 | 33,869 | 6,815 |
| `289ccb8` | 6,190 | 6,752 | 29,785 | 33,546 | 6,811 |
| `2d0298f` | 6,125 | 6,687 | 29,430 | 33,204 | 6,811 |
| `b302067` | 6,106 | 6,668 | 29,285 | 33,059 | 6,811 |
| `2e0fabc` | 6,106 | 6,668 | 29,075 | 33,132 | 6,811 |
| `81e918c` | 6,099 | 6,661 | 29,072 | 33,030 | 6,812 |
| `0c38e00` | 6,099 | 6,661 | 29,045 | 33,030 | 6,812 |
| `408beb4` | 6,035 | 6,597 | 28,910 | 32,877 | 6,819 |
| `39bed82` | 5,989 | 6,551 | 29,060 | 32,586 | 6,824 |
| `5dda1ed` | 5,918 | 6,480 | 28,747 | 32,463 | 6,832 |
| `d3aaa3d` | 5,874 | 6,436 | 28,885 | 31,921 | 6,829 |
| `001f281` | 5,832 | 6,394 | 28,639 | 31,636 | 6,785 |
| `028cedd` | 5,832 | 6,358 | 28,463 | 31,144 | 6,797 |
| `2497550` | 5,801 | 6,327 | 28,233 | 31,065 | 6,808 |
| `dd7575b` | 5,792 | 6,318 | 28,240 | 30,905 | 6,808 |
| `8c2ce8a` | 5,715 | 6,241 | 27,930 | 30,490 | 6,833 |
| `a5dffb3` | 5,708 | 6,234 | 27,929 | 29,944 | 6,852 |
| `5f21a99` | 5,674 | 6,200 | 27,855 | 29,707 | 6,836 |
| `c1cc223` | 5,657 | 6,183 | 27,743 | 29,685 | 6,835 |
| `7f35c04` | 5,657 | 6,160 | 27,724 | 29,175 | 6,805 |
| `037a83d` | 5,624 | 6,127 | 27,536 | 29,087 | 6,805 |
| `f06b4b5` | 5,602 | 6,105 | 27,499 | 29,098 | 6,805 |
| `bdc7da6` | 5,502 | 6,005 | 27,238 | 28,772 | 6,813 |
| `f5c35f8` | 5,425 | 5,928 | 27,036 | 28,686 | 6,813 |
| `acae098` | 5,369 | 5,872 | 26,953 | 28,338 | 6,787 |
| `99e6687` | 5,368 | 5,871 | 26,956 | 28,245 | 6,812 |
| `3146d58` | 5,339 | 5,842 | 26,827 | 28,002 | 6,821 |
| `da73c04` | 5,296 | 5,799 | 26,750 | 27,744 | 6,821 |
| `429569b` | 5,292 | 5,795 | 26,727 | 27,656 | 6,823 |
| `4af1a4a` | 5,286 | 5,789 | 26,707 | 27,625 | 6,823 |
| `7e9ac5a` | 5,255 | 5,758 | 26,482 | 27,416 | 6,885 |

From `a99117f` to `7e9ac5a` the filtered wrapper shrank by 1,878 lines. The three
physical columns went from 76,033 to 60,783 lines, including 578 more
lines of checks under `verification/`.

From `ce9d036` to `7e9ac5a` the three directories shrank by 9,852 of 70,635 lines
(13.9%). Source fell by 3,577 lines and separate proofs by 6,388. Checks
grew by 113. Including the [same CUDA and tujob sources](consumer-runtime.md#what-real-calls-require)
in both rows gives 110,938 and 101,086 lines (8.9% smaller). The caller
count includes 1,457 CUDA and 38,846 tujob Rust lines under package
`src/` directories. The common API migrations add 64 and one of those
lines respectively. The three [filtered caller libraries](#filtered-caller-libraries)
plus the filtered wrapper fell from 17,631 to 16,653 lines (5.5%).
The savings in staged publication do not contribute to that last measure.

The physical source column includes proof code. To estimate the overlap,
count complete `verus!`, `proof!`, `proof_decl!` and `proof_with!` blocks,
verification attributes and standalone ghost or tracked declarations.
Count each outer span once, including comments. Keep `proof_trait!`
separate because it defines both executable signatures and contracts.
The remaining lines include tests, imports and mixed Rust declarations.

| Source spans | `ce9d036` | `e56e2ab` | `da73c04` |
| --- | ---: | ---: | ---: |
| Verification blocks and attributes | 12,587 | 11,252 | 11,257 |
| Shared traits and their contracts | 1,638 | 292 | 242 |
| Remaining source | 15,834 | 15,283 | 15,251 |

### Response occurrence experiment

Local comparison with `fa21cc7` (the `7e9ac5a` source row). The rows below
use the same editor changes. The first control ports the return experiment
in the local note on `7819931`; the second ports the response changes of
`cc5e54e` and removes `Syntax::encode_file`. Only the last row adds the
direct launch composition and expanded cleanup checks.

| Variant | Wrapper / publish, filtered | Source | Proof | Checks | Total | With callers | Verus solver units |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `fa21cc7` | 5,255 / 5,758 | 26,482 | 27,416 | 6,885 | 60,783 | 101,086 | 361,283,881 |
| Explicit return | 5,251 / 5,754 | 26,311 | 27,335 | 6,907 | 60,553 | 100,856 | 354,745,888 |
| Literal path only | 5,239 / 5,742 | 26,181 | 27,315 | 6,907 | 60,403 | 100,699 | 316,958,353 |
| Shared occurrence, full grammar | 5,251 / 5,754 | 26,256 | 27,362 | 6,913 | 60,531 | 100,834 | 335,681,407 |

The last row (`221ea7c`) saves 252 physical lines (0.41%) but only four
filtered lines. Of the 226 fewer source lines, 111 come from verification-only
response modules, about 108 from inline verification spans and 22 from the remainder,
offset by 15 more test lines. The span estimate counts outer proof macros
and verifier attributes in mixed modules, not expanded code. Separate proofs
shrink by 54 and checks grow by 28. With the three caller libraries the
filtered wrapper goes from 16,653 to 16,649. No caller changes are needed.
The whole-crate solver measurements used four threads on AArch64, CPUs
0–19. They are not timings. The field loop alone costs 35,827,134 units
versus 32,849,980 before the change.

Keep custom spelling. The literal control passes the pinned CUDA mixed-quote
case but cannot express every grammar the original API accepts. A new comma
in a rebased name can require escaping, a quote can invalidate a name even
without a comma, and a staged path in argv may require encoded slashes.
The local experiment note records the three independent probes. They are
study fixtures, not package checks. The [two consumers](consumer-runtime.md#what-real-calls-require)
do not establish the general grammar law. The executable walk still needs
the original coordinates, the order of parser and editor calls, the delayed
refusal and the owners. The reduction primarily removes proof work, not
those operations.

### Producer report ownership

The [producer harness](../proof/process/producer_runner.rs) checks the
returned report and the decision to edit under a substituted launch reply.
One AArch64 run took 56.5 seconds for 20 reachable cases versus 44.5
for the previous 16. Both used the default solver on CPUs 0–19 at
one-minute loads below one. Other checks ran concurrently.

The [launch proof](../proof/process/native_parent.rs) establishes that an
edit requires a reaped zero status and two successful restorations. The
[direct edit proof](../proof/files/public_producer_direct.rs) can use this
implication without unfolding the launch relation. With the implication proved
at launch, the direct edit function fell from 8,163,478 to 1,789,558
solver units on AArch64. The earlier version exceeded the default
resource limit on x86-64.

### Earlier measurements

#### Editors, leases and commands

The [file editor change](verification.md#file-only-artifact-editing) saves 31 filtered
lines and 372 physical lines. The three editor source files lose 226
lines. Of those, 65 come from verification blocks and attributes, 74
from two effect interfaces and 74 from a mock test. The rest of those
files shrink by 13. One feature guard keeps the shared trait macro out
of builds without a user. Separate proofs shrink by 209 lines. Native
checks grow by 62, including the replacement fault cases. Both caller
exports passed 37 selected tests, 37 predictions and the workflows
unchanged. Four-thread AArch64 Verus work went from 363,159,587 to
361,283,881 solver units.

The [locked directory change](verification.md#recursive-directory-stream-ownership)
saves six filtered lines and 51 physical lines. The same two caller
exports passed 37 selected tests, 37 predictions and the workflows
without further edits. With four threads on AArch64 the whole Verus
proof went from 363,764,320 to 363,159,587 solver units.

The [channel change](verification.md#channel-observations) saves four filtered lines
and 109 physical lines. Of the 23 lines saved in source, 16 come from
combining the session and lease contracts in `launch.rs`. Separate proofs
shrink by 88 lines and the checks grow by two. Both caller exports passed
the 37 selected tests, 37 predictions and workflows unchanged. With
four threads on AArch64, the launch, parent, pipe and channel modules
together fell from 39.6 to 31.3 million solver units. The whole crate
rose from 359,590,850 to 363,764,320. Exposing the projected history in
every proof used 394,024,945 units in an earlier version.

[Caller restoration](verification.md#entry-and-execution), the shared
[descriptor table](verification.md#staged-command-lifetime) and the
[producer proof](verification.md#producer-report-ownership) save 43 filtered lines and
335 physical lines. Removing two shared traits saves 50 lines, while
other verification blocks grow by five. The rest of `src/` shrinks by
32 lines. Separate proofs shrink by 258 lines including five more in
the C model. Four-thread AArch64 Verus work fell from 375,423,041 to
359,590,850 solver units. Both caller exports passed the 37 selected
tests, 37 predictions and workflow checks without further source changes.

[Immutable command captures](verification.md#staged-command-lifetime) and the separate
producer test save 29 filtered lines and 363 physical lines. Source shrinks
by 129 lines, including about 62 fewer inline proof lines and 11 fewer
test lines. Separate proofs shrink by 243 and checks grow by nine.
The Cargo test target adds six manifest lines outside the three columns.
The original 37 tests, 37 predictions and workflows passed on both
pinned caller exports with unchanged sources. Four-thread AArch64 Verus
work rose from 374,001,337 to 375,423,041 solver units. Retirement fell
from 5.28 to 3.89 million units while launch and the child channel
together grew by 6.69 million. An earlier version of the same history
proof spent 13.53 million units on retirement. Isolating the proof about
the private copy and naming its first close reduced that cost.

The [private lease change](verification.md#staged-command-lifetime) removes one
vector and one callback registration per leased launch. The filtered
library shrinks by one line. Source grows by three lines, including
about eight more inline proof lines and one more test line. Separate
proofs shrink by 93 and the checks grow by 25, for 65 fewer physical
lines. Four-thread AArch64 Verus work fell from 381,273,701 to 374,001,337
solver units. Both pinned callers passed the 37 selected tests, 37
predictions and workflow checks with unchanged sources.

The scratch changes from `f374faf` to `acae098` saved 56 filtered lines
and 457 physical lines. Source fell by 83 lines, including about six
fewer inline Verus lines and four more test lines. Separate proofs
fell by 348 and the native checks by 26. The deleted `DirEntry::metadata`
declaration had no callers. [Traversal](../src/scratch/cursor.rs) uses
`DirEntry::file_type`. Four-thread AArch64 Verus work went from
378,555,938 to 381,273,701 solver units. Both pinned caller exports passed
the 37 selected tests, 37 predictions and workflow checks without
further source changes.

The signal and report changes from `a20e858` to `f5c35f8` account for 77
filtered lines and 288 physical lines. Of the 202 fewer source lines,
about 131 are inline Verus, one is a test and six new lines derive
traits only in Kani. Separate Verus proofs fell by 61 lines and Kani
by 25. The compiled check follows the numeric operand at the same cost
in lines. Four-thread AArch64 Verus work went from 380,441,295 to
378,555,938 solver units. Both caller exports passed the same 37 selected
tests, 37 predicted outcomes and workflow checks without source changes.

The [file-only API](verification.md#file-only-artifact-editing) removes a second
backing with different allocation, lifetime, resize and error rules.
Neither pinned caller constructed it. Rebuilding `ce9d036`, `037a83d`,
`f06b4b5` and `bdc7da6` together corrected the earlier scratch counts
by two lines. Both filtered features fell by 100 lines in the file change.
The 261-line source reduction includes about 138 fewer lines of inline
verification and 20 more test lines. The estimate counts complete Verus
and proof macro blocks, ghost declarations and verification attributes
in changed files. The remaining 143 lines include Rust, imports and
comments. Within `proof/` the Verus files shrank by 346 lines and Kani
grew by 20. The compiled checks grew by eight, for a net saving of 579
physical lines across the three directories.

The four-thread AArch64 proof used 368,191,663 solver units at `f06b4b5`,
362,988,079 with only the constructor change, and 380,441,295 with the
file-only API and shared range methods. The last version spends 3.3%
more than the starting point. Modeling all symbolic reads with a queue
of owned blocks took over 30 GiB in one model-checking process. The
[separate window and layout checks](verification.md#file-only-artifact-editing) keep
the large count cases and check the actual transfer order on the
overlapping layout. Verus connects them for arbitrary admitted images.

In the signal pass the first concrete adapter retained a second sequence
of libc receipts and saved 32 physical lines. Keeping the original operands
and the kernel state at each boundary removed the need to align two
sequences across fork and supervision. This saved 298 physical lines in all.
The filtered process module went from 1,818 to 1,787 lines. The caller
interfaces stayed the same. Whole-crate Verus work on AArch64 with
four threads rose from 397,764,663 to 398,466,998 solver units. The
earlier version that re-opened all the signal postconditions to reason
about routing and timing used 405,723,692 units.

Between `721355b` and `0c38e00`, Verus discharged 51 lemmas with their
original contracts and empty bodies.
The response traversal now composes one interval law and artifact ranges
use the public storage directly. The [lease change](verification.md#lease-observations)
removed two parallel protocols. [Child release](verification.md#child-release) and
suspension now use the ordered observations directly. Combined, the three
directories shrank by 1,863 lines and the filtered library by 134.
Whole-crate solver work with four threads on AArch64 Linux went from
422,777,459 through 427,072,273 at `2d0298f` to 454,524,090 resource
units at `b302067`. In particular, `run_blocked` rose from 15.0 to 47.9 million
in the child release change. Hiding `accounted` throughout the crate broke the
links to the producer, wait status and launch channel. Hiding the
internal stop steps only at the native child saved work there.

Moving the GNU expansion argument out of the traversal saved 210 lines in
`src/` and cost 73 lines in `proof/`. The first version left grammar
obligations at each field and raised whole-crate work to 459,567,101
units. Recovering the operand from the concrete classifier's receipt
lowered that to 438,936,835. The executable expansion stayed the same.

The editor change removed 102 lines of separate proof and three lines
under `src/`. The compiled checks grew by one line. Using just the
individual receipt laws when composing the publication journal brought
whole-crate work to 422,922,155 units. Solver counts vary with proof
context and include the cost of checking the receipt laws themselves.

The [launch proof](../src/process/launch.rs) now exposes the existing
channel relation at both returns. Removing nine intermediate assertions
took `run_blocked` from 47.9 to 22.2 million units. Using the relation
directly brought it to 7.0 million with the default limit. Dropping the
descriptor-history composition steps as well took the launch module from
7.4 back to 29.1 million, so those steps remain. Together with the
[stop interval](verification.md#child-release) this brings the full proof to 375,007,138
units. Neither compiler expansion changed in this step.

#### Artifact transfers and store scanning

The [artifact transfer change](artifact-workflows.md#production-storage)
removed 64 filtered lines and 281 physical lines from `0c38e00`. The
[section loop](../src/artifact/sections.rs) proves the
[transfer history](../proof/artifact/elf_wire_admission.rs) directly. Reversing
two planned visits, skipping a selected write, writing at zero and
reporting a read failure as a write failure each break this proof.
The [compiled check](../verification/tests/editor-unwind.py) follows the
descriptor and snapshot into the editor. Passing an empty slice instead
or sampling a constant length failed the check. The [object reader
harness](../proof/artifact/object_elf.rs) now intercepts the direct owned read.
The shared error and its nested directory error replace the two trusted
transfer error declarations. These are data types. The native assumptions
about [positioned I/O](io-model.md#artifact-source-offsets) are unchanged.

The first version raised solver work to 403,152,046 units. Reconstructing
earlier blocks from cuts of the final log cost 31.5 million in the
[store scanner](../src/nix_store/positioned.rs). Each ghost checkpoint now
holds the transfer log at that boundary. Each successful block extends
the preceding log, and only the final block may fail. Skipping one byte
between blocks broke the invariant. This cost 10.1 million for the scanner
and 381,562,653 overall, 1.7% above `0c38e00`. These are whole-root runs
with four threads on AArch64 Linux. Solver work can change even for
untouched modules.

At the earlier dual-storage checkpoint the [ELF entry points](../src/artifact/sections.rs) established the
[effect and progress laws](../proof/artifact/elf_wire_admission.rs) using the
[production reader](../src/artifact/table_driver.rs) for both backings.
The plan needs only the admitted tables, target and reservation budgets.
The proof no longer executes a separate editor or two reader implementations.
Compared with `408beb4`, the separate proof directory lost 291 lines.
The source directory grew by 150, including inline contracts and proof
steps, and the compiled checks grew by five. This saves 136 physical lines
and 46 filtered wrapper lines. Whole-root work rose to 392,988,676 units
in the first shared version. Limiting expansion of the file history and
snapshot, and using the artifact errors directly, brought it to 384,571,098.
This still costs 0.8% more than `408beb4`.

#### Filtered caller libraries

The [consumer fixtures](consumer-runtime.md#what-real-calls-require) used
the same CUDA and tujob source including the baseline API adaptations.
The filtered CUDA library remained at 1,115 lines and the combined tujob
and tujob-core libraries at 10,283. Selected client tests,
the 37 predicted outcomes and the fixture workflows passed on AArch64
Linux. These runs exercise the wrappers with controlled producers.

#### Launch, response and file drivers

The [launch and signal changes](verification.md#launch-and-signal-returns) save 71
filtered lines. Source shrank by 313 lines, separate proofs by 123 and
compiled checks grew by eight. The public API and caller sources are
unchanged. The first combined proof used 398,300,706 resource units.
Isolating five proofs of launch, child preparation, routing and waits
brought that to 387,154,698 on the same four-thread setup, 0.7% above
the previous tree. Isolating only the three largest direct improvements
cost 391,728,585 because subsequent proofs shared different solver state.

The [shared response walk](verification.md#inputs-and-response-files) saves 44 filtered
wrapper lines and 407 physical lines against `5dda1ed`. Moving the
contracts onto the code that runs adds 138 lines to source, including
inline proofs. Separate proofs shrink by 542 lines and checks by three.
The [two caller exports](consumer-runtime.md#what-real-calls-require)
needed no additional migration. Their filtered library counts stayed at
1,115 and 10,283. The 34 selected tests, 37 predicted outcomes and
controlled producer and descriptor fixtures passed on AArch64 Linux.

The first shared entry used 419,927,252 solver units. Carrying facts
from the start of the field loop into its body cut that loop from 32.0
to 19.2 million, but costs increased elsewhere. Proving accepted words
and staging at each reply with the whole invariant exposed cost
425,419,982. Hiding the invariant outside the proofs that need it and
isolating the entry reduced the total to 415,214,030. This is still 7.2%
above `5dda1ed` on the same four-thread setup. The previous proof did
less work and accepted the three production faults described above.

The [direct file change](verification.md#producer-and-editor) saves 42 filtered lines
in both feature sets and 575 physical lines against `d3aaa3d`. The
246-line decrease in `src/` includes about 146 fewer lines in Verus
attributes and proof blocks. The estimate counts the full spans of those
items, including comments. Separate proofs shrink by 285 lines and checks
by 44. Both callers use the same API and require no further migration.
On AArch64 Linux with four verifier threads the direct modules used
7,257,462 SMT units, down from 9,836,217. Whole-root work fell from
415,214,030 to 410,498,954. The direct group counts `direct`, the former
`generated_file`, `native_direct_output` and the `direct_native` subtree.

The [staged change](verification.md#staged-publication) saves 36 filtered lines with
`publish` and none with `wrapper`. Against `001f281`, source falls by
176 lines, including about 97 in Verus attributes and proof blocks.
Separate proofs fall by 492 lines and compiled checks grow by 12, saving
656 lines overall. Neither examined client uses staged publication.
On the same four-thread setup the modules named for publication plus
`reservation` used 9,705,917 SMT units, down from 24,429,851. Whole-root
work fell from 410,498,954 to 397,764,647. These counts include the new
native knowledge proof. The old interface and its event replay are gone.

The [regular reader](verification.md#inputs-and-response-files) now checks admission and
retirement directly on the descriptor history. Against `2497550`, the
filtered expansions each drop nine lines. Source grows by seven lines,
including four fewer lines of inline verification. Separate proofs shrink
by 160 and the checks are unchanged. The reduction is 153 physical lines.
On AArch64 with four Verus threads, whole-root SMT work fell from
398,466,998 to 392,822,653 units. The reader and open proof together fell
from 6,967,859 to 3,771,575. The two caller migrations are unchanged.

The [response walk](verification.md#inputs-and-response-files) and
[command owner](verification.md#staged-command-lifetime) changes save 700 physical
lines against `dd7575b`. Source shrinks by 310, including about 197 in
inline verification. Separate proofs shrink by 415. The compiled checks
grow by 25. No additional client migration is needed. A borrowed scratch
lease at that revision cost a one-element vector in the parent.

Across the same AArch64 four-thread root, solver work fell from
392,822,653 to 380,130,480 units. An earlier version used 420,695,546.
Instantiating just the adjacent callback steps in the binding induction
and removing repeated root equalities in the traversal loops account
for much of that difference. Hiding occurrence lookup throughout the
crate broke both the original GNU operand and finite file domain proofs.
Revealing it only there left the field traversal more expensive.

The [shared builder](verification.md#staged-command-lifetime) and [setup prefix](verification.md#entry-and-execution)
save 528 physical lines against `8c2ce8a`. The filtered library shrinks by
seven. Source falls by one line, with about eight fewer lines of
inline verification. Separate proofs shrink by 546 and the compiled checks
grow by 19. Both consumers keep their existing entry points.

On AArch64 with four Verus threads, the initial setup change used
375,557,896 solver units. That version still assumed the callback log
could be reconstructed. Returning the original caller failure and exact
callback interval, verifying selection on the shared builder and using
the Unix command's NUL flag brought the total to 381,805,642. The
baseline was 380,130,480. An opaque view of the builder used 379,296,235
but added a projection and increased costs in unrelated functions,
including diagnostic rendering. The shared proof uses the command directly.

The [entry driver](verification.md#entry-and-execution) saves 34 filtered lines, 74
source lines including about 45 of inline verification, and 237 under
`proof/` including the additional Kani case. The two proofs used to build
separate adapters for resolution, preparation, callback and reporting.
They now use the same first three operations. Diagnostic observations
differ because an arbitrary adapter can redirect stderr before returning.
The library assumes that the public shim forwards the invocation and
adapter and converts the returned byte to `ExitCode`. Native launcher
tests check that connection. The [linked AArch64 check](../verification/tests/linked-startup.rs)
follows the two status values through cleanup of the empty launcher slot
to the return register. Changing startup failure from 1 to 2 failed both
that check and the status proof. The linked check shrank by 16 lines.
With four threads on AArch64, Verus used 378,783,341 solver units against 381,805,642 at `a5dffb3`.

The [shared wait](verification.md#child-release) saves 17 filtered lines, 112 source
lines including about 69 of inline verification, 22 separate proof
lines and one line of checks. The whole proof took 379,010,899 solver
units on AArch64 after tying all blocking retries to the termination
request. The first version checked only the preceding observation
and took 376,895,575 units. A local comparison at `f0703c2` replaced `DirectChild`
with inherent methods. It saved 40 filtered and 160 physical lines
relative to `5f21a99`, but required a type macro and added 64 lines to
`proof/`. It took 384,269,409 units. Both versions rejected retrying
the probe, using blocking flags for it and ending cleanup at a trace
stop. Keeping the interface leaves the kernel type out of the policy.

The [shared publisher](verification.md#staged-publication) removes a second reservation
log and an executable proof of the builder, supervision and cleanup
sequence. Against `c1cc223` the change saves 19 lines in source, 510
in separate proofs and 30 in compiled checks. The filtered `publish`
library shrank by 23 lines. The `wrapper` expansion and the two
consumer exports did not change. With four threads on AArch64, Verus
used 375,983,788 solver units against 379,010,899 at `c1cc223`.

The [response walk](verification.md#inputs-and-response-files) saves 33 filtered
lines from `7f35c04`. Source fell by 188 lines including about 168 of
inline verification. Separate proofs fell by 88. Neither caller changed.
Checking each loop with the surrounding function in scope took
122.18 million solver units in the traversal module. Stating its inputs
as invariants cost 11 lines and reduced that to 51.67 million, against
48.94 million at `7f35c04`. The full AArch64 proof used 366,833,068 units
with four threads. The two new versions had identical compiler expansions.
On x86-64 the trace proof failed when it identified the appended step
only by index. Naming it as the last step too proved the same obligation
on both architectures.

### Process interfaces

Each row compares a complete tree with `5607a4424451`. The last column
counts SMT resource units for the whole proof on AArch64 Linux with
pinned Verus `f823b28` and four threads.

| Change | Rust in `src/` | Rust in `proof/` | Checks | Filtered library | SMT units, millions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Starting tree | 0 | 0 | 0 | 0 | 430.29 |
| Make the failed descriptor call explicit | +4 | 0 | 0 | 0 | 430.24 |
| Use one wait driver | −66 | −22 | 0 | −26 | 430.67 |
| Send directly to the selected recipient | −30 | −38 | 0 | −21 | 430.22 |
| Combine wait and forwarding | −93 | −60 | 0 | −47 | 430.09 |
| Remove only the exec call trait, with the descriptor assertion | −23 | 0 | 0 | −13 | 430.24 |
| Also remove the failure interfaces and event sequence | −77 | −140 | +23 | −37 | 425.78 |
| Combine all three and check the compiled callers | −170 | −200 | +38 | −84 | 422.78 |

The combined library has 8,023 expanded lines, 6,795 after filtering.
The process module fell from 1,992 to 1,908. Physical totals are 30,059
lines under `src/`, 32,960 under `proof/` and 6,772 under `verification/`.
The net reduction is 332 lines. The [descriptor proof](../src/files/inheritance.rs)
needed an explicit witness that the last call failed. Without it, the
exec change alone and the combined change both failed to establish
the then-current `flag_pass` predicate. The assertion leaves expanded Rust unchanged.

The total solver reduction is sensitive to context. The unchanged
`replay::walk` alone fell from 35.48 to 22.59 million units. The entry,
exec and diagnostic exit modules together grew from 7.47 to 7.92 million.
The reason to keep the exec change is the simpler link between the returned
command, its release and the diagnostic.

The five static AArch64 musl CUDA adapters had 2,276,428 bytes of `.text`
before the change, 2,270,348 for wait and forwarding alone, 2,276,012
for exec alone and 2,271,052 combined. The combined files grew from
4,521,744 to 4,581,000 bytes. In the frontend, the gap between ELF load
segments grew from 2,932 to 65,464 bytes with 64 KiB alignment.
