# A smaller runtime for CUDA and tujob

This is a historical study of `ce9d0362c723`, not a migration plan.
See the [decision to pause the search](architecture-comparison.md#decision-pause-the-migration-search).

**Keep the production supervisor. Separate the scratch decision from
the other file changes.** The revised file runtime saves **1,068 of
6,233 filtered library lines (17.1%)** while retaining production
scratch. Replacing scratch raises that to **1,419 (22.8%)**. The
second choice changes release after a permission change and leaves
more of the acquisition and removal proof open. Neither is ready for
production. The previous file implementation can erase contents
through a trailing-slash symlink and fail to stage a usable input.

Both study branches keep the original package as a control. The new crate is
`study/runtime`. Its [starting point](artifact-workflows.md#where-the-implementation-goes)
was a capability inventory across both consumers. Its own `study/contract.md`
states the observations chosen before building the alternatives.
The parent of the study is `ce9d0362c723`. The [file comparison](#isolating-the-file-changes)
is at `ba5fb8f` on `review/consumer-files`. The earlier
[process comparison](#isolating-the-process-change)
and connected job at `c1f0eeb` remain on `review/consumer-runtime`.
No shipped API has changed.

## What real calls require

* CUDA's frontend and fatbinary adapters rewrite paths, sometimes through
  nested argument files. The vendor must be able to open the new inputs.
  An informational flag can terminate inspection before a later bad include.
  The ptxas adapter also needs to reserve an input before consuming stdin.
* nvcc needs an owned directory that can outlive the first producer. It
  edits generated PTX only after success. nvlink and nvprune need ordered
  edits to a fresh output. An open handle can still expose a partial write
  after the name has gone away.
* tujob uses the launcher and pre-main caller state, redirected commands,
  ordinary input reads, GNU and CUDA argument inspection, archive dates
  and thin members. It distinguishes a supervisor failure with uncertain
  child state. Moving the archive reader into the CUDA editor would leave
  another reader to write for tujob.
* Neither pinned consumer uses staged publication. The public example
  and any independent users still have its installation, durability and
  recovery contract. The comparison charges that feature separately.

The two callers were exported from CUDA `c6ca4fdb3137` and tujob
`a71ac7eccaf9`. The existing CUDA migration and a tujob migration to
`visit_thin_members` and the free `run_command` were applied to the
control and every candidate. The tujob change adds one Rust source line.
The study compares the resulting sources byte for byte. No changes to the
external checkouts or additional caller migrations are needed between rows.

## Isolating the file changes

All rows use the same production process sources apart from the test
module. The consumer package omits 134 lines of publication tests.
The [client migrations](#what-real-calls-require) are identical. In
`study/replay.sh files`, the `old` row reproduces the previous 4,798-line
combination. The `shared` row puts production's entire scratch directory
implementation into the revised runtime. The `job` row uses the compact
scratch implementation. Neither process changes nor omission of
publication account for differences between these rows.

| Row | Filtered library | With CUDA library | Physical library src | With both client source trees |
| --- | ---: | ---: | ---: | ---: |
| Production wrapper | 6,233 | 7,348 | 30,059 | 70,362 |
| Earlier consumer files | 4,798 | 5,913 | 17,879 | 58,182 |
| Revised files, production scratch | 5,165 | 6,280 | 19,971 | 60,274 |
| Revised files, compact scratch | 4,814 | 5,929 | 17,902 | 58,205 |

The compact row saves 19.3% including the expanded CUDA library and
17.3% counting all three physical source trees. Before filtering,
the library falls from 7,299 to 5,755 lines. The process portion
costs 1,908 throughout. Artifact and archive edits save 474 lines,
input and output handling 352, response traversal 244, scratch 341,
and helpers 8. The 351-line difference between the revised rows
includes ten lines of integration with production scratch. The
retained implementation has the better evidence for arbitrary
preparation histories. The adapter still has to meet its contracts.

### Failures at real entry points

| Observation | What distinguished the designs |
| --- | --- |
| A final symlink followed by `///` must confer no authority. | The earlier version acquired a private, marked target and erased a file. The new version strips trailing slashes before any operation. Production and both revised rows refuse the link. The valid path and invalid NUL controls check the returned spelling too. |
| A completed input needs one usable descriptor. Reservation needs two owners. | In the actual CUDA adapter, every row wrote the input on slot 31. The earlier version's duplicate failed with EMFILE before exec. The others delivered normalized PTX to the vendor fixture. Low descriptors still require a move. Reservation still fails under pressure. |
| Intermediate staged names must remain readable through the command. | GNU chains of depths 1, 2, 5 and 15 exercise every positive capacity up to the depth. The three corrected or production rows expose the expected failing ancestor, release earlier owners on return and keep all changed files live through exec. The earlier version fails at exact capacity. |
| Interruption depends on which ownership transition occurred. | After an actual close and reuse of the slot, the earlier adapter returns 1 on EINTR. Both revised versions and production return 0. EIO preserves the edit and returns 1 throughout. An interrupted open establishes no new owner. The first revision missed the retry of the independent release open. The final version shares the open routine with acquisition. |
| The history around a lock matters. | While acquisition was blocked in flock, changing mode caused refusal and changing the binding caused a retry. The original contents survived both. Failing the second unlink preserved exactly the first deletion. On release after chmod to 0750, production and the shared row remove the directory. The compact row preserves it and reports `Unexamined`. |

These checks use Linux AArch64 and glibc, a private procfs-visible
descriptor table and disposable directories. They assume stable
parents, no mount crossings, cooperative locking and stable bindings
during destructive operations. Vendor fixtures observe real adapter
arguments and bytes. There is no NVIDIA binary or privileged tujob
interception in these tests.

### Which repetitions matter

The post-lock ownership and identity decisions use different fields of
one observation. One sample suffices. An observation before a blocking
lock cannot substitute for the one after it. Similarly, the input writer
and consumer need separate owners only while both can act. Moving a
completed high descriptor eliminates a fallible operation. Returning a
writer from `reserve` still needs the independent owner.

The old storage proof **required** duplication. Its only creation slot
was 4 and its only successful handoff slot was 7. The new law checks
the published owner in both a low and a high case. Kani rejects
unconditional duplication, a wrong published path and omitted privacy
validation after locking. The old editor proof supplied a complete
close result. The new one runs the actual close implementation against
a C reply model and observes the descriptor, call count and errno reads.

One apparent duplicate survived a direct challenge. The file identity
at open authorizes an attempt. The editor must still see the expected
length at admission. In `study/length.py`, removing the comparison while
keeping both metadata reads leaves the same broken program for the two
checks. With the earlier harness at `bcc13af`, the second read returned
the first sample. Kani accepted the mistake and reached all six
witnesses. With independent size and flag replies at `475aaf7`, Kani
failed the editor's own size assertion. The intact code passed all nine
witnesses, including a changed length, a failed second read and append
mode. The two broken crates differed only in their verification harness.
This is evidence for modeling each new observation independently. A
single representation is appropriate for multiple views of one sample.

The candidate retaining production scratch has 2,304 Rust lines under
`study/runtime/proof`. The compact candidate has 2,395. Both include
the restored process harnesses. The scratch opening check ran on the
retained version. The claim, release and editor comparisons ran on
the compact package. The measurements exclude the parent
Verus root, C models and native fixtures. A smaller proof directory
does not establish equivalent coverage. The new producer check assumes
a report. The runner check separately assumes a launch result. The
earlier connected job tested a different implementation. Its result
cannot fill this gap.

Eight of the retained package's proof files are byte-for-byte copies
from the parent, totaling 1,447 of the 2,304 lines. In particular,
`producer_runner.rs` checks the same handoff. The
[producer and editor comparison](producer-editor.md) keeps the entire
verification root, measures inline contracts and compiler checks, and
tests what happens when the private output interface disappears.
Use that comparison for proof costs on this path. The percentages
above measure implementation size only.

## Competing designs

The remaining historical measurements through the connected job refer
to `review/consumer-runtime`. Its non-process code predates the file
corrections above. No combined measurement of the new files and the
connected process implementation has been made.

| Design in branch history | Library | With CUDA library | Physical library src | Observation |
| --- | ---: | ---: | ---: | --- |
| Production with publish | 6,795 | 7,910 | 30,059 | Full public surface |
| Production with wrapper | 6,233 | 7,348 | 30,059 | Comparison for both consumers |
| `lean` at `9e78547` | 4,755 | 5,870 | 17,510 | Original supervisor, concrete storage, eager argv copy, coarser failures |
| `batch` at `fd3cfeb` | 3,688 | 4,803 | 12,088 | Private process group and standard child waiting |
| `kit` at `5fa3649` | 3,665 | 4,780 | 12,377 | Batch with ordered edits, typed edit authority and restored response guarantees |
| `host` at `fd14dd2` | 4,735 | 5,850 | 17,802 | Same file and argument design as kit, original supervisor |
| `job` at `5fa1da7` | 3,981 | 5,096 | 12,879 | Single native job loop, terminal routing and detailed scratch failures |
| `job` at `b9830fb` | 3,997 | 5,112 | 12,942 | First effect checks. Fails the trace-stop and unwind probes |
| Repaired job at `774da01` | 4,045 | 5,160 | 13,345 | Retains compact policy, restores terminal cleanup, diagnostics and the unwind guard |
| Shared wait at `a6ce649` | 4,138 | 5,253 | 13,707 | Production wait requests and terminal decoder |
| Shared supervision at `e149f3f` | 4,308 | 5,423 | 14,998 | Production poll, signal routing and cleanup loops under the direct-child contract |
| Separate checks at `2ca27af` | 4,321 | 5,436 | 15,018 | Caller assumes a report. Signal check assumes a child outcome |
| **Connected job at `c1f0eeb`** | **4,319** | **5,434** | **15,018** | Same loops, public runner and edit checked through parent signal handling |

The first two numeric columns use the same filtered rustc expansion
measure as the [earlier studies](architecture-comparison.md). The last
numeric column counts physical Rust source under `src`, including inline
tests and proof annotations. Neither measures binary size. Before filtering,
the control and connected job have 7,299 and 5,207 nonblank, nonattribute,
noncomment lines. The size change survives that alternative measurement.

The filtered CUDA library costs 1,115 lines throughout. Library plus CUDA
falls **26.0%**. For a denominator including the entire tujob workspace,
count physical source in each package once. CUDA has 1,457 lines across
19 Rust files, tujob 38,846 across 102, including binaries and testkit.
Together with the library this falls from 70,362 to 55,321, **21.4%**.
This broad measure includes unrelated tujob work. It excludes separate
verification roots, build files and external tool implementations.

Three comparisons change the recommendation.

1. Removing publication alone saves 562 lines. The remaining **30.7%**
   reduction compares the two wrapper libraries. It cannot be explained by
   moving the work to the two callers or by omitting publication.
2. Changing just supervision costs 1,067 lines with the first file design
   and 1,070 with the second. A batch process still forwards signals, but a
   controlling-terminal fixture puts its vendor outside the foreground job.
   The first job version spends 316 lines over kit across the whole library
   to recover job handling and richer diagnostics. The version with effect
   checks at `b9830fb` saved 738 over host but missed two failure cases.
3. The stronger file and argument design costs about the same as the
   coarser one at either fixed supervisor. Keeping the borrowed argv,
   typed errors and relative-include semantics is affordable when one
   ordered plan serves both artifact formats. The net difference between
   those two rows cannot be attributed to any one of these changes.

## Isolating the process change

The original 801-line process difference bundled many changes. To
separate them, swap the process module tree in both directions. Keep
the adapted CUDA and tujob callers byte-identical. The compact column
uses the repaired implementation. The last column restores the shared
policy and checks the parent at the public API.

| Rest of library | Production process | Repaired compact process | Connected job |
| --- | ---: | ---: | ---: |
| Production | 6,233 | 5,481 | — |
| Consumer design | 4,798 | 4,045 | 4,319 |

The compact process saves 752 or 753 lines depending on which side
owns one compatibility import. The rest of the rewrite saves 1,435 or
1,436. The agreement rules out a large interaction in this size measure.
Each substitution still changes several responsibilities together.
The 4,798-line version, the repaired compact job and the connected
job all pass the eight production supervision scenarios and 18 glibc
lifecycle checks. These probes do not distinguish their proof coverage.

In the earlier runner a real trace stop during cleanup yielded
`Reaped(1407)` and a live child. The corrected runners report the later
terminal word 9 and the next wait finds no child. An injected unwind
after successful setup also left SIGCHLD at the default with the watched
signals blocked. The repaired runner restores the incoming mask and
ignored disposition. These are distinct observable obligations.

With those corrections in place, reusing the wait requests and decoder
costs 93 lines. Restoring the generic job and cleanup policy costs 170
more. Checking the parent through the public calls costs another eleven
over that version. The 479-line residual saving includes a simpler
native adapter and fewer proof connections. There is no controlled
estimate of savings from redundant representations alone.

## Where the machinery went

Each filtered line belongs to one module group. The output admission
policy is charged to files, and diagnostics shared by multiple paths to
the final row.

| Capability | Production wrapper | Job | Removed |
| --- | ---: | ---: | ---: |
| Startup, commands, supervision and completion | 1,908 | 1,429 | 479 |
| Artifact editing and archive inspection | 1,306 | 832 | 474 |
| Input, staging, file identity, paths, edit authority and inheritance | 1,072 | 712 | 360 |
| Scratch acquisition and release | 582 | 233 | 349 |
| Response traversal and grammar | 879 | 635 | 244 |
| Quoting, maps, scanning, byte edits, diagnostics and helpers | 486 | 478 | 8 |
| **Total** | **6,233** | **4,319** | **1,914** |

The reuse is at the level of observable operations.

* **One job owns a child.** The runner holds the command, watch set
  and repairs. Its direct child supplies the operations required by
  production's `supervision::account`. The original wait, routing and
  cleanup laws apply under that interface's assumptions. Separate
  launch, completion and producer drivers disappear.
* **One output observation permits one attempt.** A candidate requires
  a fresh version. Only agreement with the opened handle yields a permit.
  Cleanup asks whether the path still names that inode with one link.
  A write can change the size and timestamps, so requiring the complete
  pre-edit version there would be wrong. The typed handle and direct
  control flow replace the tracked-output interpreter and its adapter.
* **One ordered plan borrows its artifact.** Validate before editing.
  Apply in selection order and stop at the first failure. Preserve
  positioned file reads as well as the memory variant. A whole-image
  alternative had already failed the [sparse and prefix cases](artifact-workflows.md).
* **One walk owns the input list.** The root borrows through the first
  replacement. Children own decoded words. File-list edits use the same
  original-coordinate byte splices as PTX. A failed relative rebase is
  deferred until an enclosing edit actually requires relocation.
* **The lease is the locked description.** Preparation is anchored to it.
  Release opens an independent description, retires the old owner and
  tries the lock before checking the binding. An ordinary duplicate shares
  the lock and cannot establish that the last other holder is gone.

## What the additional proofs bought

The repeated-facts diagnosis was incomplete. Repeating a decision in a
model, a driver and an adapter generates real correspondence work.
Ownership removes some translations. A file sampled before a producer,
after it, through an open handle, and again after a failed edit supplies
four different facts. The same applies to a requested stop and an observed
stop. Collapsing those observations produced wrong behavior.

Two broken implementations isolate the gap. An edit after a failed
producer still passed the Kani proof of the exact authorization predicate.
Skipping the entire file-list substitution still passed both the Verus
splice proof and a Kani proof that storage returned the right descriptor
name. In each case the local operation was correct. The caller omitted it.
The larger checks execute those callers, constrain what the operating
system can return and check the resulting observations in order. Both
now reject the omission. A mutation inside the splice is already caught
by the smaller verifier.

The first effect checks at `b9830fb` added **16 filtered lines** over
the first job design.
The response code gained 17 lines. Sharing the check that a directory
still has its observed identity saved one. The larger cost was in the
study itself. In physical source the package gained 63 lines under
`src`, 757 under `proof` and 474 in probes, replay and measurement tools.
These are 1,294 additional lines to maintain. The filtered and physical
measures overlap. The change prices three particular connections and
their controls. It gives no reliable price for all outstanding proofs.

### Who constructs the report

The controlled fault in `study/connection.py` replaces a failed mask
repair with success in the public `run_command`, after its internal
runner returns. At `2ca27af` both Kani checks accept the fault. The
signal check ends inside the runner. The file check supplies a
constructed report in place of the public call. Neither executes the
line that discards the error.

The connected checks invoke the public calls. They supply the identity
query, watched set, child outcome, signal ABI and filesystem observations.
The real parent constructs and returns the report. Kani rejects the
same mutation at the condition for authorizing an edit. The synthetic
report constructor disappears. The checks now cover reports returned
by the runner under the child model. They leave arbitrary manufactured
combinations of stages and repairs outside their scope.

The two designs have identical physical library sizes and the connected
version uses **25 more** Rust proof lines (475 versus 450 for these
checks). It checks more failure cases, including the separate stop
repair. This is evidence for better fault detection. It gives no basis
for predicting a large implementation saving from duplicate proofs.

The first connected version at `2a94e32` passed its Kani checks but
sampled the parent PID after blocking signals. The native
[`watched_mask` probe](../verification/tests/process_lifecycle.py) rejected
the order. The current runner captures the PID first. The model now
observes that query and checks the value handed to the child operation.
Moving the query past signal setup fails the revised check.

| Check on the connected job | What it establishes | Distinguishing result |
| --- | --- | --- |
| `proof/output.rs` in the study | Verus checks admission, cleanup composition and actual byte splices. | Ignoring the inode, accepting the old version and skipping a splice each fail verification. |
| `study/shared.sh` | Six process modules and proof macros match the production proof inputs. The parent root proves the unbounded wait and cleanup policy under the direct-child contracts. | Skipping the shared CONT repoll fails the forwarding precondition. The study's native implementation of those contracts is outside the parent proof. |
| `proof/selection.rs` | Verus checks shared format decisions under their contracts. | Collection order before the common fold remains a separate obligation. |
| `proof/authorization.rs` and `study/retirement.py` | Kani executes `edit_output` through `run_command`, parent repairs, descriptor admission, editor and cleanup. Injected errors distinguish when the unused editor can still see the open slot. | A bypass allows an extra lookup. The child operation still has to justify its outcome. |
| `study/repair.py` | The compiled nvlink adapter observes a successful vendor followed by an injected EIO at the last mask restoration. | The control and job return 1 and leave the output untouched. Reporting the repair as successful returns 0 and edits the file. |
| `proof/stage.rs`, `proof/output.rs` and `study/child.rs` | Verus proves substitution at arbitrary ordered spans. Kani checks storage, then a file list with one child result. A real child reads every nonzero one-byte replacement through exec. NUL is rejected with the source name. | Both a wrong retained name and a skipped substitution fail. Recursion and inheritance for arbitrary trees remain open. |
| `proof/release.rs` and `study/workflows.py` | Kani checks release and drop of an acquired directory with an independent lock, identity, ownership and removal outcomes. A real process holds a transferred lease. | Skipping the second lock fails before removal. Acquisition and partial recursive deletion remain outside this proof. |
| `proof/plan_laws.rs` and `study/cases.py` | Kani checks the fold for at most two emissions over one byte. Real CUDA adapters use controlled vendors. | No general bound on artifact size follows from this harness. |
| Production `supervision.py` and the glibc cases in `study/lifecycle.py` | Shell, foreground and preconfigured groups, Make, Ninja, stopped children, mask and descriptor ordering, cleanup and fault injection. | The first version missed a mask repair when a disposition repair failed and retired reserved descriptors in the wrong order. Both checks now pass. |

Other discriminators include a 1 GiB sparse file under an address-space
limit, a 13-byte upper write with the lower range untouched, a failed
editor after rebinding, repeated nested PTX includes, and a scratch lease
transferred with `SCM_RIGHTS`. The first scratch rewrite removed that
directory while the receiver still held the lease. The corrected version
leaves it available for the holder and cleans it on subsequent reuse.
The wrapper also stayed running on a child-only `SIGSTOP` without a
terminal, correcting an initial prediction about the original behavior.

**The proof gap is material.** The separate Rust proof tree has
32,960 lines at the clean baseline, 597 in the first job design and
1,493 in the connected job. The shared policy also depends on the
original Verus root, and the signal checks reuse its C model. Counting
only the local proof directory would omit both. Proof coverage still
differs materially.
An attempt to verify the recursive walk directly returned solver errors.
The smaller file-list proof assumes the child's answer. Verus
and Kani run outside the build. The native evidence assumes Linux AArch64
with glibc, one supervising thread, exclusive child reaping, stable pathname
bindings during destructive changes, a working procfs, cooperative hooks
and ordinary file and signal behavior. The study relaxes documentation
lints and omits the publication build, examples outside the selected
workflows, and production Nix test matrix. It has no real NVIDIA tool run,
privileged tujob interception, musl or x86-64 result.

## How to review and what to do next

These replay commands require the local experiment branches. For a
fresh clone of `main`, use the [production suites](verification.md#build-selection).

The directly buildable `study/runtime` on `review/consumer-files` uses
production scratch. The compact alternative is in `475aaf7:study/runtime`.
Read `git show review/consumer-files:study/README.md` and
`git show review/consumer-files:study/files.md` first. On that branch,
`bash study/replay.sh files` runs the four client builds and native
faults. The `proof`, `length` and `effects` modes isolate the checks.

Read `git show review/consumer-runtime:study/supervision.md` for the
earlier comparison. That branch's `study/README.md` links the contract,
replay, evidence and client pins. `results.txt` and `effects.md` describe
the earlier experiments. Run `bash study/replay.sh factors` in the
branch's development shell for the crossed implementations. The
`failures`, `proof`, `connection` and `effects` modes reproduce the
counterexamples and proof checks. The script uses private exports.

The study proposed the 5,165-line combination first. It still needed to
connect the observed launch to the edit, prove the recursive owner lifetime
and recover the ordered native read and write guarantees. The smaller
scratch implementation left the release rule unsettled and did not cover
arbitrary marker, retry and partial removal histories. The earlier 479
process lines required separate evidence that `OwnedJob` meets `DirectChild`
on every native result, `run_child` preserves the outcome and `run_then`
owns the right guards at each return. The one-occurrence recorder used for
editing cannot carry the repeated wait history. Publication retains its own users and contract.
