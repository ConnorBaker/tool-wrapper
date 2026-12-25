# What the wrapper can share with its proofs

## Decision: pause the migration search

At `798c4d1` we stopped looking for a large, behavior-preserving rewrite
of tool-wrapper. Keep the current implementation and verification boundaries.
This decision does not block fixes or work on the
[open verification obligations](verification.md#open-connections).

### What the launch change showed

The [GNU launch guarantee](verification.md#inputs-and-response-files)
depends on the arguments and descriptor bindings installed in the child,
not on how the walker represents a response occurrence. With no replacement,
`command_prepared(None)` uses the tool's **current** arguments. They must
still match the walked arguments. A replacement supplies its own words and
owners. Both launch paths require the [reopen assumptions](io-model.md#response-files)
and exclude shell fallback.

We tested that boundary by applying the `6213234` launch proof changes to
three trees: the earlier traversal at `fa21cc7` with just the installed-image
connection added, the redesigned traversal at `221ea7c`, and the actual
parent `0a2871e`. All three passed strict whole-crate Verus. This separates
the launch result from the traversal redesign. It does not replace the
latter's guarantees about child returns, registration order and cleanup.

Moving the general argument-selection interface into `221ea7c` reduced the
later change from two proof files to one. We replayed `19b8383`, `f7ec3a7`
and `0a2871e` unchanged and compared both routes to the same final tree.
Churn counts insertions **plus** deletions under `src/`, `proof/` and
`verification/`. A file touched in two commits counts twice.

| Measure | As committed | Interface introduced earlier |
| --- | ---: | ---: |
| Traversal change, lines of churn | 1,858 | 1,892 |
| Three intervening changes | 756 | 756 |
| Launch change including checks | 223 | 191 |
| **Total churn** | **2,837** | **2,839** |
| File touches | 35 | 35 |
| Net lines at the endpoint | −203 | −203 |

The earlier interface cost 34 lines of churn to avoid 32 later. The final
size was fixed by construction; the total churn was not. A separate one-file
solution grew the proofs by 23 lines instead of 27, but lost independent
results for arbitrary argument and owner sequences. Restoring all the
theorem interfaces brought that alternative to a net increase of 49 lines.
This is one change sequence, not a lower bound on future designs.

Keep checking the public entry point itself. As a control, returning an empty
path from [`InputFiles::reserve`](../src/files/staged.rs) while retaining
both files failed the [native test](../src/files.rs) before and after
`19b8383`. Verus accepted the mutation before that change, when it checked
a separate composition, and rejected it afterward.

### When to reopen

* Name a family of implementation or proof obligations that will disappear,
  not just move. Count replacement code, surviving proofs, checks, tooling
  and work transferred to CUDA and tujob. The research screen was roughly
  6,000 **net** physical lines against a [60,597-line wrapper](measurements.md#redesign-size),
  not a quota or a measure of correctness.
* Compare a complete workflow against the same independent laws, including
  failures, observable prefixes, resource use and retirement order. Preserve
  the verification scope and trust assumptions. Changing a requirement is
  a separate decision.
* Challenge the estimate with a simpler alternative, a change that a check
  must reject, and a second requirement. Count the cost of establishing the
  boundary as well as using it.

The committed side can be inspected with `git log --numstat fa21cc7..6213234 -- src proof verification`.
The experimental patches and replay are local research records, not package
checks. The comparison ran on AArch64 Linux. Five additional attempts to
remove launch premises reached the solver limit and were inconclusive.
Where those Git notes are available, see
`git notes --ref=change-amplification show 798c4d1` and
`git notes --ref=architecture-decisions show 798c4d1`.

## Earlier comparisons

The studies below used local `review/*` branches. Their measurements and
recommendations refer to the stated revisions. See the
[verification inventory](verification.md#work-status-and-next-steps)
for the checks shipped with the library.

The [producer and editor comparison](producer-editor.md) examines
the two CUDA calls that consume a freshly produced file. Removing the
private output interface makes the wrapper 55 filtered lines smaller.
The separate Rust proofs shrink by 48 physical lines. Compiled checks
grow, the native proof takes more solver work and some generality is
lost. This result gives no basis for projecting the consumer runtime's
implementation savings onto its proofs.

The [two-consumer comparison](consumer-runtime.md#isolating-the-process-change)
found that the first compact runner could mistake a stopped child for a
reaped one and lose the caller's signal state on unwind. Keeping the
production wait and cleanup policy and combining the surrounding drivers
saves 479 filtered lines on the earlier implementation. The
[file comparison](consumer-runtime.md#isolating-the-file-changes)
exposed a symlink traversal, unnecessary descriptor duplication and
incorrect interrupted I/O handling in that family of smaller runtimes.
With the production supervisor, the corrected designs save 1,068 lines
retaining production scratch or 1,419 replacing it. Assuming two
descriptor observations were identical allowed a broken editor through
verification. [Varying the second sample](consumer-runtime.md#which-repetitions-matter)
caught the same mistake. The local experiments below
exposed a gap between Linux cleanup and its proof but kept most of the
surrounding interfaces fixed.

The later [artifact workflow comparison](artifact-workflows.md) changed
the size recommendation. Starting with the output bytes that two CUDA
clients need exposed a smaller common operation for ELF and archives.
The ordered edit prototype saves 478 filtered lines with unchanged CUDA
callers. [Restoring the format proofs](artifact-workflows.md#restoring-the-proof)
leaves 249 lines of savings in storage, where native verification is
still incomplete. [Sharing the selector with the native proof](artifact-workflows.md#where-the-native-proof-composes)
retains full-root verification at the original filtered size.

The three process changes since `71344418b3b4` took the filtered library
from 6,954 to 6,795 lines. They simplified [group selection](launch-groups.md),
[launch](launch-lifecycle.md) and [process interfaces](measurements.md#process-interfaces).
They did not test whether the whole supervision protocol could go away.
The experiments below start from the same clean export of `ce9d0362c723`.
They are alternatives, with no change to the shipped APIs.

## 1. How far can a domain law drive execution?

The [completion law](design.md#deriving-process-completion) gives the
[cleanup driver](../src/process/reap.rs) its cases directly. After
`ECHILD`, ownership has been lost. Otherwise probe once. A returned
status or probe error ends the operation. Only an outstanding child
permits a direct kill. Success or `ESRCH` permits a blocking wait. These
cases determine both the report and the effects allowed before return.

The [supervisor](../src/process/supervision.rs) needs more than a decision
about the next call. A shared continue requires a fresh wait. A matching
stop request and stopped child may arrive in either order. The executable
`JobControl` remembers the unmatched request and observed stop. The
[stop law](../proof/process/job.rs) and [routing law](../proof/process/routing.rs) say
which prior observations justify those values. Keep the two small fields
and prove how they change. Replaying an unbounded history in the running
wrapper would add storage and work.

The distinction matters even when both representations produce the same
final status. Verus rejected skipping the fresh wait, killing before a
probe and reporting a failed kill on `ESRCH` in the version without the
phase machine. Each changes a required effect or a report.

## 2. Which representations can the program and verifier share?

The existing [child adapter](../proof/process/native_child.rs) also maintains nine
ghost phases and a pending delivery. Removing them and using the
[public report relation](../src/process/launch.rs) to authorize release
saved 114 physical lines. The compiler expansion was byte-identical.
This is real duplication in the returning path. It explains none of the
remaining runtime source size.

There was a counterexample to treating the two interfaces as equivalent.
A new caller with a freshly admitted child called `terminate` immediately
and returned without producing a report. The original precondition
rejected the call. The history-only interface admitted it, even though
the actual report-producing path still verified. A law on completed
reports cannot constrain every caller of an independently exposed effect.

Adding requirements on the observations themselves rejected that caller.
For example, termination requires a probe of this child with no status.
Forwarding requires the matching receipt and, where applicable, a live
repoll. This cost 37 of the 114 saved lines. The tested cases establish
specific distinctions. No equivalence proof covers every possible client
or nonreturning prefix.

## 3. When does a native observation suffice?

A consuming [wait](../proof/process/native_wait.rs) can establish the owner,
requested flags, status word and sampling interval directly. It does not
establish which earlier waits and signal attempts were permitted.

The `witness` experiment checked these histories against the existing
predicates. Each uses handle 42, PID 23 and wait flags 11. The child
becomes waitable at time 1 with status 0. The final sample is at time 2
and the report is at time 3.

| Prefix before the same terminal wait | Timed waits, final receipt and completed stops | [Wait and event order](../proof/process/primary.rs) | [Routing](../proof/process/routing.rs) | Successful report allowed |
| --- | --- | --- | --- | --- |
| Empty | Yes | Yes | Yes | Yes |
| Another consuming wait at time 1 | Yes | No | Yes | No |
| A live poll at time 0, then a signal 10 attempt returning `-1` without a receipt | Yes | Yes | No | No |

These are counterexamples to weakening the specification. They make no
claim that Linux can deliver two consuming waits for the same child.
The proof used the actual `timed`, `returned_wait`, `returned_stops`,
`sequence`, `routed` and `accounted` predicates. This gives a reason to
keep one ordered history with separate laws over it. A second record of
the terminal status cannot recover either distinction.

## 4. What can a different API or owner remove?

### Supervision

All rows use the [same counting method](measurements.md#redesign-size).
Deltas are relative to the first row. Source includes comments, inline
contracts and tests. The first three numeric columns count Rust
under `src/`, Rust under `proof/` and files under `verification/`.
Solver columns are millions of resource units, for the named function or
the whole proof. They are sensitive to the verification context.

| Design | Source | Proof | Checks | Filtered library | `supervise` | `run_blocked` | Whole proof |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Current | 30,059 | 32,960 | 6,772 | 6,795 | 4.91 | 14.99 | 422.78 |
| History alone | −79 | −35 | 0 | 0 | 4.18 | 48.15 | 455.58 |
| History with effect preconditions | −42 | −35 | 0 | 0 | 6.42 | 48.15 | 455.00 |
| Same, hide the release predicate | −33 | −35 | 0 | 0 | 6.11 | 47.59 | 457.30 |
| Same preconditions, pass the actual result to release | −42 | −35 | 0 | +2 | 6.42 | 36.97 | 445.30 |
| Direct driver on the owned child | −89 | −140 | +12 | −29 | 75.28 | 59.82 | 542.60 |
| Direct driver with a separate suspension contract | −106 | −116 | +12 | −29 | 60.75 | 59.82 | 531.07 |
| Separate suspension, consume the child and return it with its result | −79 | −115 | +29 | −11 | 60.75 | 70.21 | 539.99 |

The direct driver removes the `DirectChild` effect interface. It calls
the wait and forwarding operations on the admitted child and observes
the kernel under verification. It still needs the launch adapter and
contracts for native behavior. Its loop exceeded the original solver
budget. The measured versions used a separate prover and a limit of 60
for that function. Isolating the multi-call suspension helped. The
expanded library stayed identical between those two designs.

Pairing the result with the consumed child prevents a caller from
constructing the pair through the ordinary API. That moves responsibility
for unwinding into `account`. The compiled check now follows the move,
the conditional release of the unused error callback, the child and the
outer restoration guard. The ownership choice changed which code owed
the proof.

The largest saving was 217 of 69,791 physical lines and 29 of 6,795
filtered lines. The process module accounts for 1,908 filtered lines.
Only 182 are in `supervision` and 33 in `reap`. The rest of the library
also includes artifact handling (1,005), responses (879), scratch (582),
outputs (540) and files (533). A large reduction needs a change spanning
capabilities or callers. These measurements do not identify a large
removable protocol elsewhere.

### Give up the resident supervisor

The same adjacent-vendor probe ran against the eight supervision rows
above and two alternative bodies of the [supervise example](../examples/supervise.rs).
It checked normal exit, signal death, inherited ignored `SIGCHLD`, a
blocked `SIGUSR1` sent to the wrapper PID, and a missing vendor. The
vendor waited for `SIGUSR1` and returned 42 on receipt or 43 on timeout.

| Implementation | Exit and signal | Exit 37 with ignored `SIGCHLD` | Wrapper signal | Missing program | Vendor PID equals wrapper PID |
| --- | --- | ---: | ---: | ---: | --- |
| All eight supervisors | 37 and `SIGTERM` | 37 | 42 | 127 | No |
| `Command::status()?` then `exit_status` | 37 and `SIGTERM` | 1 | 43 | 1 | No |
| `Tool::forward` | 37 and `SIGTERM` | 37 | 42 | 127 | Yes |

The AArch64 GNU release example had 300,932 bytes of `.text` originally,
297,060 with the direct driver, 281,220 with `status` and 271,236 with
`forward`. These are linked example sizes. Each example uses a library that still
exposes the other APIs. The `status` example sends both
kinds of error through the wrapper's ordinary error path. Mapping a
missing program to 127 would repair only that column.

Successful replacement leaves no parent to restore signal state, return
a `RunReport`, retire scratch before a callback or edit output after
success. The [consumer audit](measurements.md#target-and-consumer-checkpoints)
also found tujob's pre-exec setup and nvcc's redirection before the choice of exec
or supervision. An argv-only interface would transfer those obligations
to the adapters. Use replacement where the caller has no work after
success. The [installed shim](../src/bin/tool-wrapper.rs) already does.

### Response-file ownership

For an independent check, two versions removed the borrowed/owned split
from the [recursive walk](../src/response/replay.rs). Both used one owned
vector per frame, with the same traversal, validation, staging and
editor retirement. Both verified the modeled byte and owner laws. The
[response contract](design.md#response-file-reuse) also requires that the
original argv stay borrowed until the first replacement.

| Root policy | Filtered library | Source | Proof | `replay::walk` units, millions | First word uses original allocation |
| --- | ---: | ---: | ---: | ---: | --- |
| Borrow until first edit | 6,795 | 30,059 | 32,960 | 22.59 | Yes |
| Copy on entry | −12 | −23 | 0 | 33.37 | No |
| Consume caller's vector | −17 | −19 | 0 | 24.57 | Yes, for the vector supplied |

A counting allocator measured requests during the public GNU walk of
4,096 ordinary 96-byte words. Input construction was outside the count.
Each edit supplied a fresh 96-byte replacement.

| Caller | Unchanged | Stop at first word | Replace last word |
| --- | ---: | ---: | ---: |
| Current | 0 | 0 | 491,520 |
| Eager copy | 491,520 | 491,520 | 491,616 |
| Transfer ownership | 0 | 0 | 96 |
| Clone at the caller before transfer | 491,520 | 491,520 | 491,616 |

The [first-edit test](../src/response/tests.rs) rejected the eager copy
on pointer identity. The by-value version passed the 30 response tests
after adapting the callers. It consumes the words even when unchanged,
stopped or failed. A caller that needs them again must arrange retention.
CUDA's inspection and rewrite entry points take borrowed arguments. For
that use, moving the copy to the caller loses the allocation advantage.
An owned path can benefit an editor that can give up its input on
every outcome.

## 5. Which tool earns its cost?

These changes were introduced individually on the starting tree. A pass
here refers only to the named checks.

| Deliberate error | Verus | Kani | Compiler MIR and native checks |
| --- | --- | --- | --- |
| Decode a stopped wait on byte 126 instead of 127 | Child proof rejects | Unix wait classifier rejects | MIR accepts |
| Clear bit 7 when converting the returned word to Unix status | Child proof accepts | Unix round trip rejects | MIR accepts |
| Force a process recipient in the production Linux adapter | Supervision and native-child proofs accept | Producer harness accepts | MIR rejects |
| Request `SIGTERM` during fatal cleanup | Cleanup and native-child proofs accept | Producer harness accepts | Existing MIR accepts. Native owned-child test rejects |

Use **Verus** for unbounded sequences, ownership and the relation between
a real driver and independent domain laws. It can only speak for the
adapter it verifies. In the direct design, forcing the recipient in
shared Rust also failed verification. The wait conversion and the
production-only kill operand remain separate boundaries.

Use **Kani** for the actual Unix conversion, machine representations and
bounded interactions. The [wait harness](../proof/kani.rs) compares
against the standard library for an arbitrary 32-bit word. The
[producer harness](../proof/process/producer_runner.rs) stubs `launch::run`.
It cannot distinguish faults inside the skipped call.

Use **MIR** to check which values cross a compiled boundary and who drops
an owner on unwind. A separate six-line extension to the
[inspector](../verification/tests/editor-unwind.py) checked that `terminate` uses the owned handle, `SIGKILL` and the returned
error. It rejected the changed signal and passed the Rust
suite on both architectures. The [real process test](../src/process/linux/tests.rs)
independently checked death by `SIGKILL` and survival of a sibling.
Neither check supplies general kernel semantics.

## Evidence and limits

The full Verus runs used the pinned development shell, `f823b28` on
AArch64 Linux, the proof crate, `--no-cheating`, four verifier threads
and `--time-expanded --output-json`. The negative controls used focused
module checks. The direct driver also passed the Rust, process, Verus and
Kani package suites on both Linux architectures. Its Kani launch stub
needed the same concrete I/O error type as its new driver. The other
rows have the narrower evidence described above. No timing conclusion
is drawn from parallel runs.

The [wait and delivery assumptions](io-model.md#wait-and-delivery-effects),
[external contracts](verification.md#obligations-by-owner) and
[open connections](verification.md#open-connections) still apply.
A native observation must refer to the same child or descriptor as the
public result. No version proves the complete installed process against
Linux. The useful next criterion for removing a layer is whether the
remaining evidence rules out its bad prefixes, including calls by a
different client, at lower total cost.
