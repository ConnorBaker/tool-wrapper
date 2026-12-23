# A producer and its editor

This comparison records the earlier private-interface experiments.
The strongest of those candidates still translated Linux observations
to a second event sequence. It saved 162 physical lines overall.
The [current direct editor](verification.md#producer-and-editor) instead
checks the file and callback against the native observations as they
occur. The branch results and proof names below refer to the original
comparison.

CUDA caller is 162 of 72,092 lines. It gives up a general proof
about a private interface and increases solver work. Those differences
rule out claiming an equivalent reduction in verification cost.

CUDA's nvlink and nvprune hand the resolved output of one command to
an editor. nvcc keeps a set of earlier observations across the command
and rewrites generated PTX. These calls require the same freshness,
ownership and failure rules. Only the first two ask the library to run
the command. Preserve the public reports even when the adapters project
them to an exit status.

## Acceptance criteria

* Resolve the requested path against the command's working directory.
  A rejected initial sample retires the editor then the command without
  launching. Otherwise run that command once without a scratch lease.
* Only an ordinary zero exit of this child with successful restoration
  allows a second lookup. On refusal retire the unused editor and return
  the entire report. A cleanup wait that reaps zero cannot admit an edit.
* The later name must be a changed, singly linked regular file matching
  the opened version. Check size and mode again on that descriptor.
  Preserve order, exact callback input, and the descriptor binding
  through retirement. Keep every visible partial write on failure.
* After a callback error inspect the name again while holding the file.
  Unlink only the same singly linked regular inode. Preserve both errors
  and uncertainty on unlink failure. Only successful edits report close
  errors. An unwind retires the descriptor without unlinking.

Compare the same verification root, compiled ownership checks, native
faults and client code. Charge assumptions, test code and proof glue as
well as executable source. Keep the [external contracts](io-model.md)
fixed. Removing a check or accepting a stronger premise earns no saving.

## What changed

The control at `ce9d0362c723` runs two protocols. A generic producer
accepts an output implementation and a runner. A separate standalone
file owner supports tracking multiple outputs across a single command.
The native proof also joins preflight, launch, editing and cleanup over
the system history. Each experiment keeps the public API, including
the standalone operation, and changes which of these pieces exists.

| Review head and code revision | Experiment | Result |
| --- | --- | --- |
| `review/producer-scope` • `c1c7112` | Fold both producer drivers into `src/files/produce.rs`. Reuse the standalone owner's capture and edit, and keep the generic file interface. | The 144-line shared driver needs the actor, signals, task, releases and trace under verification. The separate proof shrinks while the combined tree grows. |
| `review/producer-concrete` • `16ac4c3` | Remove the generic producer, seven-operation `Output` interface, its installed implementation and corresponding native trait implementation. Compose `GeneratedFile::new`, `run_command` and `GeneratedFile::edit`. Expand the same edit algorithm with real primitives and with recorded native operations. | A plain Rust error adapter can substitute the wrong filename. Reject this version. |
| `review/producer-return` • `b1683bd` | Give the report to one shared `direct::complete`. Either continuation supplies evidence together with its result. Cargo uses the unit type for evidence. | Verus now rejects a lost error inside that choice. Compiled checks still have to tie the continuation to the edit. The wrong filename still passes. |
| `review/producer-owner` • `9695298`, checked at `e7a4278` | Keep the concrete operations. Make `Tracked::finish` consume the captured owner and raw answer. Prove the returned path and cause once in the actual function. | The compiler check follows both inputs to that call. It rejects the filename substitution. The last revision also checks the length operand. This is the strongest smaller candidate. |

### Costs

Physical lines count every line of Rust under `src` and `proof`, and
every file under `verification`. The combined column also includes 844
lines of C models and Cargo files under `proof` and 1,457 Rust lines in
the migrated CUDA caller. The caller is byte-identical across the
comparison. tujob does not use this API. No charge moves into that
caller. This is a comparison of the measured trees, excluding packaging,
documentation and the one-off comparison scripts.

| Revision | src | Rust proofs | verification | Combined | Difference | Filtered wrapper / publish |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Control | 30,059 | 32,960 | 6,772 | 72,092 | 0 | 6,233 / 6,795 |
| Shared producer | 30,144 | 32,907 | 6,756 | 72,108 | +16 | 6,244 / 6,806 |
| Concrete, wrong name unchecked | 29,916 | 32,916 | 6,773 | 71,906 | −186 | 6,172 / 6,734 |
| Paired return, wrong name unchecked | 29,956 | 32,920 | 6,780 | 71,957 | −135 | 6,186 / 6,748 |
| Owner, length unchecked | 29,928 | 32,912 | 6,783 | 71,924 | −168 | 6,178 / 6,740 |
| Owner with length check | 29,928 | 32,912 | 6,789 | 71,930 | −162 | 6,178 / 6,740 |

The filtered counts use the earlier [consumer study](consumer-runtime.md)
filter on expanded library code. CUDA adds 1,115 filtered lines to
every row. Physical counts include macro definitions once, including
code behind configuration switches. In the four affected file modules,
`study/account.py` separates explicit proof regions and contracts from
the trailing test modules. Mixed declarations, macro bodies used in
both builds, comments and whitespace stay in the remainder. The
specialized driver's proof-only ranges are enumerated in the script.
These columns partition the affected source and must not be added to
the first table.

| Revision | Inline proof | Tests | Remainder | Total | Direct SMT | Full SMT |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Control | 230 | 351 | 448 | 1,029 | 9.64 | 422.78 |
| Shared producer | 292 | 351 | 471 | 1,114 | 20.28 | 433.42 |
| Concrete | 204 | 316 | 366 | 886 | 12.08 | 432.00 |
| Paired return | 219 | 316 | 391 | 926 | 13.93 | 433.85 |
| Owner | 207 | 316 | 375 | 898 | 13.27 | 433.19 |

The owner's reduction consists of 73 lines in the remainder, 35 in
test setup, 23 in inline contracts, 32 in the native proof, and 16 in
Kani adapters, less 17 additional lines checking compiled code. The
test for a truncation between samples now supplies only the primitive
it needs. It still checks that the callback is withheld and the file
is retained. The 54-line net change in the three proof categories and
compiled checks includes the loss of generality below.

SMT columns give millions of solver resource units from the full
`--no-cheating` run. The direct group includes `direct`, `generated_file`,
`native_direct_output` and `public_producer::direct_native`. Moving the
policy to its native use cuts `direct` from 1.21 to 0.12 million but
raises the native proof from 8.30 to 13.04 million. Even unchanged
modules can vary. For example, `native_publication_io` moves from
24.86 to 29.42 million. The table reports observations from these
roots. Resource counts are sensitive to solver context and measure
neither elapsed time nor the difficulty of maintaining a proof.

## What happened to the proofs

File and function names in the table refer to `e7a4278`.
The [production inventory](verification.md#work-status-and-next-steps)
and [external contracts](io-model.md) still apply. A caller that
supplies an arbitrary editor must meet its callback contract. The
table distinguishes that editor from the CUDA programs tested below.

| Observable requirement | Evidence retained or replaced in the owner design | What could still go wrong |
| --- | --- | --- |
| Resolve the right name before launching. Distinguish an absent name from a failed lookup. | [Path law](../src/unix_path.rs), `output_metadata`, `Tracked::capture` and `sampled` feed the public `observed` predicate. `native_direct` checks the no-follow operands and errno. Compiled checks follow the path and version through the owner. | Path conversion still relies on the Unix and standard library contracts. One symbolic working directory cannot prove all byte spellings. |
| Reject unsuitable preflight without a launch. Release the unused editor first. | `preflight_retired` accounts for command captures and stdio. `direct_producer_admission` follows the two exits and unwind edges in the compiled public call. | The command destructor contract and returning callbacks still matter. A nonreturning destructor prevents a returned report. |
| Use this child and preserve all outcome and restoration fields. Never edit on refusal. | The [runner](../src/process.rs), [predicate](../src/process/producer.rs), [runner harness](../proof/producer_runner.rs), `retained_launch` and `edited_producer` remain. Removing restoration from authorization fails Verus. Compiled checks follow the original command, absence of a lease, decision and returned report. | The old and new proofs depend on launch, child and signal contracts. Neither closes the [live process connection](verification.md#open-connections). |
| Test freshness, acquire this file, then admit the editor with the right size and mode. | `direct::finished` still relates the successive observations. `edit_fresh!` implements that policy in both builds. `record!` checks each primitive against `observed_step` at its call. [Admission](../src/artifact/admission.rs) still takes an independent sample. Dropping the length comparison fails Verus. | The two builds bind primitives differently. The concrete compiler check catches borrowing a different file. The width control below passes that check. |
| Lend the opened description once. Preserve the actual callback reply, even on partial failure. | `generated_result`, `promised`, `report_editor` and the [storage law](../src/artifact/storage.rs) keep the binding and callback obligations. `recorded` and `release_owner` retain each intermediate state. The ELF and archive proofs remain in the full root. A retained descriptor distinguishes the order of partial writes. | The public proof uses the editor contract and a stable file view. Native probes exercise specific callbacks. General composition with arbitrary caller mutations remains open. |
| Inspect the name while the file is still held. Preserve primary and cleanup errors. Close exactly once. | `failure_attribution`, `released_owner`, `native_direct`, the [close model](../proof/direct_close.c) and compiled owner tracking remain. Removing the inode test fails Verus. Rebinding, extra links, interrupted close and failed unlink have separate checks. | The filesystem must preserve the admitted binding between the final lookup and unlink. A failed unlink does not establish the state of the name. |
| Preserve results at the public return and retire owners on unwind. | `Tracked::finish` proves `public_result` and `inner(r) == raw`. MIR checks each residual, owner move and callback handoff in both panic modes. The unwind test checks the retained name and released descriptor. | MIR covers selected control and data flow for the pinned compiler. It is sensitive to changes in lowering. Aborting has no Rust unwind guarantee. |
| Permit standalone capture and later PTX rewriting. | `GeneratedFile::new` and `edit` use the same owner as the command path. `rewrite_text`, the native text proof and byte, error and unwind tests remain. | The nvcc adapter builds. No live multi-output nvcc execution was performed here. |
| Keep publication, file staging, response handling, scratch, diagnostics and other consumer features. | Those implementations and proofs remain. The generic event macro is still used under `publish`. The MIR check follows the same reservation and section calls with the compiler's shorter names. | Their existing open obligations remain. The consumer examples cannot establish publication durability or arbitrary nested execution. |

**Lost generality.** Production proves `direct::edit` for any
implementation of its private `Output` trait with an existing history.
It also quantifies over an injected producer. The shared producer
removes the latter. The concrete designs remove both. The owner's
native proof starts a fresh edit trace on the actual actor and relates
it to preflight and launch. It establishes the same public history law
under the native contracts. It cannot be reused to prove a new
interpreter correct for an arbitrary pre-existing event prefix.

**Still separate.** The shared edit body avoids proving two versions of
the policy. The public Rust composition and `edit_after_native` still
join their operations separately. Verus verifies `edit_output_native`
against `observed`, including the path, report, callback and native
observations. There is no theorem identifying all executions of the
Cargo binary with that proof. In particular, an erroneous argument in
the Cargo binding can leave the verified expansion unchanged.

## Distinguishing failures

* At `e09de77`, replacing `file.edit(edit)?` with an ignored result
  passed both compiled checks. At `16ac4c3` the check follows the
  original result through the success arm and the residual on error.
  The owner version rejects the omission under both panic strategies.
* Returning an empty path in the error still passed in both
  `16ac4c3` and `b1683bd`. The owner now returns its own path.
  Substituting an empty path before that call fails the compiled
  check. Supplying a different file to `edit_checked` fails too.
* Returning success for an error inside the paired continuation fails
  its postcondition. Discarding the reply in the actual Cargo closure
  fails the compiled check. This separates the value law from the
  obligation to use the value.
* In the owner's Cargo adapter, narrow the expected length through
  `u32`. Both MIR checks, the Rust tests, the Linux producer fixture
  and all 37 original CUDA predictions still pass. Both nvlink and
  nvprune then falsely report a length change on a fresh sparse file
  of 4 GiB + 124 bytes. The five unmodified builds edit it successfully.
  The ordinary 1 GiB sparse cases distinguish memory use but miss this
  conversion. The same substitution in the original `DirectOutput`
  adapter gives the same false refusals and passes the old checks.

The [shipped checker](../verification/tests/editor-unwind.py) now
requires the exact file, full length and editor at the installed call
and a direct return. This replaces one pattern. The owner version
must trace the length back to the same opened pair as the file. That
costs six more lines in `e7a4278`. Both updated checks reject
truncation in both panic modes. This is a pre-existing gap that
survived the change of architecture.

### Check the installed call

The other verification strategy takes the public call as the unit
of proof. `study/call.rs` on `review/producer-owner` adapts the
[earlier runtime check](consumer-runtime.md#which-repetitions-matter)
to the actual library. Kani enters at `edit_output`. The symbolic
launch operation supplies an outcome and restoration, observes the
original command and absence of a lease, and changes the command's
working directory. The real supervisor adapter, runner, command
retirement, admission, error handling and return execute together.
Every file lookup must still use the original `c/x`.

The harness compares independently chosen preflight, postflight,
opened, admission and cleanup replies. It checks the expected set and
order of effects, including command and callback captures, and uses
the C close model to count calls and errno samples. The concrete
editor checks the file variant and its exposed length. A truncated
length violates callback admission, lifetime and size assertions.
It can admit a changed file as well as falsely reject an unchanged
one. The [Rust regression](../src/files/generated.rs) truncates both
an eight-byte file and a sparse 4 GiB + 1 byte file to one byte.
Both faulty adapters call the editor in the second case. Both correct
adapters withhold it and release the capture. The seven extra test
lines are common to this working tree and `a69b201`, after the
comparison revisions.

| Same public-call harness | Successful properties | Unreachable | Failed | Covers reached |
| --- | ---: | ---: | ---: | ---: |
| Control | 2,816 | 25 | 0 | 10 / 10 |
| Owner | 2,824 | 25 | 0 | 10 / 10 |
| Owner with narrowed length | 2,821 | 25 | 3 | 10 / 10 |

All three executions reach the cover cases. Only the separate
assertions distinguish unauthorized callback admission, incorrect
size and retirement on the wrong branch. Unreachable properties
receive no credit. Kani's default solver took 274 and 549 seconds
for the two valid programs in single runs. Both had affinity 0–19,
with initial one-minute loads of 6.51 and 8.94 respectively and other
checks running. The comparison supplies no stable timing ratio.

This harness assumes one command, path, synthetic descriptor and
returning callback. It stubs launch, PID and watch-set sampling,
stat, open, flags, unlink, descriptor drop and two C-string operations.
It uses representative errors, a reaped supervision failure, symbolic
wait status and repair outcomes, and an unwind bound of four. It
groups some early failures. It does not prove every errno payload,
all cleanup reports, arbitrary callbacks, native byte effects, child
execution or panic cleanup. The wider Verus contracts, existing
runner and primitive harnesses, MIR and live checks stay in the bill.

### What the comparison costs

The separate public-call check costs 417 Rust lines, 30 lines for
ordered effects and 35 lines for its C model. If only the owner design
had to carry those 482 lines, the apparent 162-line reduction would
be a **320-line increase**. Keeping the check for both designs
preserves the absolute difference. The remaining 357 lines under
`study` are for the comparison itself. The shared CUDA migration and
fixtures at `ba5fb8f` add 433 more lines. The stronger producer fixture
in the main checkout adds 34 lines to every native run. The local ELF
proof and compiler check add 65 and nine respectively. These common
costs and the additional regression bring the two measured trees,
including all that study material, to 73,479 and 73,317 lines.
None of these branches was merged into production.

### Decision

There was real duplication in the generic driver and its translation.
Removing that interface saves little because the next consumer needs
the evidence it used to carry. An observation of the opened file
cannot authorize a later unlink. A verified launch report cannot prove
that the caller returned it. The owner is useful where two operations
need the exact same name. It cannot replace evidence about two
independent samples or about the operands of a compiled call.

Even deleting the original 1,029 lines in the affected file modules
and all 1,079 lines of the three changed Rust proof files would remove
only 3% of the 69,791 lines in the first three cost columns. That
thought experiment includes deleting tests and required guarantees.
It bounds the opportunity in those files alone. A large reduction
needs a change across multiple workflows. A useful next comparison
would ask whether response traversal, path rebasing and replay can
share a single account of the original arguments and replacements.
The `paths`, `response_walker` and `replay` modules use 78.45 million
solver units together in the control. Whether those obligations
overlap is still unknown. Preserve early
termination, deferred rebase failures, exact ancestor errors and the
lifetimes of changed inputs through exec. The [earlier experiments](consumer-runtime.md)
show why a smaller traversal without those connections is insufficient.

## Reproduce

The experiment requires the original local review branches, including
`review/producer-owner` at `6ab2c3c`. A clone of `main` alone can run
the [production suites](verification.md#build-selection). From the main
checkout with those local references, make the CUDA repository
at `c6ca4fdb3137` available as `../nixpkgs-cuda-wrappers-rust-deps`
or set `CUDA_REPO` to its absolute path. The script exports commits,
applies the same caller migration to every build and removes its
temporary directory. Only the negative controls change library code.

```bash
(
  set -euo pipefail
  tmp=$(mktemp -d)
  trap 'rm -rf -- "$tmp"' EXIT
  git archive 6ab2c3c study | tar -C "$tmp" -xf -
  for mode in count all faults width regression working call; do
    nix develop --no-write-lock-file --command env NIX_BUILD_CORES=4 bash "$tmp/study/run.sh" "$mode"
  done
)
```

* `count` reads the files without compiling. `all` checks all five
  exports, including the entire Verus crate, Cargo tests, Clippy, both
  panic strategies, the Linux producer fixture, expanded sizes and the
  two real CUDA adapters. `fast` skips Verus. The last compiler-only
  change at `e7a4278` leaves all Rust sources and proof roots identical
  to `9695298`.
* `faults` checks seven compiled fault cases and the focused
  Verus rejections. `width` compares the original and corrected compiler
  checks on both adapters and their faulty versions, then runs the
  original and large-file cases. `regression` runs the ordinary tests
  and Clippy with the new sparse case, then requires the specific panic
  in the two broken builds.
* `working` runs the full existing Kani suite on the owner with the
  additional ELF proof and checks the adapted ELF MIR assertion.
  `kani` uses the pinned version without the extra ELF work.
  `call` registers the additional public-call harness beside
  `proof/producer_runner.rs`. It checks the control, the owner and
  the width fault sequentially. It requires the callback assertion
  to fail on the faulty version. Allow substantial solver memory.

The runs used AArch64 Linux with glibc, CPUs 0–19. The five-build
replay started at a one-minute load average of 8.90. The final Kani
suite started at 2.94.
Every build passed 139 library tests, eight CUDA tests and the
full Verus root. For the five distinct Rust programs, the root reported
1,569, 1,567, 1,556, 1,557 and 1,557 verified items. Their number changes when
private abstractions disappear. The original concrete build passed
57 Kani harnesses and the owner with the additional ELF check passed
58. Kani was not rerun across every intermediate design.

The CUDA checks use stand-in vendor commands. They predict the status,
retained name and bytes through a previously opened descriptor. A file
size limit allows exactly 13 bytes of the higher section to change
before failure. The lower section must remain intact even after the
name is removed. These are actual Linux adapter executions on constructed
inputs. Live NVIDIA binaries, privileged tujob execution, x86-64 and
musl were outside this run.
