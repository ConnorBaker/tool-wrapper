# Simplifying the implementation and its proofs

The numbered proposals describe the reviewed 18,532-line tree. [Implementation draft](#implementation-draft) records the changes subsequently tried in production code and the proof root.

1. **Give positioned writes one failure contract.** Generalize the archive metadata write specification to an arbitrary artifact range and use it for ELF sections and whole-file writes. Under the documented stable-file assumptions, an error on the second disjoint edit must preserve the first, retain the length, and confine further changes to the attempted range. Buffered writes may commit a prefix. Direct I/O needs a weaker condition within that range. Carry the observed error to the public return. An implementation that substituted a malformed-ELF diagnostic for a payload write error passed all 343 Verus checks. That change should fail the shared contract. [Archive write](../src/artifact/metadata.rs) · [ELF edit](../src/artifact/sections.rs) · [Whole-file write](../src/artifact/rewrite.rs)

2. **Use the ELF rows and strings already borrowed from `object`.** One pass now checks the borrowed rows and produces the ordered callback ranges and temporary overlap workspace. It removes the projected row vector and the separate layout model. The earlier bufferless trial scanned unselected rows twice and took about 46% longer with one match. The current planner saved 14 allocation or reallocation calls with zero, one, or all of 32,764 one-byte payloads matching. Median time fell from 476 to 159 µs with zero matches and 631 to 585 µs with one match. It rose from 1,084 to 1,212 µs with all matches. These are averages of two 15-warm-sample medians per case, from separate aarch64 release builds on core 16 at one-minute load 4.85. [Planner](../src/artifact/elf.rs) · [Callback driver](../src/artifact/sections.rs)

3. **Put child-pipe admission in the verified driver.** The Linux adapter closes the parent-held stdin pipe and checks for stdout and stderr pipes that supervision would leave undrained. The driver currently accepts whatever rejection decision the adapter supplies. Have the adapter report pipe presence, then let the driver derive the decision and take the existing cleanup path. An accept-all mutation should fail. This strengthens an application guarantee even if it adds lines. [Launch contract](../src/process/launch.rs) · [Native adapter](../src/process.rs)

4. **Remove duplicate representations and unnecessary proof steps first.** The ELF callback loop now needs one assertion about the previous visit history where it used twelve lines. Reversing the loop still fails. In another disposable copy, passing the existing response `Kind` through `GroupStep` eliminated `Decision`, its conversion, and a per-variant agreement clause. This removed 16 lines. All 343 Verus checks and 74 all-feature library tests passed on aarch64 Linux. An earlier two-line command-name rewrite using `Option::or` and `slice::to_vec` ran into missing specifications in the pinned verifier. [ELF loop](../src/artifact/sections.rs) · [Response group](../src/response/replay.rs) · [Command name](../src/process/command_words.rs)

## Four redesigns at subsystem scale

5. **Let ownership express which child may be signaled or reaped.** The session owns one child from spawn through supervision and cleanup. Verus checks authority at each operation from the latest observation. A terminal poll and an uncertain final cleanup wait retire access. The same observation determines the report. The native identity premise uses the open part of the lifetime, Linux's reservation under exclusive reaping, and group membership at the time of each send. [Supervisor](../src/process/supervision.rs) · [Cleanup](../src/process/reap.rs) · [Native effects](./io-model.md#process-effects) · [Launch](../src/process/launch.rs) · [Wakeups](../src/process/wake.rs)

   The bounded native-runner check compares the fields returned by the native
   adapter with the symbolic observations supplied to its launch stub. Opaque
   errors are compared by errno or by the identity of the original boxed
   payload. The command, watched mask and scratch lease each have their own
   observable identity at the boundary. [Kani runner check](../proof/producer_runner.rs)

   Verus can generate linear tokens for a state machine. A token for a live
   child would let a consuming wait retire the authority to use the handle.
   The Linux PID reservation theorem would still supply the relation between
   that handle and the target of a kernel call. The sequential launch stage
   already checks admission with one mutable owner.
   [Verus transition systems](https://verus-lang.github.io/verus/state_machines/high-level-idea.html) · [PID lifetime](./io-model.md#process-effects)

6. **Build response rewrites from completed original argument spans.** A completed group can identify the original words consumed and its optional final-word replacement. A staged child can carry a proof-only witness tying its words to the retained descriptor. Assemble the final argv from those spans once. The current proof repeatedly establishes that editing a later word or registering a later file preserves earlier groups. A related duplication expresses separator-delimited includes in both `Plan::fields` and `paths::field_words`, then proves their flattened visits agree. Give the scanner and callback-order property one definition of a field boundary. Preserve lazy reads per occurrence, stateful grammar callbacks, early break, the borrowed no-edit path, empty fields and exact separators. An eager parse tree would change when reads and callbacks occur. The four modules occupy **1,124 lines**. [Model](../src/response/model.rs) · [Replay](../src/response/replay.rs) · [Paths](../src/response/paths.rs) · [Includes](../src/response/include.rs)

7. **Use one fallible cursor for physical archive headers.** Public header visits, thin-member collection and metadata normalization each read a 60-byte header, decode it, check its extent, and advance to the padded next offset. Prove that step's offset, original bytes, bounds and progress once. Give consumers their distinct stopping rules. A public early break must leave the next header unread. Thin paths need structural validation before callbacks, but a later invalid name can follow earlier callbacks. Normalization must collect its offsets before writing. Derive the full sequence from the cursor only for consumers that require a stable image. This could retire both repeated loops and competing logical descriptions of the same archive. The three modules occupy **1,248 lines**. [Public walk](../src/archive/layout.rs) · [Thin selection](../src/archive/thin.rs) · [Normalization](../src/artifact/metadata.rs)

8. **Describe short-circuiting file protocols by composing their steps.** Publication has a brief executable sequence. Its specification indexes seven events and repeats the fact that each failure is terminal and preserves its error. Reservation, direct editing, bounded opening, and scratch release also specify valid traces. Trial a proof-only sequence of observed operations with success continuations and explicit cleanup on failure. Prove the composition rule once. Keep the ordinary Rust drivers and independent laws such as “rename the checked staged path onto this destination only after sync” and “never unlink a rebound path.” Start with publication and direct editing. Charge the common definitions and the proof relating each real driver to them to the result. The five files occupy **1,003 lines**. A precedent for deriving I/O specifications from a transition model and verifying implementations against them is Igloo. [Publication](../src/output/publication.rs) · [Direct edit](../src/files/direct.rs) · [Reservation](../src/output/reservation.rs) · [Bounded open](../src/files/read_budget.rs) · [Release](../src/scratch/cleanup.rs) · [Igloo methodology](https://infsec.ethz.ch/research/projects/igloo.html)

## Further opportunities

9. **Separate immutable resources from mutable state.** Scratch preparation carries a directory identity, owner, marker name and mutable listing through operations that restate which observations survive each call. Borrow an immutable directory context and have preparation produce a proof-only result for acquisition. For command hooks, describe the descriptor table once as slots containing an open-file description and close-on-exec flag. Derive capture, enable and restoration from the changes each successful flag operation makes. Preserve stop-on-first-enable-error, try-all-restorations, duplicate slots, original errno and the lifetime of captured owners. The scratch protocol spans 540 lines and descriptor inheritance 307. Scratch release overlaps item 8. Verus state-machine transitions can express preservation of untouched fields; the production adapter still needs to supply the corresponding observations. [Scratch preparation](../src/scratch/prepare.rs) · [Descriptor inheritance](../src/files/inheritance.rs) · [Verus state machines](https://verus-lang.github.io/verus/state_machines/components.html)

10. **Use the same success callback for producer outputs.** `Tool::run_then` already supervises a command and calls a continuation on success. Direct editing and publication also have a builder, runner, target and completion adapter in the producer path. Capture the prepared output and editor in a once-only continuation, with a single verified run-and-complete path. Check exact output identity, success-only editing, original errno and the order in which scratch and descriptor owners drop. The producer module and associated adapters span approximately 176 lines. [Public entries and adapters](../src/process.rs) · [Producer](../src/process/producer.rs)

11. **Share pure byte transitions, keeping the language properties independent.** The quoting code has GNU and custom folds. Prefix-map parsing repeats an escape table in the model and parser. The Nix scanner has executable and specification versions of its alphabet. A pure per-byte transition and the pinned sequence library's fold/split lemmas are worth trying before writing another induction over prefixes. Preserve the GNU encoder round trip, the custom callback history, malformed escape rejection, and the existential 32-byte window across block boundaries. Those three modules occupy 639 lines. [Quoting](../src/quoting/words.rs) · [Prefix maps](../src/path_prefix_map/parse.rs) · [Scanner](../src/nix_store/scan.rs) · [Pinned sequence library](https://github.com/verus-lang/verus/blob/f823b28/source/vstd/seq_lib.rs)

12. **Use generated specifications selectively.** The pinned Verus release can derive a specification from a pure executable function using `dual_spec`. In a disposable trial it removed ten lines from the direct-output classifier. Changing a nonregular-file diagnostic to a multiple-links diagnostic then passed all 343 checks. The original independent specification rejected that change. Restoring independent clauses for all four outcomes retained **three lines of savings**, passed verification and caught the wrong error. Use this technique where another law specifies what correctness means. [Classifier](../src/files/direct.rs) · [Pinned Verus guide](https://github.com/verus-lang/verus/blob/f823b28/source/docs/guide/src/exec_to_spec.md)

13. **Shrink the thin-archive adapter at the dependency boundary.** We already hold the raw headers and GNU name table. To use the pinned `object` member parser, we expose a sparse file view with a binary header search. An upstream borrowed-header/name-table API that preserves admission rules and identifies the source range of a name could retire much of this machinery. The needed member parser is private in 0.41. Replacing positioned reads with a full-file allocation changes sparse-file scaling, allocation errors and which bytes are read. The two thin-archive modules and three dedicated proof/fixture files occupy 1,469 lines, including code still needed under an upstream solution. Retiring the public feature would be a separate compatibility decision involving downstream users. [Reader adapter](../src/archive.rs) · [Sparse lookup](../src/archive/index.rs) · [Thin traversal](../src/archive/thin.rs)

## Scale and order of work

The reviewed tree contains 18,532 physical Rust lines under `src/` and `proof/`, including tests, comments and blanks. At `d55df56` those paths contained 3,931 lines and provided fewer behaviors and guarantees. In the reviewed tree, `src/` has 3,308 lines in `verus!` blocks, 1,563 in function and loop specification attributes, and 755 in inline proof blocks and ghost declarations. Another 1,479 lines mix runtime trait signatures and effect contracts. Removing all 167 inline `proof!` blocks in one disposable run left 66 Verus errors. Even deleting all 701 of those physical lines would fall short of 1,000.

Items 5–8 cover **4,485 distinct physical lines**. Saving 1,000 net there requires reducing their combined footprint by 22.3%. Saving 2,000 requires 44.6%. These are break-even calculations. The experiments establish no four-digit net reduction that preserves current APIs and proofs.

Start the correctness work with item 1. For the size question, prototype item 7 first. Its three actual production loops and their independent stopping behaviors give it a concrete comparison. Follow with item 5, where ownership could eliminate an entire translation between representations. For each pilot, count the replacement implementation, specifications, integration glue and new tests. Record separately which independent properties and failure cases still pass, including deliberate changes to padding, callback order or child targeting. Use the measured net result to decide whether to extend the pattern to response files and filesystem effects.

During a pilot, retain the old public specification as a comparison. Prove that the new representation implies its guarantees for arbitrary inputs. Include a successful execution under sufficient resources so an implementation that rejects everything fails. Use Kani where the production dependency or native Rust adapter admits a bounded, independent oracle. A bounded run cannot supply the missing all-input implication. Remove obsolete internal models when the comparison is established and count the final diff across the whole tree.

## Implementation draft

| Items | Change in the draft | Evidence and boundary |
| --- | --- | --- |
| 1 | ELF, archive metadata and whole-file rewrites use one positioned-write relation. | Substituting a different payload error fails verification. Removing the condition protecting bytes outside the failed write breaks both archive and ELF proofs. The Linux adapter supplies the I/O observations. [Shared contract](../src/file_bytes.rs) |
| 2 | The native ELF reader supplies the typed row slice, the string table and a per-row accessor. The planner derives validated callback ranges in table order, including empty matches. The cache and overlap workspace drop before the first payload read. | Reversing callbacks or skipping overlap validation fails verification. The parser and native row accessors remain dependency boundaries. [ELF plan](../src/artifact/elf.rs) |
| 3, 5 | Linux reports each output pipe. The launch driver decides whether to supervise. Waiting, forwarding and cleanup use the spawned child handle and a common type of access record. | Accept-all, reject-all, requiring both pipes, and interchanging process and group targets all fail verification. The existing launch scope owns the child. Kernel delivery, identity and wait outcomes enter through the adapters. [Launch](../src/process/launch.rs) · [Child identity](./io-model.md#process-effects) |
| 4, 6 | Response replay carries the original group kind, shares its field scanner with the callback-order specification, and certifies completed spans against the owners present when each group finished. | A disposable proof implied the former output contract and established equality with the former depth-first trace for arbitrary plans. Changing the wrong argument or dropping a child path failed verification. The runtime retains the in-place and borrowed no-edit paths. [Replay](../src/response/replay.rs) · [Model](../src/response/model.rs) |
| 7 | All three archive walks use a common step for reading and decoding a physical header. Thin selection and metadata normalization derive the physical sequence from the image. | The public walk requires the previous visit to have continued before another read. A native check observes the last read on both break and visitor error. A comparison proof preserved the old offset lists on valid layouts. Thin selection finishes its structural pass before visiting names. Normalization finishes planning before writing. [Cursor](../src/archive/layout.rs) · [Thin selection](../src/archive/thin.rs) · [Normalization](../src/artifact/metadata.rs) |
| 8, 12 | Direct editing, publication and reservation specify successive observations using a proof-only trace cursor. The direct-output classifier has a generated specification and independent clauses for each public outcome. | The three old and new trace predicates were proved equivalent for arbitrary logs, arguments and results in a disposable comparison. [Trace cursor](../proof/trace.rs) · [Direct edit](../src/files/direct.rs) · [Publication](../src/output/publication.rs) |
| 9 | Scratch preparation uses an immutable directory context and a single listing view. The preparation result is proof-only. The descriptor model describes one slot table, including partial passes and repeated slots. | The native listing completion method and a hand-written owner-cloning loop are gone. Capture uses the standard slice extension and keeps its owner-sequence contract. [Scratch](../src/scratch/prepare.rs) · [Descriptors](../src/files/inheritance.rs) |
| 10 | Plain commands, direct edits and publication use the same supervised run-and-complete driver. Preparation passes the actual output to the builder. A successful wait delivers that output and its original callback to completion. | The proof records the prepared command and the scratch owner passed to supervision. Native callbacks perform the actual file edit or publication. [Driver](../src/process/producer.rs) · [Public calls](../src/process.rs) |
| 11 | GNU and custom quoting share a prefix fold. The custom path uses the actual callback with a proof-only history. Prefix-map parsing and Nix scanning use sequence-library folds. | A comparison proof established equivalence to the previous GNU and custom languages for arbitrary input, quote sets and decisions. Discarding a callback decision or an escaped GNU byte failed verification. The encoder round trip, invalid prefix-map escapes and the Nix hash-window law remain independent checks. [Quoting](../src/quoting/words.rs) · [Prefix maps](../src/path_prefix_map/parse.rs) · [Nix scanning](../src/nix_store/scan.rs) |
| 13 | A standalone patch for `object` 0.41 adds a retained-header accessor on an admitted thin archive. | The experiment passed 23 dependency tests and all 74 wrapper library tests on aarch64. With six members and a reader exposing only the first four headers for admission, the new accessor resolved members five and six. Callers supply the header from the claimed offset. The shipping dependency and sparse reader remain active pending upstream availability. [Upstream draft](./drafts/object-0.41-thin-member.patch) |

Across `src/` and `proof/`, this draft reduces physical Rust source from 18,532 to **18,455 lines** (77 fewer, including tests, comments and blanks). The library tree accounts for 17,402 lines and the standalone proof tree for 1,053. This excludes documentation and the 110-line upstream patch. Sharing folds, cursor steps and callback models saves lines. Connecting the public ELF edit to its original typed rows and specifying failure behavior uses much of that saving.

At the end of the first draft, three larger changes remained open. Eliminating the selected-range vector needs a proof and a decision about allocation-error ordering. Extending the shared filesystem trace to bounded reads and best-effort scratch cleanup needs the corresponding resource and cleanup contracts. Removing the shipping sparse-header lookup depends on an available retained-header API from `object`.

## Second implementation pass

At the end of the second pass the wrapper contained 17,046 physical Rust lines in `src/` and 1,012 in `proof/`. That totals **18,058**, down 397 from the first draft and 474 from the 18,532-line starting tree. Counts include tests, annotations, comments and blanks. The wrapper builds against the pinned registry copy of `object` 0.41.

- The proof root marks every imported production module for verification. This removes 60 individual type annotations and checks ordinary helper bodies by default. In a disposable comparison, an unannotated function that indexed the first byte of an arbitrary slice passed the old import with zero functions checked. The module-level import rejected its missing bounds check. [Module registration](../proof/lib.rs)
- Positioned slicing proves its original file coordinates once. Archive lookup uses that guarantee at the point it finds a covering header. A disposable Verus comparison proved equal acceptance and returned bytes for the old and new sparse readers on every ordered snapshot consistent with a file image. The shipping reader retains logarithmic lookup. [Positioned slices](../src/file_bytes.rs) · [Sparse reader](../src/archive/index.rs)
- ELF editing derives the logical layout and first validation error from the original typed rows. Removing the intermediate plan leaves the callback-order and overlap checks intact and preserves fallible allocation order. Reversed traversal, skipped overlap checking, a wrong compression diagnostic and ignoring the requested section name each failed verification. [ELF validation](../src/artifact/elf.rs) · [Edit driver](../src/artifact/sections.rs)
- Response loading verifies resolution, reading, decoding, preparation and error reporting in one function. Completed path lists use the same edit type as their fields. Comparison proofs covered the former resolution and rendering rules, including errors and callback order. [Load](../src/response/load.rs) · [Path edits](../src/response/paths.rs)
- Hash scanning and blanking share one verified iterator search, prefix mapping searches backward for the last match, and stable identifiers use ordinary loops. A comparison proved the old greedy output bytes and change flag, prefix precedence, observed read bytes and FNV result for arbitrary inputs. [Hash scanning](../src/nix_store/lexical.rs) · [Prefix mapping](../src/path_prefix_map/remap.rs) · [Stable identifiers](../src/scratch/stable_id.rs)

### Retained-header dependency experiment

The [wrapper patch](./drafts/tool-wrapper-retained-header.patch) uses the [proposed object 0.41 accessor](./drafts/object-0.41-thin-member.patch). Archive admission can read the first four physical headers and the name table. When the visitor reaches an ordinary member, it passes that member's own header bytes and offset to the accessor. The wrapper still needs the name-origin, callback-order, and file-extent guarantees. Compared with the second-pass shipping tree this added **11 physical lines** across five Rust files, including the proofs and fixtures. Both patches stay separate from the shipping dependency.

On 2026-12-04 the published stable crate was still 0.41.0. The archive reader
at upstream commit `8df6481c` had the same SHA-256 as the pinned reader.
Its public `member` method still takes an archive offset. Using the retained
header directly requires the proposed accessor or another upstream change.
[Upstream archive reader](https://github.com/gimli-rs/object/blob/8df6481c23538564f0880282c75e7f82af7d855d/src/read/archive.rs)

The public regression exercises two symbol tables, a name table, duplicates and ordinary members beyond the fourth header. Limiting admission to three headers or reverting to lookup by offset made the regression fail. In the aarch64 trial, both wrappers issued one magic read plus one read per inline member and delivered the same number of callbacks. At 65,536 distinct inline members the median in-memory traversal fell from 7.021 to 5.040 ms (21 warm samples, pinned to CPU 16 on a 20-core host, load 4.84). Both builds used the same patched dependency. This measures parsing and lookup on this input family. Filesystem throughput was outside the trial.

On aarch64 the wrapper with both patches passed 329 Verus items, 75 library tests, seven dependency-linked Kani harnesses, and the standalone sparse-offset Kani harness. A separate proof established equal callbacks and failure prefixes when the two dependency interfaces return the same candidates for the retained header bytes and offsets. Substituting fabricated bytes at the correct offset failed verification.

To reproduce, use disposable copies of this tree and the published `object` 0.41.0 source. From the wrapper copy, with `object_src` set to the dependency copy's absolute path, run the following. Cargo updates the disposable wrapper lockfile for the local path override.

```sh
git -C "$object_src" apply "$PWD/docs/drafts/object-0.41-thin-member.patch"
git apply docs/drafts/tool-wrapper-retained-header.patch
cargo test --all-features --config "patch.crates-io.object.path=\"$object_src\""
```


## Third implementation pass

The tree went from **18,058 to 17,467 physical Rust lines**, a reduction of 591 this pass and 1,065 from the initial 18,532. There are 16,456 lines in `src/` and 1,011 in `proof/`. Both counts include comments and blanks. Most Verus annotations live next to their production Rust. Of the 591 lines removed, 511 came from implementation and proof combined and 80 from native tests, net of the expanded archive regression. Blank lines fell by 27 and lines beginning with a line comment after indentation fell by four. Explicit contract attributes fell from 217 to 200, inline proof blocks from 156 to 151, and effect-trait declarations from 57 to 55.

| Area | Net lines removed | What changed and how it was checked |
| --- | ---: | --- |
| Command construction and launcher arguments | 157 | Standard iterators replaced two effect traits and three private wrappers. Startup and native resolution share the parsed launcher arguments. Comparison proofs recovered the previous byte partition, interrupted-probe history and exact command settings. A real launcher preserved custom argv[0], empty and non-UTF-8 words, duplicates and status 73. Allocation counts and requested bytes matched at three points for six workloads from 0 to 1,024 words. [Command construction](../src/process/command_words.rs) · [Invocation](../src/process/invocation.rs) |
| Archive traversal and normalization | 94 | The normalizer writes directly from the fully validated offsets. The public regression now checks that a malformed tail prevents every write and that a later partial write preserves the earlier edit. Comparison proofs established the same header language, physical traversal and success/error write contracts. Shifting the write by one byte failed both Verus and the regression. This row includes 19 added test lines. [Traversal](../src/archive/layout.rs) · [Normalization](../src/artifact/metadata.rs) |
| Child supervision, restoration and composition | 74 | The launch decision directly selects the forwarding target. Wait decoding uses the actual Linux PID and the recorded reap supplies the terminal status. A shared-group continue requires a poll after receipt and before forwarding. Seven deliberate changes failed verification, including polling the wrong child, skipping the continue repoll and reversing restore-error precedence. This row includes four removed test lines. [Supervision](../src/process/supervision.rs) · [Restoration](../src/process/signals.rs) |
| Bounded reads and scratch cleanup | 59 | The read consumes its remaining budget only after a successful length check. Removing the intermediate budget object preserves the first error, exact read cap and descriptor closure. Four arbitrary-input comparison theorems covered open, read, budget and cleanup. Reading without the extra byte, charging a mismatch and removing a rebound pathname each failed verification. [Bounded read](../src/files/read_budget.rs) · [Cleanup](../src/scratch/cleanup.rs) |
| Shared byte operations, thin names and public header views | 112 | Archive and response parsing share a verified first-delimiter search. Inline archive names are checked against the bytes and terminator at their physical origin using the length supplied by `object`. Verified header traversal passes the original bytes and decoded member together to its visitor adapter. Staged encoding uses `Iterator::all`. Disposable proofs compared the old and new first-equals position, field iterator results, and accepted name bytes for arbitrary inputs. [Byte search](../src/bytes.rs) · [Origin check](../src/archive/index.rs) · [Field iterator](../src/response/bounds.rs) |
| ELF and response test fixtures | 95 | The same 35 tests exercise both sets of fixtures. Instrumentation compared the ELF edit inputs and response event streams, including callback arguments, reads and early stops. A one-byte ELF offset error and reporting a visitor break as continue failed the same five tests before and after. [Artifact tests](../src/tests.rs) · [Response tests](../src/response/tests.rs) |

### Measured alternatives

**Dropping the ELF selected-range vector** saved 65,536 peak allocator-requested bytes for 4,096 matching empty sections and 64 bytes for one match among 4,096 rows. The alternate implementation and proof added 17 lines. Under the same injected allocation failure, the current implementation returned an allocation error before encountering a later compressed match. The alternative reached the compression error. On a valid two-match input the current implementation called no editor, while the alternative called it twice. Both passed the old contract and the nine ELF tests. The shipping implementation keeps the current error and callback behavior. The third-pass contract permitted both outcomes under resource pressure. The fourth pass specifies reservation order. [Planner](../src/artifact/elf.rs) · [Edit contract](../src/artifact/sections.rs)

**Using native Verus syntax throughout** was tried on the entire scratch-preparation driver, including its effect trait and loop. The existing module has 239 lines. The port used 230 before formatting and 333 after `verusfmt` 0.7.4. Direct Verus and Cargo-Verus verified the same five items, and inverting the marker guard failed verification. Stable Cargo built the native effect adapter and Cargo Kani verified both symbolic marker states. Adding pinned `vstd` introduced 15 additional packages to the pilot. A repository-wide conversion would also require changing how standalone Kani links such modules. The pilot gives no measured line saving under standard Verus formatting. [Scratch driver](../src/scratch/prepare.rs) · [Pinned Cargo-Verus guide](https://github.com/verus-lang/verus/blob/f823b28/source/docs/guide/src/cargo_verus.md) · [Verusfmt](https://github.com/verus-lang/verusfmt) · [Kani invocation modes](https://model-checking.github.io/kani/usage.html)

**Giving launch success a typed projection** removed six lines from the composition proof and added fourteen to the launch model. A temporary theorem proved equal interpretation for every launch trace, including malformed ones. Substituting the spawned PID for the observed target or dropping the exact returned status failed the comparison. The existing theorem verifies after deleting four redundant lines from its proof body, which puts the projection 12 lines above the retained implementation. [Launch history](../src/process/launch.rs) · [Composition theorem](../proof/lib.rs)

### Remaining opportunities

- Removing each thin member's binary search still requires a retained-header interface from `object`. The companion patch was refreshed against this pass and still adds 11 wrapper lines. The refreshed pair passed 303 Verus checks, 75 native tests, seven dependency-linked Kani harnesses and the standalone sparse-offset harness on aarch64. Its measured benefit is faster traversal. The shipping wrapper continues to use registry `object` 0.41.0. [Dependency experiment](#retained-header-dependency-experiment)
- The thin-archive path visitor has 894 physical lines in its two private implementation modules and 298 more in three dedicated proof and fixture files. Consumer inspection resolved the earlier question about removing it. Tujob uses `visit_thin_paths` to discover inputs in GNU thin archives (`rust/core/src/entries.rs` at tujob revision `438f779a`). Retain that behavior. The retained-header experiment above preserves it. [Public API](../src/archive.rs) · [Selection](../src/archive/thin.rs) · [Sparse reader and name origins](../src/archive/index.rs)

## Fourth implementation pass

The tree went from **17,467 to 17,324 physical Rust lines**. The 16,246 lines in `src/` include production code, inline proofs and native tests. The 1,078 lines in `proof/` include the expanded Kani harnesses. This pass removed 210 lines in the first tree and added 67 in the second, for a net reduction of 143 and a cumulative reduction of 1,208 from 18,532. All six checks passed on aarch64 and x86_64 Linux. [Verification status and boundaries](./verification.md)

| Change | Net physical lines | Evidence |
| --- | ---: | --- |
| Response certificates | −57 | One inductive property describes the output prefix and descriptor owners observed by each completed group. The same maximal nonempty field defines the next boundary and the order of child callbacks. Disposable proofs established equivalence with the previous certificates, change predicate and field order. Replacing the first word of a group or using the field end as its occurrence identity failed verification. [Model](../src/response/model.rs) · [Traversal](../src/response/paths.rs) |
| Thin archive selection, index and witness | −60 | The loop carries the initial probe length. Each visit proves the new slice's origin when it is returned. Five mutations failed both sets of proofs, including reversing the binary search and accepting a GNU reference before the name table. The retained-header companion still applies and verifies against this tree. [Collector](../src/archive/thin.rs) · [Sparse reader](../src/archive/index.rs) |
| Decimal, file windows and byte grammars | −56 | The decimal parser shares one induction for appending a digit. The scanner and blanker use the same base32 window property, with the sequence library's subrange-composition lemma transferring it to the original image. A standard iterator replaces the pathname-tail adapter. Comparison proofs covered the previous arithmetic and byte rules and the actual lazy mapped iterator. Wrapping multiplication, rejecting the last byte at exact EOF, reversing the parent-component decision, carrying a hash across a separator, and a wrong escaped byte all failed. [Decimal](../src/decimal.rs) · [Hash windows](../src/nix_store/scan.rs) · [Path traversal](../src/nix_store/lexical.rs) |
| Descriptor state, direct edits and publication | −28 | The descriptor table is one map over the original domain. A fold records the first errno across partial updates and best-effort restoration. The hook methods expose the exact table and error on failure. Generated publication classifier specs retain independent acceptance and error laws. Skipping restoration, returning the last errno, and reversing rename operands failed. [Descriptor pass](../src/files/inheritance.rs) · [Publication](../src/output/publication.rs) |
| Quoting policies | −23 | A Rust function with explicit mutable callback state replaces the two policy traits and four policy implementations. The loop proves that each escape decision extends the actual call history. The GNU caller specializes the same loop to its fixed byte rule. The previous public observation and the revised one were proved equivalent for arbitrary inputs. Ignoring a callback or rejecting carriage return in place of newline failed verification. [Driver](../src/quoting/words.rs) · [Public contracts](../src/quoting.rs) |
| ELF validation and edit ordering | −2 | Sequence-library operations replace three recursive definitions. Four mutations that passed the previous proof failed the new one, including reserving a row before returning its name error and omitting the reservation for selected ranges. With the same typed input and reservation outcomes, the driver must now return the specified first error. [Planner](../src/artifact/elf.rs) · [Public edit](../src/artifact/sections.rs) |
| Kani lifecycle and descriptor harnesses | −13 | A symbolic position and an independent length check verify the complete event sequence. The harnesses check real owner destruction, the exact wait word, and ordered restoration with independent failures at both slots. Seven mutations failed. The CI gate requires witnesses for the lifecycle and hook cases. [Harnesses](../proof/kani.rs) · [Gate](../nix/proof.nix) |
| Kani ELF row and cache boundaries | +96 | Kani now compares the production row adapter with wire bytes and exercises the production cache with symbolic offsets and OS errors. Exact addresses distinguish equal byte sequences at different offsets. Adding the checks and extracting the cache's read callback accounts for the increase. [Native adapter](../src/artifact/object_elf.rs) · [Harnesses](../proof/object_elf.rs) |

### Verifying a stateful Rust callback

Rust permits a closure to change its captured state on each call. The public quoting contract therefore records the argument, the decision, and the connection between successive callback states. The shared parser takes a decision function with an explicit mutable state argument. The custom adapter proves that every step corresponds to a real invocation of the caller's closure. The GNU adapter establishes the fixed escape rule. This uses Verus's one-way guarantees for function calls and preserves the independent GNU round-trip theorem. [Parser](../src/quoting/words.rs) · [Pinned Verus function-signature reference](https://github.com/verus-lang/verus/blob/f823b28/source/docs/guide/src/reference-signature-fnonce.md)

### When to use a verified Kani stub

A private trial checked the wait decoder against the Unix status oracle with `proof_for_contract`, then used `stub_verified` for the lifecycle harness. All 12 lifecycle covers had witnesses. On the aarch64 trial the decoder and stubbed consumer took 3.39 and 4.74 seconds respectively, versus 4.20 seconds for the inlined consumer. These are single-machine verifier times. The contract version added a separate oracle, two derives and two experimental switches. The maintained harness runs the actual decoder. This trial supports using a verified stub when multiple expensive consumers can reuse it. [Pinned Kani contract guide](https://github.com/model-checking/kani/blob/kani-0.68.0/docs/src/reference/experimental/contracts.md)

For the public ELF path, smaller, production-linked checks completed where the all-in-one harness timed out. Verus verifies the edit driver for arbitrary table lengths and resource budgets. Kani checks the actual wire-to-row and offset-to-borrow conversions on the documented symbolic families. File contents, allocator behavior and Linux syscall outcomes are still supplied at their respective boundaries. [Verification details](./verification.md#choice-of-verifier)

### Generating a checked byte-range function

With the pinned Verus, `exec_spec_verified!` generated and compiled a byte-range function from a guarded fixed-width rule. A second obligation established the independent law over mathematical integers for every input, including addition overflow. The trial used 23 physical lines including its imports and verification wrapper. The shipping helper and its contract use 12 lines and compile with ordinary Cargo. Generating the helper in the shipping build would require bringing the Verus macros into that build. Linux I/O and the pinned reader would still require effect contracts. [Generated functions](https://verus-lang.github.io/verus/guide/exec_spec.html) · [Shipping helper](../src/file_bytes.rs)

## Fifth pass on I/O histories

This pass measured physical lines against the 17,324 Rust lines present at the start of the event audit. The linked audit records the properties, counterexamples and dependency boundaries behind the changes. [Event audit](./event-audit.md)

| Area | Change in Rust lines | Result |
| --- | ---: | --- |
| Supervision, launch, entry and producer | −43 | Stop matching now uses the actual signal receipt and wait observation. The guard can be disarmed only after attempts to restore the saved state. A single optional producer observation records the supervised command, scratch owner and outcome. |
| Prefix maps | −31 | A field scanner copies literal spans and rejects malformed escapes as soon as it sees them. It accepts the same inputs and returns the same ordered rules as the original byte automaton. |
| Scratch and descriptor inheritance | −18 | Initial and final contents reconstruct removed directory snapshots. A standard borrowed iterator and `Result::and` retain the first descriptor error. |
| Response and quoting | −6 | The proof specifies the complete escaped byte string, including its newline, and ties the retained file to those bytes. The loader still checks which path qualifies each error. |
| ELF payload | −7 | The callback history and current operation determine the physical write history and identify a failed read's range. |
| Thin archives | +38 | Simplified name validation, proved header-read ordering and propagation of reader errors, and added a fixture for the fourth header needed by the pinned parser. The fixture accounts for 29 lines. |
| Dedicated Kani proof | +49 | Runs the public exit-status adapter with symbolic wait words and independently checks its ABI operands and return value. The linked C model adds a further 72 lines. |

Together, Rust under `src/` fell from 16,246 to 16,179 lines. Dedicated Rust under `proof/` grew from 1,078 to 1,127. That is a reduction of 18 Rust lines, or **an increase of 54 lines when the C model is included**. These counts include annotations, comments, blank lines and in-module tests. They exclude Nix and documentation. The measured benefits of this pass are the newly distinguished behaviors and the removal of redundant histories. [Kani model](../proof/exit_status.c) · [Verus properties](./verification.md)


We timed the prefix-map alternatives in an optimized Rust 1.99.1 build on aarch64, pinned to logical CPU 18. Each input ran in batches, alternating implementation order. The table reports the lower median of eight measured batches after a warm-up. The one-minute system loads were 2.42 for the first comparison and 1.57 for the second on a 20-core allocation. These are single-machine parser timings.

| Input | Original byte automaton | Split then decode | Final span scanner |
| --- | ---: | ---: | ---: |
| One ordinary rule | 78–81 ns | 86 ns | 34 ns |
| 128 ordinary rules | 12.0–12.1 µs | 10.9 µs | 5.3 µs |
| One 32 KiB rule | 17.7 µs | 30.4 µs | 8.8 µs |
| 64 escape-heavy rules | 2.58–2.61 µs | 3.39 µs | 2.93 µs |
| Invalid escape at the start of 32 KiB | 2 ns | 8.43 µs | 3 ns |

The original decoder was faster on the escape-heavy input. Copying literal spans benefited ordinary inputs, and validating escapes on encounter recovered prompt rejection of malformed input. The timing run used the same executable logic as the formatted final scanner. [Parser](../src/path_prefix_map/parse.rs)

## Native effects and the two consumers

The command API now exposes the original launch error through
`Tool::run_command`. The CLI maps a reported launch failure directly to 127.
Eliminating the synthetic wait word and the globally inheritable input path
removed 71 physical lines across the completion, entry, staging and input
drivers. The staging proof also identifies the actual newly filled file or
its duplicate when a path is returned. [Completion](../src/process/completion.rs)
[Staging](../src/files/staged.rs)

| Counted files | Before this pass | After |
| --- | ---: | ---: |
| Rust under `src/`, including annotations and in-module tests | 16,179 | 16,323 |
| Rust under `proof/` | 1,127 | 1,358 |
| C ABI models under `proof/` | 72 | 133 |
| Rust and Python under `nix/tests/` | 1,029 | 1,206 |

This pass grew the measured tree by 613 lines, including comments and blanks.
The increase pays for concrete ABI and ownership checks and for enforcing
the artifact's constructor and failure semantics. The top-level Rust test
file alone grew by 79 lines. Examples, Nix expressions and documentation are
outside these counts. [Checks and mutations](./event-audit.md#native-adapter-checks-and-consumer-behavior)

The CUDA operand probe now propagates a launch error before reading a vendor
diagnostic. The Nixpkgs CUDA 13.5 wrapper fixture passed on aarch64 against
the modified library. Tujob already handles both outcomes of its detailed
process call. All 33 targets in its eight-crate workspace type-checked in
release mode for aarch64 and x86-64 musl. The local overrides exercise the
unpublished library. Those runs preceded the consumer pin migration.


### Consumer verification after the native effect changes

| Consumer | Evidence and scope |
| --- | --- |
| tujob | A downstream executable compares the accepted response words with the pinned Nixpkgs GNU C implementation. The native cases cover repeated inputs, nesting through the configured depth, and an actual GNU `ar crT` nested member. The library additionally proves correspondence for successful individual splits of arbitrary length. Recursive filesystem access still has its own assumptions. [GNU theorem](../proof/tujob_gnu.rs) |
| Nixpkgs CUDA wrappers | The option-file dialect supplies four separators, preserving unquoted VT and FF. The nvcc environment dialect preserves literal quote and backslash bytes. The packaged ptxas wrapper was checked against CUDA 13.3, 13.4 and 13.5. On 13.5 it agreed on 253 individual filename-byte substitutions. An nvcc quoted-output regression checks that the actual produced PTX is edited. These are version-specific vendor observations. [Option grammar](../src/quoting.rs) · [Behavior changes](./event-audit.md#native-adapter-checks-and-consumer-behavior) |

Reproducing the downstream builds requires the consuming checkout, its
recorded library revision, and the matching Cargo or Nix source hash.
The library's own flake checks run independently of both consumer trees.

### Cost of the native conformance work

The starting point is the working tree immediately before the signal, producer,
consumer and dependency changes in this pass. Counts are physical lines and
include comments, blank lines and in-module tests. They exclude documentation,
Nix expressions, examples and downstream code.

| Files | Before | Current |
| --- | ---: | ---: |
| Library and binary Rust under `src/`, including annotations | 16,323 | 16,711 |
| Dedicated Rust contracts, harnesses and oracles under `proof/` | 1,358 | 2,043 |
| Linked C ABI models under `proof/` | 133 | 253 |
| Native Rust and Python fixtures under `nix/tests/` | 1,206 | 1,445 |
| Native shell fixtures under `nix/tests/` | 114 | 158 |
| Shipping installer shell hook | 27 | 28 |

The largest production change connects the producer completion to the original
output and editor. The new test and proof code supplies independent observations
at boundaries that previously relied on contracts alone. The pass increased
the line count. The retained-header change still requires a dependency change
before it can remove the wrapper's redundant header storage.
[Producer composition](../proof/lib.rs) · [Dependency experiment](#retained-header-dependency-experiment)


The follow-up against `faaa79af` adds 205 physical Rust lines under `src/`,
including the native regressions and annotations, and 830 lines under `proof/`
including the C ABI oracle. It eliminates the installer's two-move rollback
protocol and reduces its shell fixture. Most added lines express independent
observations of the real Rust, libc, object reader and vendor behavior.
[Proof inventory](./verification.md#work-status-and-next-steps)

### Pinned ELF reader and parser generation

The ELF refinement adds 330 physical Rust lines under `src/`, including
annotations and the cache test, and 719 under `proof/`. The runtime still
gets its ELF interpretation from `object`. The proof instantiates its pinned
table and row bodies over a model of positioned borrowing, so their
interpretation can be compared with independent file-coordinate laws. The
Linux fixture checks the real read prefix and error priority through the
public editor. [Verification inventory](./verification.md#work-status-and-next-steps)

Vest derives a Verus-verified executable parser and serializer from a format
description. Its generated code carries the parser's correctness proof.
For this editor, an ELF description could express the wire layout concisely.
The proof would still need to show that the library's pinned `object` calls
read the same file windows, including extended numbering and failed reads.
The same dependency-refinement obligation applies to a second parser used
as a specification. [Vest paper](https://www.usenix.org/conference/usenixsecurity25/presentation/cai-yi)

The cache proof uses one tracked owner and an immutable prefix of filled
slots. A permitted miss consumes one previously unused interval. This
gives a generic capacity proof and ties returned slices to the blocks that
already contain them. The pinned reader supplies the finite request set.
The shared read function now connects each byte-reader reply to that
retained prefix. The native storage calls supply the `OnceCell` identity
and append contract.
[Cache history](../proof/elf_metadata_cache.rs) · [Wire admission](../proof/elf_wire_admission.rs)

Verus models ordinary references by value. Its `raw_ptr::SharedReference`
can carry allocation provenance, and its permissioned cells model
interior mutation. A proof of the locked casts could use those
permissions only at the storage and cast boundary. Replacing the
shipping `OnceCell` with a permissioned representation would also
require proving the drop of each retained vector and accounting for
the borrow conversions back to `object`'s Rust references.
[Verus reference model](https://verus-lang.github.io/verus/guide/reference-types) · [Pointer permissions](https://verus-lang.github.io/verus/verusdoc/vstd/raw_ptr/index.html) · [Cell permissions and destruction](https://verus-lang.github.io/verus/verusdoc/vstd/cell/pcell/struct.PCell.html)

A 124-line trial translated the pinned `OnceCell` get and initialization
paths to `PCell`. It proved that the vacant path retains the input value
and that the warm path leaves the stored value in place. With Verus's
ordinary slice model, equal bytes imply equal reference values even when
the Rust allocations differ. The maintained Kani step checks the actual
allocation at each of the five possible fill positions, including overlapping
blocks with identical bytes. Verus covers the cache policy for arbitrary
sequences through the slot contract. The shipping code keeps the standard
cell. [Native storage](../src/artifact/metadata_cache.rs) · [Native check](../proof/object_elf.rs) · [Cache history](../proof/elf_metadata_cache.rs)

Against `22bdb1eb`, the admission and cache changes add a net 180 Rust
lines under `src/`, including erased annotations, and 763 under `proof/`.
Most of the additions describe the permitted read windows, the cache state
across requests and the provenance of the first error. A shared admission
driver replaces the separate version check and table-only proof entry
point. Runtime ELF parsing still comes from `object`.

With the pinned Kani 0.68.0, a function contract proved the pointer and
length of a suffix of a four-byte array. Replacing the call by its verified
contract failed to compile because `&[u8]` lacks `kani::Arbitrary`. The same
experiment succeeded with the scalar `Option<u64>` range-end contract over
symbolic coordinates. This supports using verified stubs for scalar
decisions and checking the actual borrowed result at the slice boundary.
[Kani function contracts](https://model-checking.github.io/kani/crates/doc/kani/contracts/index.html)

The largest ELF Kani fixture now constrains the bytes that admit its
symbolic image and leaves unrelated bytes arbitrary. Its earlier initialization
wrote individual fields into a symbolic-length vector. That run was still
building the model after 24 minutes and 63 GiB of resident memory. The revised
harness checked the same count range and reached the required witness with
both counts at `u32::MAX` and the last entry as the name table. It verified in
114 seconds with 1.4 GiB peak resident memory. These local aarch64 observations
used logical cores 15 and 18 respectively. The one-minute system load during
the comparison was 1.1–2.2. [Symbolic image harness](../proof/object_elf.rs)

## Launch, cleanup and the native runner

Against `3565f9a`, this pass removes 107 physical Rust lines, including
comments, annotations and blanks. Production files with inline contracts
account for 85 lines, standalone proofs and harnesses for 12, and native
fixtures for 10.

The launch stage certifies earlier admitted effects. Cleanup supplies one
observation from which the public result and the addressed child accesses
follow. The application consumes the same report and wait word as the
launch driver. The Kani experiment that generated a whole symbolic report
through a generic error mapping reached all 13 cases on both architectures.
AArch64 also reported five allocator violations in the harness. The shipped
check continues to construct its launch observations field by field, using
the same report type as the public handoff.
[Launch law](./design.md#deriving-process-completion) · [Cleanup](../src/process/reap.rs) · [Native runner](../proof/producer_runner.rs)

Verus rejected removing the child hook, releasing the guard before restoring
signals, inverting output-pipe admission and skipping the final wait after
`ESRCH`. The Linux fixtures exercise actual signal and wait effects on both
supported architectures. [Verification inventory](./verification.md#process-lifecycle)

## One owner for supervision and cleanup

Against `70c8fbe`, the owning session removes 170 physical Rust lines.
Proof-only files shrink by 87 lines, including 58 in the PID lifetime proof.
Production files with inline contracts shrink by 84. The adapted Linux
unit fixture adds one line.
The session owns the native child handle, so the poll, wait, and send
interfaces take their process identity from the same value. The current
phase admits the next operation and supplies the terminal observation.
The receipt carries whether a nonterminal poll followed it. This replaces
the proof over positions in the supervision log and removes the extra
cleanup-to-access translation. [Session](../src/process/supervision.rs) · [Reservation law](./io-model.md#process-effects)

Verus rejected polling after reaping, reversing the forwarding target,
skipping the shared-group continue repoll, signaling before the cleanup
probe, and admitting implicit output pipes. The Linux tests exercise real
waits and signals. Kani checks the actual signal receipt and the native
runner handoff at their modeled boundaries. [Verification inventory](./verification.md#process-lifecycle)

## Deriving effect drivers and their reports

Compared with `8cc4c0e`, the Rust source under `src/` shrank from
19,113 to 18,894 lines. The standalone Rust proofs and Kani harnesses
grew from 6,652 to 6,667 lines. The Rust and Python process fixtures
grew by 13 lines. These are physical source lines, including tests,
annotations, comments and blanks.

- Publication and direct editing share a generator that interprets each
  domain protocol as a live driver or a relation on observed prefixes.
  A disposable Verus comparison proved the previous and derived
  publication relations equivalent on arbitrary normalized traces. It
  proved both directions for direct editing with the new explicit release
  event inserted or elided. Independent theorems constrain the evidence
  and position of every edit, unlink and rename. They require successful
  observations to advance the protocol. A native syscall trace ties
  release of the edited descriptor to the order of the cleanup lookup.
  The fixture fails when the native adapter omits the close.
  The generator and new independent obligations consume the savings
  in this slice. [Protocols](../src/proof_macros.rs) · [Caller laws](../proof/lib.rs)
- The process report carries one of setup failure, launch failure,
  supervision failure with cleanup and job-control evidence, or the
  complete reaped wait word. Caller signal restoration is independent.
  The live path derives the result directly from the owned child session.
  The Kani signal harness exercises the native receipt against the C ABI
  model, while Verus verifies the shared classification and supervision
  policy. Both controlled consumers match the four outcomes.
  [Process law](./design.md#deriving-process-completion) · [Receipt harness](../proof/sigwaitinfo.rs)
- The response transformation moves a completed frame to staging when
  callbacks select changes. The original spans provide the field partition,
  splice positions, and owner evidence. The recursive proof now requires a
  changed frame to reject relocation after observing a rejected relative rebase.
  Returning an owned optional frame through each recursive call exhausted
  the model checker's memory on the native owner harness. Borrowing the same
  frame through the walk and moving it only at staging kept the field law and
  let the unchanged validation harness finish in 72 seconds on aarch64.
  [Replay](../src/response/replay.rs) · [Response law](./design.md#response-file-reuse)
- Scratch preparation and release use one law for the remainder after a
  recursive removal error. Preparation acts on the selected entry and
  release derives authority from the actual lock and identity observations.
  The archive reader derives the full layout and the early-break prefix
  from one physical trajectory. Its write plan records final field offsets.
  [Scratch law](./io-model.md#scratch-directory-contents) · [Archive cursor](../src/archive/layout.rs)
- ELF admission derives the driver and its ordered request relation from
  one sequence of decisions. The reader proof uses the original typed
  borrow and the backing file range. A trial unifying isolation scratch
  and selected targets in one vector added 132 lines after formatting,
  added a full sort to recover callback order, and retained all rows through
  the edit phase. A lazy second pass through borrowed names would also
  need to account for callbacks that edit the section-name table itself.
  The maintained plan keeps its selected ranges independent of mutable
  metadata during editing. [Table driver](../src/artifact/table_driver.rs)
  · [Native pointer harness](../proof/object_elf.rs)

### Current simplification target

The effect-driver pass removed 115 lines from direct editing and publication.
The shared macros added 92 lines and shared file identity added 33. The
composition proof still describes several guarantees by numeric event position.
The measured 15-line increase in standalone proofs and harnesses excludes
annotations embedded in the implementation. The combined proof footprint and
the four-digit reduction target remain open.
[Macros](../src/proof_macros.rs) · [Composition](../proof/lib.rs)

The launch slice now carries one admission from native spawn through
supervision, cleanup and release. Pipe presence comes from the owned child
handle. These observations determine
which effects the initial phase permits. The public report uses the original
admission and the final outcome. The separate terminal snapshot and the
standalone theorem over hypothetical PID snapshots are gone. The session
contracts preserve the original handle identity through each access.
Linux reservation and group membership enter at the system call boundary.

Compared with `f57a96c`, the four Rust files that mix executable code
with contracts grew by 8 physical lines in total. The standalone PID
proof and composition changes removed 62 proof lines. This leaves the
implementation and proof 54 lines shorter. The existing Rust and Python
fixtures grew by 26 lines to check the actual adapter, for a 28-line
reduction including those fixtures. The follow-up for Rust's error
channel and pre-exec exit added 21 fixture lines, for 7 fewer lines in the
combined source, proof and fixtures across both changes.

The ELF wire proof now uses the caller's five error categories directly.
It retains the original positioned-read failure and derives admission and
editing in one proof. This removes 46 standalone proof lines. Together with
the launch changes, the implementation and proofs are 100 lines shorter.
Across the same changes including native fixtures, the reduction is 53 lines.
[Table refinement](../proof/elf_wire_tables.rs) · [Admission and edit](../proof/elf_wire_admission.rs)

The thin-archive projection remains in the verification inventory.
The candidate law selects the first physical occurrence of each raw name
and requires one preceding name table for references. A disposable draft
used it to replace the recursive projection. The same focused Verus run
passed on both versions, and omitting a leading `object` probe header broke
the draft's retention invariant. It grew from 616 to 668 Rust lines with
identical executable code. Most of the increase proved that the filtered
header sequence, name set and table-order condition survive an append.
The published collector retains the recursive projection.

The public header walk now has one trace of the actual read
attempts and visitor replies. The trace captures errors and changing reader
replies. For stable images, the layout law recurses directly over the byte
image. A disposable Verus proof checked equality with the previous model
for every image and starting offset. The stronger cursor law and the simpler
image law together add 20 physical lines, plus 13 in the native fixture.
[Cursor](../src/archive/layout.rs)

### Larger reductions

The published tujob and CUDA wrapper revisions use supervision, and CUDA
uses direct editing. Both dependency graphs leave the `publish` feature
disabled. Staged publication accounts for about 1,240 physical lines,
including its proof, tests and example. Retiring it would remove the
application's distinct atomic-installation and durability semantics.
[Tujob `58654c23`](https://github.com/ConnorBaker/nix-tujob/tree/58654c23)
· [CUDA wrappers `932b5407`](https://github.com/ConnorBaker/nixpkgs/tree/932b5407/pkgs/development/cuda-modules/wrapper)
· [Publication law](./design.md#deriving-staged-publication)

Sharing more of direct editing and staged publication has a much smaller
footprint. Gate calls, related postconditions and outcome tags account for
86 lines before any replacement. The gate, metadata and effect declarations
are already shared. Direct edit needs a live handle and a matching pathname
identity before unlink.
Staged publication needs file sync, rename onto the approved destination
and directory sync. The estimated saving from the remaining common
clauses is 10–40 lines. [Direct edit](../src/files/direct.rs)
· [Staged publication](../src/output/publication.rs)

Two other scope reductions are possible. The Clang configuration example
uses the file-relative response policy and grammar hooks. The two consumers
use working-directory resolution. Removing the file-relative capability
would remove 324 example and fixture lines and an estimated 80–140 library
and proof lines. Removing the unused known-hash parsing and exact blanking
API would remove an estimated 90–110 library and proof lines and 38 test
lines. The broad Nix store hash scanner is in use. [Response policy](../src/response.rs)
· [Clang example](../examples/rewrite-clang-config.rs) · [Hash API](../src/nix_store.rs)
[Launch model](../src/process/launch.rs) · [Native handoff](../src/process.rs)
· [Open proof obligations](./verification.md#open-work-by-owner)

### Measured changes after `5039221`

| Physical lines | Before | After | Change |
| --- | ---: | ---: | ---: |
| Rust under `src/`, including inline annotations and tests | 18,874 | 18,728 | −146 |
| Rust under `proof/`, including Kani harnesses | 6,620 | 6,680 | +60 |
| Combined Rust | 25,494 | 25,408 | −86 |
| Native Rust, Python and shell fixtures under `nix/tests/` | 2,116 | 2,186 | +70 |

All counts include whitespace and comments. The combined Rust count has
six fewer blank lines and three fewer lines beginning with `//`. The new
source-extracted two-needle archive proof adds 186 Rust lines and 42 Nix
lines, with no runtime changes. The rest of the Rust changes remove 272
lines. The ELF changes remove 158 by deriving stored bytes from intervals
and one image, expressing typed replies as values, and checking native
allocation identity directly. Response traversal removes 65 after formatting
by sharing the output composition and the public result driver. Staged
publication and direct editing keep their independent caller laws. The
thinner archive's callback proof removes its custom recursive selector for
already collected entries. Its separate collection experiment grew by 29
lines, so the collector remains an open simplification target.
[ELF admission](../proof/elf_wire_admission.rs) · [Response model](../src/response/model.rs)
· [Archive search](../proof/archive_search.rs) · [Thin selection](../src/archive/thin.rs)

The follow-up removes 48 more Rust lines. The archive cursor and stable
projection share the physical read condition and header decoding.
Normalization projects edit positions from that traversal. The ELF bound
is checked where a cache load occurs, and the table driver requires the
independent section-before-name order. Moving the name read ahead of the
section table passed the prior proof and can change the first errno for
an extended name index. The new production preconditions reject it.
[Archive projection](../src/archive/layout.rs) · [ELF order](../src/artifact/table_driver.rs)

The next pass derives cache capacity from the reached ELF request prefix.
Each local reader can describe a full-cache stop. The admission proof
excludes that stop, since five retained intervals and a fresh miss would
require six distinct windows. This eliminates the predicted permission set
that accompanied each typed read, and removes 28 Rust lines across the five
affected files. A prototype that threaded separate budgets through the
reader phases grew by 61 lines and still had two unproved postconditions.
[Cache and admission](../proof/elf_wire_admission.rs) · [Wire windows](../proof/elf_wire_tables.rs)

The native Kani owner cases supply two ordinary arguments. Their path
traversal stub fails if any case reaches it, so these cases still check
the public rewrite and the disposition of its owners. On aarch64 the
callback-error case took 22 seconds with that check. The comparison
without it was still constructing the model after nine minutes.
[Kani harnesses](../proof/response_owners.rs)

### Derivation and tool choice

Verus can compile a supported pure specification to Rust with
`exec_spec_verified!`. This is a candidate where the law has a direct finite
evaluation and the generated code uses verified translations. The range
experiment above established the arithmetic law with the pinned toolchain.
For trace-producing effects the protocol needs external observations. The
library's effect declarations interpret one protocol as executable requests
and as a relation on their replies. Its caller theorems state independent
properties of that relation. Igloo uses a related refinement approach to
connect abstract event histories to I/O specifications and executable code.
[Verus translation](https://verus-lang.github.io/verus/guide/exec_spec.html)
· [Igloo](https://infsec.ethz.ch/research/projects/igloo.html)

Kani explores compiled Rust and its modeled boundary calls within each
harness's bounds. Pointer origins in equal allocations, libc arguments and
observable destructor order benefit from running the actual implementation.
Verus gives the unbounded value and trace laws those cases refine. Kani's
verified stubs can replace repeated symbolic execution when a separately
checked contract preserves the facts the caller needs. The wait-decoder
trial above measured the cost of that abstraction. The archive cursor
trial did not complete with either a general slice copy or fixed requests
at offsets 0, 8 and 92 under the same unwind bound. It adds no coverage to
the maintained gates. [Kani contracts](https://model-checking.github.io/kani/crates/doc/kani/contracts/index.html)
· [Existing native cursor fixture](../src/archive.rs)

Aeneas translates supported Rust to functional definitions for theorem
provers. This offers an alternative for safe pure transformations and
allows proofs outside the Rust file. Its documented subset leaves unsafe
code outside the translation and requires models of external definitions.
`lean_rust` can compile Lean definitions into a Rust build; it introduces
value conversion and a runtime at the Rust boundary. Either approach needs
the same independent syscall and allocation evidence for this library.
[Aeneas translation](https://arxiv.org/abs/2206.07185)
· [Aeneas supported subset](https://github.com/AeneasVerif/aeneas#targeted-subset-and-current-limitations)
· [Lean and Rust integration](https://docs.rs/lean_rust/0.5.0/lean_rust/)

### Aeneas decimal experiment

Aeneas `0a8562f`, Charon `3f69bd9` and Lean 4.36.0 checked independent
theorems about the unchanged Rust decimal routines at `5e8caea`. Parsing
terminates for every modeled byte slice and returns its positional base-ten
value exactly when the input is nonempty, consists of ASCII digits, and
fits in `u64`. Formatting any `u32` appends one to ten canonical ASCII
digits and preserves the prefix, provided its length has room for ten more
bytes in the modeled `usize`. Mutating the generated zero digit to ASCII
`1` broke the theorem and produced that byte on input zero. The parser
uses concrete models for range containment, option branching and residual
conversion. Their correspondence with Rust is an external obligation.
[Rust and Verus source](../src/decimal.rs)
· [Pinned Aeneas toolchain](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.10-0a8562f)

The handwritten Lean laws and proofs took 236 physical lines, with another
32 for the three external models. The maintained Verus module takes 100
physical lines including Rust, and the two statements differ in the bound
and capacity premise for formatting. The functional extraction enabled a
proof without changing the shipping Rust. For these routines it increased
proof material and added toolchain and model obligations, so the maintained
gate stays with Verus.

Anneal `0.2.0-alpha.17` checks Lean proofs against captured Rust MIR and
layouts. Its experimental profile covers some borrowed slices and raw
pointer operations. A proof receipt binds the MIR and its assumptions.
Capture fidelity, code generation, and external calls remain separate
obligations. The released toolchain targets x86-64 Linux. The review used
upstream source and verification evidence.
[Architecture](https://github.com/google/anneal/blob/anneal-v0.2.0-alpha.17/docs/architecture.md)
· [MIR profile](https://github.com/google/anneal/blob/anneal-v0.2.0-alpha.17/docs/alpha.md#experimental-mir-profile-v2-borrowed-slices-and-raw-pointers)

### Native ELF and response adapter experiments

Two aarch64 Kani trials ran the pinned `object` program and section table
methods over one retained file window. The returned table address and length
had to match the expected subrange without a physical reread. The inputs
included overlapping intervals, extended counts up to `u32::MAX`, and file
offsets above `2^63`. The two trials took about seven minutes of verifier time
on one core. The broader symbolic families remain experiments. The live
editor composition also needs the allocator and positioned-read contracts.
[ELF verification boundary](./verification.md#work-status-and-next-steps)

The maintained shared-cache check now uses both pinned table methods. It
adds eight Rust proof lines and keeps both retained allocations consistent
with one image. On this host the check took 249 seconds versus 220 seconds
for the older harness and used about 2.4 times its peak memory. A separate
draft removed 82 lines by checking ordered reader requests and typed slice
origins separately. That draft passed Verus and Kani. It relinquishes a
joint native check over a contiguous image and the extracted generic typed
`ReadRef` arithmetic proof, so it remains a trial.
[Shared cache proof](../proof/object_elf.rs) · [Typed reads](../proof/elf_typed_reads.rs)

The typed defaults and the admission reader now use one positioned-read
contract and one byte-window law. Removing the forwarding interface and its
error projections saves 39 physical lines in the Verus proof and its source
extraction. Verus rejects changing a malformed window to an unsupported
version. The locked typed-read arithmetic and native checks still apply.
[Positioned contract](../proof/elf_wire_tables.rs) · [Typed reads](../proof/elf_typed_reads.rs)

Three aarch64 Kani probes checked the staging adapter's exact creation flag,
duplication minimum and returned slots or errors, and the actual standard
library write loop for two-byte payloads. Regressions in the flag, minimum
slot and first write offset each failed. These probes modeled the two
`rustix` calls and the individual positioned writes. The full `Walker::stage`
probe required a projection of the constant `CStr` label to reach CBMC and
then exceeded the solver budget. The 166-line harness remains an experiment
alongside the maintained checks for the storage protocol, positioned ABI,
and native descriptor behavior.
[Storage law](../src/files/staged.rs) · [Positioned ABI](../proof/positioned_io.rs)
· [Native descriptor fixture](../nix/tests/descriptor_effects.py)

The response field model now composes byte transformations directly from
the original-offset splice law. This removes the list of splice records
and its second rendering pass, saving seven physical lines. A comparison
proved the same rendered bytes, trace, retained owners, admission and edit
presence for every modeled field history. Verus rejects dropping the bytes
of a selected splice. The expanded production Rust is identical.
[Field denotation](../src/response/paths.rs) · [Splice law](../src/byte_edits.rs)

At a nonzero program-table offset the pinned reader resolves the count
while reading the table. Admission now uses that count once and derives
the byte extent in the shared driver. A zero offset still resolves the
count independently. The comparison proof preserves the original count,
extent, structural result and ordered physical loads for every modeled
header, image and prior cache request sequence. The repeated logical
request can never be the first failed physical load. The source and proof
are 11 physical lines shorter. Across 18 layouts, including injected
read errors, 255 paired native runs agreed on file effects and reports.
[Table driver](../src/artifact/table_driver.rs) · [Wire proof](../proof/elf_wire_tables.rs)
