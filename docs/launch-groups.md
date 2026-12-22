# Choosing the launch group

The [group law](design.md#selecting-the-launch-group) covers a small but
observable part of supervision. Closing the terminal late can make vacant
stderr look like a terminal. A wrong decision changes who receives a
forwarded signal. This made it possible to test a design change through
[the public command runner](../src/process.rs), including the system calls,
without first rewriting the supervisor.

## Decision

Keep the [ordered Linux observations](../proof/native_group.rs) and remove
the five-method `Terminal` trait. The [shared Rust selector](../src/process/group.rs)
opens and drops the actual file. Only reading the process group, querying
the owner and probing a raw slot need separate platform bindings. The
[compiler check](../verification/tests/editor-unwind.py) checks those three
bindings and the call from the Linux launcher.

The proof uses the same descriptor history as the rest of launch. It names
the states after open, before close and after close, together with the
actual open result. It locates the read-only queries by index. A lemma
proves that successive queries preserve the same descriptor bindings.
The command receives the shared group's positive number or zero.

The previous proof required an entire abstract machine state
between adjacent read-only probes. The new contract exposes their replies,
order and descriptor bindings. It makes no claim that a client can recover
a separate machine object after each read. The [native assumptions](io-model.md#process-effects)
about system calls and the pairing of observations to this invocation
remain. No new trusted specifications were needed.

## Comparison

All variants started at `71344418b3b4`. Each replaced the selector used by
the actual launcher. All passed the packaged Rust and process suites on
both supported Linux architectures and a full Verus run on AArch64.

| Design | Selector expansion | Change in src Rust | Change in proof Rust | Change in checks | Total change | Selector SMT | Full SMT |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Checkpoint | 78 | 0 | 0 | 0 | 0 | 295,621 | 430,455,339 |
| Value law | 79 | −64 | 0 | 0 | −64 | 295,983 | 535,878,417 |
| Event history | 73 | −125 | +25 | 0 | −100 | 1,507,607 | 431,383,334 |
| Direct libc calls | 54 | −150 | −53 | −9 | −212 | 969,119 | 538,372,011 |
| Selected implementation | 52 | −160 | +4 | +2 | −154 | 974,616 | 416,312,904 |

The first numeric column uses the [filtered expansion](verification.md#redesign-size)
of the group module plus its Linux terminal implementation and query import.
The one-line call site is outside that count. The next four columns use
physical lines, including inline contracts and comments. The checks column
includes the changed MIR inspection. Documentation is excluded.

SMT counts sum the Verus resource units for `group` and `native_group` or for
the whole crate. Runs used pinned Verus with four threads and
`--no-cheating --time-expanded --output-json`. These counts vary with
the surrounding proof context. In the value and direct libc variants, the unchanged
`launch::run_blocked` alone rose from 20.7 million to 127.4 million units.
The selected implementation spends more locally on the history proof.
The full run fell by 3.3%. Neither figure measures elapsed time.

### What each variant taught us

- **Value law.** A pure decision with a Verus dual specification and an
  explicit prefix relation reduced six predicates to two. Two comparison
  lemmas verified both directions against the original stream and group
  relations. Keeping the terminal trait and its adapter left the expanded
  library one line longer.
- **Event history.** One indexed history replaced the five abstract step
  relations and the witnesses between queries. The separate terminal
  interface still repeated the open, query and drop operations.
- **Direct libc calls.** A single raw query served both the file and raw
  slots. This saved the most physical lines. It also replaced the owning
  Rustix operation with a libc call that can set errno. Two new trusted
  function specifications and two predicates described samples, but a
  predicate on a value alone cannot establish when it was observed. We
  retained the Rustix operation and its ownership check.
- **Selected implementation.** The event history and direct file lifetime
  work together. Verus checks the shared driver, and MIR checks the
  compiled platform projections under both panic strategies. This still
  depends on the pinned compiler's representation and the external
  contracts. Separate comparison lemmas verified the exact first-positive
  stream prefix and derived the command operand from the raw replies.
  The comparison lemmas in these experiments were separate from the
  measured implementations.

### Distinguishing checks

The following faults were introduced one at a time in disposable copies.

| Fault | Evidence |
| --- | --- |
| Start with stdout instead of stderr | All five focused Verus checks failed. The GNU [background job](../verification/tests/process_lifecycle.py) saw the wrong descriptor order in each case. |
| Invert the foreground comparison | Verus rejected each variant. The live job observed the wrong process group. |
| Admit group zero as visible | Each proof failed and the pinned MIR check saw the changed branch. |
| Pass a constant 1 to the raw terminal query | The live trace rejected every variant. In the checkpoint, value and event versions, the proof and MIR check both passed. The direct libc version failed both. In the selected implementation the platform body is outside Verus and the new MIR check rejected it. |
| Treat a zero stream reply as positive | Focused Verus accepted the four variants with a separate raw stream call. Only the selected variant's MIR check rejected the change. The background job's negative replies alone do not test zero. |

The proof fault runs selected the group modules. Positive runs verified
the entire crate. MIR failure on a changed shape shows that the gate
detected a change. It does not by itself establish the semantic law.

## Scope and remaining cost

The filtered library went from 6,954 to 6,928 lines (0.37% smaller).
Process code went from 2,067 to 2,041. Even the entire checkpoint process module was less
than 30% of the library. The one-third reduction in this selector cannot
be extrapolated to the whole library. Deleting a trait also removes its inline
contracts from `src/`. Counting only `proof/` misses that proof work.
Counting all of `src/` as production includes contracts the compiler erases.

The [two pinned consumers](verification.md#consumers) give evidence of use.
Absence from them does not establish that an API is unused elsewhere.
Migrating the checkpoint APIs added two net Rust lines in tujob and 64
in CUDA, including 45 lines of new CUDA tests. These counts exclude
lockfiles. The CUDA adapter maps an informational stop to the original
arguments and returns staged owners with each edit. The tujob adapter
finishes validating the archive even after seeing an ambiguous path.
The group change itself required no further edits in either consumer.

| Area | Required behavior or evidence | Scope decision |
| --- | --- | --- |
| Process, 2,041 lines | Tujob installs a callback and inspects launch errno, reaping and restoration. CUDA configures argv, environment, working directory and streams and chooses exec or supervision. | Keep configured commands and separate results. Startup, signal and descriptor restoration, job control and cleanup are correctness obligations even on uncommon paths. A std command can have piped streams or credentials. Ignoring these in a proof would narrow coverage. |
| Artifact and archive, 1,306 | CUDA edits ELF and archive contents and admits an extra ELF version. Tujob scans thin members and checks header dates. | Preserve physical offsets, repeat visits, partial effects and typed failures. Keep the consumer-specific version choice at the adapter. |
| Response, 879 | CUDA supplies its own list grammar and can stop inspection or stage a rewrite. | Keep source order, early stop, error prefixes and owner transfer. File-relative rebasing serves the [Clang example](../examples/rewrite-clang-config.rs). |
| Scratch, 582 | CUDA uses stable identifiers, leases and postprocessing. | Keep the identity and cleanup checks. Default marker selection is a convenience. |
| Output, 540 | Neither pin enables `publish`. The [publication example](../examples/publish-output.rs) uses its atomic replacement and durability reports. | It is already optional. Moving it to another crate would reduce neither consumer's enabled code. Some native proofs also serve direct output and response inputs. |
| Files, byte and path utilities, remaining 1,580 | Both pins need regular reads. CUDA uses staged paths, store hash screening and editing. | Review convenience entry points such as `StoreHash::from_store_path`, `special_file` and `descriptor_path` individually before removal. Removing a public spelling does not remove shared internal behavior. |

For further reduction, measure the lifetime of one configured launch
through [pipe allocation](../proof/native_pipes.rs), [parent state](../proof/native_parent.rs),
[child preparation](../proof/supervised_command.rs) and [channel delivery](../proof/launch_channel.rs).
These four files total 5,100 lines at the checkpoint. A useful comparison
would retain one child identity, the same stream bindings and the exact
failure prefix through all four. The [open connections](verification.md#open-connections)
include connecting a returning preparation failure to the errno in the
packet actually delivered for that child.
