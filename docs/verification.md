# Verification

`nix flake check` includes Verus and Kani alongside the Rust and Linux process checks.
The proof toolchain is pinned independently of the compiler used for the
library and static shim. To run both proof checks for the current system:

```sh
system=$(nix eval --impure --raw --expr builtins.currentSystem)
nix build --no-link ".#checks.$system.verus" ".#checks.$system.kani"
```

For a single standalone Kani harness, run the pinned verifier against the
working tree. Kani writes its build files under `target/`.

```sh
system=$(nix eval --impure --raw --expr builtins.currentSystem)
nix develop ".#checks.$system.kani" --command \
  env 'RUSTFLAGS=--edition=2024 --cfg=feature="wrapper"' \
  kani --target-dir target/kani-standalone --solver kissat \
  --harness physical_member_end_matches_widened_layout proof/kani.rs
```

To reproduce the proof, Rust, native Linux and repository checks on both
supported systems, use the flake's native or remote builders.

```sh
nix build --no-link --keep-going \
  .#checks.{aarch64-linux,x86_64-linux}.{verus,kani,rust,process,treefmt,pre-commit}
```

Verus checks the same executable Rust bodies compiled by the library. The
normal build erases the proof annotations. The proof root marks each imported
production module with `#[verus_verify]` and uses `--no-cheating`. Ordinary
helpers in those modules are checked for safety even if they have no explicit
postcondition. Native adapter code outside the proof root is a separate boundary.
Effect traits state what the Linux adapters must provide. [Proof root](../proof/lib.rs)
The [Linux I/O model](./io-model.md) describes the effect boundaries and the
observations used to test them.

Both Linux builds run the same named Kani cases. Each Kani output contains
the JSON receipts for that exact source and architecture, including unwinding
checks and cover reachability. The Verus build log reports the production
proof root, including the pinned archive dependency proofs. To inspect a local
receipt for the current system, run:

```sh
system=$(nix eval --impure --raw --expr builtins.currentSystem)
out=$(nix build --no-link --print-out-paths ".#checks.$system.kani")
jq -s '[.[].verification_results.results[]] |
  {harnesses: length, covers: ([.[].checks[] |
    select(.category == "cover" and .status == "Satisfied")] | length)}' "$out"/*.json
```

The scratch fixture always checks recursive removal and preservation
of a symlink target. It also checks a non-UTF-8 filename on filesystems that
accept creation of that entry. [Scratch fixture](../src/scratch.rs)

## Where to find the semantics

The [repository design rules](../AGENTS.md) require changes to start from
the [domain laws](./design.md#domain-laws). The [wrapper guide](./wrappers.md)
and Rust API docs specify the caller's observations. The [Linux I/O model](./io-model.md)
specifies what Linux supplies and under which assumptions.

The laws become checked contracts at their production entry points. The
byte editor's postcondition uses a mathematical [splice](../src/byte_edits.rs).
The response walker's [composition law](../src/response/model.rs) defines
the reached callbacks, argv and retained owner occurrences. The
[effect interpreter](../src/proof_macros.rs) generates a live driver and a
trace relation from the same requests. Its [caller laws](../proof/lib.rs)
independently constrain which traces are legal. The numbered properties
below record what is checked and the [remaining obligations](#remaining-proof-obligations)
record where a refinement still ends at an assumption.

The [event audit](./event-audit.md) records which observations distinguish caller-visible outcomes, the mutations that exposed gaps, and the comparisons used when simplifying a proof.

## Work status and next steps

Every source manifest must validate each file and digest. A shared Rust
projection requires identical bytes at the same relative path in the
library and static builds. The [Verus inputs](../nix/proof.nix) contain
only the [listed Rust files](../nix/rust-sources.sha256). Their regenerated
manifest must match byte for byte. Changing just one tree, truncating
the list or omitting the helper used by [scratch cleanup](../nix/scratch-lease.nix)
breaks the build. Other dependency manifests use strict checksum parsing.
The proof still owes each configuration choice and the behavior of
each extracted branch. [Event audit](./event-audit.md)

The [public API inventory](./public-coverage.md) maps the exported entry points
for each feature to their laws, evidence and unresolved production connections.
The [adversarial review](verification-review.md) records counterexamples at
`4aaf7d8`. The table below tracks their resolution and the additional
obligations found while joining the proofs.

| Observable law | Production refinement and distinguishing check | External contract |
| --- | --- | --- |
| One fork yields the child's own launch error or supervision of the same child on return. | [Both outcomes](../proof/launch_channel.rs) use the actual [parent trace](../proof/native_stdio_guard.rs). A fixed errno, a different PID and treating every exit of 1 as a packet each fail. | Successful reads observe the isolated socket's queued record or EOF on closure. Hard errors and failed reaps can panic. |
| Setup, waits and restoration belong to one calling thread. | [Raw signals](../proof/native_signals.rs) record each mask or action request, its signed reply, the requested prior value and successful pending sample. [Setup](../src/process/signals.rs) and [restoration](../proof/native_parent.rs) bracket the [child history](../src/process/launch.rs), including setup rollback and rejected launch. Erasing pending sets, substituting errno 5 or losing the prefix across fork fails. | Linux supplies mask and disposition effects and the pending set at the instant of each sample. More signals can arrive before return. |
| A matching outstanding request requires suspension before another receipt. | [Job control](../proof/job.rs) derives each decision from this run's raw receipts and child stops. The [caller law](../proof/primary.rs) rejects skipping the matched attempt or polling twice without a retry or silent continue repoll. | Linux supplies status and signal observations. A stopped process requires resumption. |
| A completed spawn reports its primary terminal word exactly in the absence of implicit output pipes and fatal supervision observations. | [Exit criterion](../proof/primary.rs) covers every returned [parent session](../proof/native_parent.rs). A failed forward, musl's private unmask or a retried interruption cannot count as fatal. Ignoring a disposition failure or an output pipe fails. | A successful terminal wait supplies the scheduled word. A returning error remains possible. |
| A fair receive opportunity and a successful wait have different premises. | [Wake](../src/process/wake.rs) characterizes service by a pending bit or future notification. [Wait](../proof/native_wait.rs) characterizes non-error replies at waitability by a terminal word. An already drained bit, a continued word and removing retry ranks distinguish the cases. | Finite waitability and notification lag, exclusive consumption, weak fairness, returning effects and finite interruption ranks. |
| Only a primary zero in this invocation and successful restoration authorize the producer callback. | [`settled_report`](../proof/public_producer.rs) connects the [actual producer](../nix/public-producer.nix) to the consuming wait before exit propagation. Counting a cleanup zero, discarding the callback error or ignoring restoration fails. | The callback and destructors supply their own effects. A returning callback reports success or its original error. Linux controls the outcome of a re-raised signal. |
| A waitable sample ends signal service. | The [caller](../proof/primary.rs) allows only further waits, including the single final probe after a failed primary poll. Permitting a live result at waitability fails. In [wait](../proof/native_wait.rs) and [musl receive](../proof/native_delivery.rs), permitting a stalled interruption rank fails termination. | An eventual non-interruption on each fixed retry stream is equivalent to the existence of the rank. Calls must return and suspended callers resume. |
| Each child wait samples a distinct instant in execution order. | The [wait adapter](../proof/native_wait.rs) and [child](../proof/native_child.rs) preserve the original schedule across polls, retries and cleanup through the [public report](../proof/primary.rs). A duplicate instant, a reset admission time or a probe without its lower bound fails. | Exclusive reaping and one sample in each returning wait interval. The schedule gives order only. |
| Each invocation consumes at most one child status across supervision and cleanup. | [Every wait](../proof/primary.rs) in the [parent session](../proof/native_parent.rs) belongs to the admitted child. A terminal word occurs exactly at the reported final wait. Its flags distinguish a primary exit from a cleanup reap. Inserting an earlier terminal poll, accepting an unchecked [probe](../src/process/reap.rs) reply or changing the child or flags breaks verification. | Linux reports this child’s PID before narrowing and initializes the status on a positive reply. The caller owns reaping. [Wait and delivery](./io-model.md#wait-and-delivery-effects) |
| An interruption or error keeps its meaning at the caller. | [Supervision](../src/process/supervision.rs) gives [each raw reply](../proof/primary.rs) a source. [Waits](../proof/native_wait.rs) retry interruptions except for the one-shot probe. [Signal waits](../proof/native_delivery.rs) follow the admitted libc. Retrying the probe, changing a retry request, hiding a failed receipt or moving an errno between phases fails. | Linux supplies returning replies and initialized siginfo. Errno reads observe the thread’s own failed call. Finite interruptions are a progress premise. |
| A returning command accounts for every send between setup and restoration. | [`caller` and `ordered`](../proof/routing.rs) consume the [native parent session](../proof/native_parent.rs) and its original Linux history. The receipt belongs to this invocation and its signal excludes cleanup. [`relay`](../src/process/supervision.rs) settles a receipt before the next loop iteration. An extra send before a terminal wait, skipping a required send, ignoring kernel `SIGCONT` or skipping its repoll breaks verification. | Linux supplies initialized wait and signal observations on the admitted thread. The caller owns reaping and signal consumption. A forward can fail. [Routing and cleanup](./io-model.md#wait-and-delivery-effects) |
| Public completion preserves the child's wait word through propagation. | [Producer completion](../proof/public_producer.rs) and [report projection](../proof/report_cli.rs) use the [same live caller](../proof/native_exit_signal.rs) after retirement. Replacing a terminal delivery with a fallback byte or resuming the caller fails Verus. | Intervening effects return on that thread. Linux supplies arrival and delivery at the observed operations. |
| Launcher admission, diagnostic name and vendor path use the original executable bytes. | The [Unix path proof](../proof/path_coordinates.rs) gives the final component and original parent prefix to both the [library](../proof/library_entry.rs) and [static shim](../proof/startup_path.rs). Refusing `/bin/tool`, dropping an initial dot or changing the label fails. | The [pinned Rust cursor](../nix/native-reservation.nix) uses Unix separators. The ordinary static name has a normal basename and a root or normal parent. |
| Each returning library failure reports on the process at the reporting lock. | [Library entry](../proof/library_entry.rs) acquires one [stderr observer](../proof/native_diagnostic.rs) on failure and none on success. Caching one before the callback or taking two fails. | The lock samples the current PID, descriptor table and write history. The callback may have changed them. Each write uses the stated stability contract. |
| The static shim stops at the failing startup or transfer operation. | [Initialization](../proof/rust_startup.rs) identifies the final runtime check. [Invocation](../proof/exec_runtime.rs) binds the self-link lookups and [SIGPIPE requests](../proof/native_invocation.rs) to the attempt. The [shutdown history](../proof/static_exit.rs) starts at entry. Inventing a stack failure, skipping lookup, changing the initial hook word, adding a signal request or beginning shutdown early fails. | Returning runtime calls, stable executable identity, kernel observations and successful replacement semantics. Fatal initialization has no normal exit receipt. |
| The static shim reaches the vendor request under ordinary successful observations for any initial standard streams. | [Both entry points](../proof/exec_runtime.rs) derive issuance from startup, lookup and [Linux setup observations](../proof/native_invocation.rs). A duplicate descriptor request, admitting `EINTR` as success or using errno after the diagnostic guard breaks verification. | Thread installation succeeds. Runtime checks, SIGPIPE assignments and lookup have no terminal failure. Each requested `F_SETFD` returns zero or `-EBADF`. Cleanup progress is separate. |
| Installed standard streams follow the terminal constructor replies. | [Packaged entry](../proof/exec_runtime.rs) derives the installed descriptions and SIGPIPE disposition from the four [terminal replies](../src/process/caller.rs). Keeping a live descriptor despite a failed query, losing stderr or restoring ignored SIGPIPE without a successful query fails. | Linux and startup primitives supply the [stated image and query effects](./io-model.md#process-effects). |
| A configured environment survives launch. | [Command image](../proof/native_pipes.rs), [raw snapshot](../proof/supervised_command.rs) and [lookup](../proof/launch_channel.rs) distinguish an explicit clear, inherited rows and edits. Dropping a clear or decoding an empty snapshot fails. | Caller hooks may change cwd and environment. Live pointer storage and the pinned Rust locks are required. |
| Each word callback contributes exactly its observed occurrence. | The [private editor](../proof/response_walker.rs) records a decision on invocation. An extra call during validation fails. The [stage law](../src/files/staged.rs) and [traversal](../src/response/replay.rs) retain earlier slots through the returned staging table. Replacing the table with its initial value fails. | External callbacks preserve the internal stage slots and flags. Later consumer reads assume stable objects. |
| All four operations use the supplied callback and retain the reached prefix. | The [public projection and callback](../proof/response_walker.rs) check the decision and the returned receiver at each word. Substituting its initial state fails for all four routes. A caller invariant must admit the supplied receiver and remain usable on continuation. [Replay](../src/response/replay.rs) admits a stage only after a replacement. The proof rejects an invented edit, a skipped visit, an invented break and an ignored stop. | A returning visitor can observe words and perform its own effects. It cannot ask the walker to replace one. A caller may stop only through an until variant. |
| A classifier sees the original suffix and the source of this occurrence. | [Replay](../src/response/replay.rs) establishes `group_input` from the frame and the [preserved suffix](../src/response/render.rs). The [adapter](../proof/response_walker.rs) consumes one typed classifier call. Taking a shorter suffix, changing the source, calling twice or losing the cause fails. | The same session accepts a typed syntax. The built-in GNU implementation proves the meaning of its replies. A custom syntax supplies those laws. |
| A relative load charges only a completed read and reports the failing operation. | [Pinned Unix paths](../proof/path_coordinates.rs) and the [decoder](../proof/response_walker.rs) attach the new directory result to the load. [Regular input](../proof/response_open.rs) restores the table before decoding. A failed resolution or read cannot cause a grammar observation. Skipping the observation after a custom decode or moving it before the reply fails. Dropping a trailing slash, consuming two directory reports or relabeling an errno fails. | The [lexical path premises](./io-model.md#file-reads) apply. The [directory adapter](../proof/public_files.rs) supplies the host ABI and coverage of occupied slots at entry. Its new samples must be from this load. Reusing a prior reply fails. The grammar supplies preparation and decoding. |
| A changed child's first refused word precludes storage. | The [slice search](../proof/response_position.rs) records each reached index and reply in the [pinned Rust loop](../nix/response-stage.nix). [Staging](../src/files/staged.rs) requires full acceptance before encoding. The [session](../proof/response_walker.rs) keeps the checked length and image or refusal at the descriptor observation. Skipping, repeating, using the first word again or reporting the full length on refusal fails. [Kani](../proof/response_storage.rs) checks the actual reference order on up to three equal empty words. | Normal callback returns, projection of the predicate and slice iterator creation, length and next-element contracts. The syntax supplies its own replies. |
| Each replacement has one verdict on the complete prefixed word. | The [walk](../src/response/replay.rs) keeps the proposal pending until [validation](../proof/response_walker.rs) consumes it. Omitting the check, repeating it or substituting another word or verdict at the boundary fails. | NUL short-circuits the validation hook. A returning syntax sees the transferred owners and preserves their slots. |
| An escape handler returns with the effects of exactly the reached escapes. | The [public splitter](../src/quoting.rs) joins the borrowed handler's two states to the [escape sequence](../src/quoting/words.rs). Adding a call before or after parsing fails. A rejection ends at the first rejected byte. | The caller admits each escape call. Rust reborrowing, allocation and normal returns are assumed. |
| Two operations can fail at the same path with the same errno. | The [load trace](../src/response/load.rs) distinguishes resolution, reading, decoding and preparation. [Conversions](../src/response/issue.rs) preserve the operation at the public boundary. Reporting a decode failure after preparation failed or reporting a break instead of an error fails. [Native cases](../src/response/tests.rs) use the same path and EIO for two hooks and refuse the second of three equal words. | A callback supplies its actual result. Rust moves preserve the cause. |
| All four response routes expose the cause of the terminal failure. | [`diagnose`](../proof/response_walker.rs) checks the public source, path, kind and typed I/O payload against the actual traversal. [Storage](../proof/response_stage.rs) excludes an invented editor error. Changing a stage path, discarding the original source, hiding a write errno or reclassifying zero progress fails. | Public callbacks supply arbitrary I/O errors. The [pinned Rust constant](../nix/response-stage.nix) supplies the kind and message for zero progress without an errno. |
| A response diagnostic preserves its source, category, context and accepted prefix. | [Returning reports](../proof/response_diagnostic.rs) use the [actual branches](../nix/response-walker.nix) and [quoted path](../proof/quoted_path.rs). Discarding a filename, changing the payload or word index, ignoring a failed prefix or calling the wrapped formatter twice fails. A [native writer](../src/response/tests.rs) cuts a diagnostic at every byte. | Unix byte views and reference upcasts preserve their referents. The [pinned custom representation](../nix/response-stream.nix) assumes successful allocation of a live aligned box, pointer provenance and Rust type identity. The index uses standard unsigned decimal formatting. A custom cause supplies its own bytes and reply. |
| A returning input error explains the operation and its observation. | [Regular input](../src/files/read_budget.rs) and [native status](../proof/response_open.rs) tie lookup, open and fstat to the actual errno and preserve the sampled version on success. [Stream receipts](../proof/response_input.rs) retain the admitted length even on a failed rewind or read. Changing the operation, reporting zero bytes collected, using the close errno, assuming the two stat replies agree or removing close-on-exec fails. | Linux supplies independent status observations, the file table and stream replies. A NUL fails before lookup. The counted prefix can end at the cap. |
| A failed file-relative resolution identifies the field and stops before reading. | [`resolution`](../proof/response_walker.rs) ties the reported request to its field, parent, directory observation and unspent allowance. Altering the [standard message or kind](../nix/native-reservation.nix), allowing an errno on an empty path or replacing a directory errno with a constant fails. | A custom grammar may supply an empty decoded name. The standard constant has no OS code. Directory results follow the cwd law. |
| Rewriting uses the state left by the editor or its destructor. | [`rewrite_scope`](../proof/public_files.rs) follows the [actual public read and stage](../nix/response-stage.nix). Reusing a stale table, assuming the editor is pure, calling with different bytes or storing the input instead of the replacement fails. [Compiler cleanup check](../nix/tests/editor-unwind.py) covers both panic strategies. | A returning callback and its destructors preserve the open descriptions owned by the live input files. They can change flags and unrelated bindings. Rust supplies the drop effects. |
| The reader releases its temporary slot before editing, decoding or returning. | [Entry points](../proof/public_files.rs) and [`file_refusal`](../proof/response_walker.rs) derive release, the last action and the local debit from the actual history. [Rewrite](../src/files.rs) drops the unused editor on read failure. Losing the close, omitting the drop, reporting the unresolved path or labeling an edit error as a store failure breaks the proof. | A failed read preserves the budget at this occurrence. Previous successful reads may have spent bytes. The returning editor supplies its own effects. |
| A failed collection retains its accepted byte prefix and debit, and distinguishes a kernel error from buffer exhaustion. | [Receipts](../proof/response_take.rs) and [collection](../proof/response_input.rs) bound each request by the remaining cap. Changing a received byte or retaining only the numeric code fails. The [pinned conversion](../nix/response-stream.nix) is independent of the reservation law. Changing its kind, tag or extraction shift fails the [proof](../proof/response_diagnostic.rs). | Rust supplies residual dispatch, pointer address preservation and enum decoding. A simple `OutOfMemory` has no raw errno. Linux errors have a code, including `ENOMEM`. Allocation abort has no returning result. |
| A failed stage or reservation preserves the responsible operation, original error and earlier owners. | [Storage](../src/files/staged.rs) ties the [last write](../proof/artifact_pwrite.rs) to the released file. [`failed`](../proof/response_stage.rs) derives the exact descriptor history. [`file_refusal`](../proof/response_walker.rs) relates the reported path to the last attempt after callbacks. Changing the tag, omitting release, assuming a successful close or resetting the acknowledged prefix fails. The [hook trace](../nix/tests/descriptor_effects.py) injects `EMFILE` at either create or duplicate. | [Linux](./io-model.md#anonymous-input-failures) supplies a fresh file, positioned writes, duplication and slot release even on a failed close of a live descriptor. Callbacks preserve earlier owners. |
| Read and rewrite errors preserve the original I/O cause or a typed rejection. | [Native projections](../nix/response-stage.nix) feed the [diagnostic proof](../proof/response_diagnostic.rs). Swapping the read and response downcasts, reboxing an I/O cause, changing the [tag bits](../nix/response-stream.nix), dropping a source or skipping the formatter fails. [Public tests](../src/files.rs) distinguish the same `ENOENT` at lookup and edit. | Successful allocation supplies a live aligned box. Rust preserves its provenance and concrete type. A trait-object upcast preserves the borrowed source. An arbitrary cause formatter supplies its own reply and bytes. |
| Error messages and boxed payloads are independent observations. | [The error representation](../proof/response_diagnostic.rs) distinguishes boxed GNU strings, unboxed static empty-path and zero-write messages, and reservation failures. Changing the tag, payload, errno or text breaks the [public observation](../proof/response_walker.rs). | Pinned Rust layout and allocation assumptions. Arbitrary user payloads remain opaque. |
| GNU decoding and validation preserve different source errors. | [`gnu_rejection`](../proof/response_walker.rs) derives the kind and original text from the returned error. Changing one message byte or substituting `Other` at either [constructor](../nix/response-walker.nix) fails. | A returning `io::Error::new` with a static string preserves its kind and the literal bytes for successful ordinary display of the source. |
| Every successful GNU decode admits a stable rendering. | [The lexer](../proof/tujob_gnu.rs) excludes NUL in every decoded word. [The GNU codec](../proof/response_walker.rs) preserves tokens and argv through a second decode. [The round trip](../proof/lib.rs) covers arbitrary words. Allowing a spurious second failure, accepting NUL or omitting a required escape fails. | The compared tokens belong to the specified C-locale lexer. Rendering does not promise the original spelling. |
| The walk stops at the actual word, read, validation, depth check or stage. | [Failure propagation](../src/response/replay.rs) and the [typed session](../proof/response_walker.rs) require every earlier action to advance and the first failing reply to determine the fault. Substituting a deferred path error for a failed load, changing the source or turning a failure into a break fails. A refused staged spelling identifies the immediately preceding stage. A deferred failure requires the end of that same changed frame. | Only the callback can request a break. Syntax replies may be nondeterministic. Destructor effects follow the walk. |
| The editor, byte budget and file owners advance together. | Each [native step](../proof/response_walker.rs) starts with the actor, remaining bytes, callback and retained owners left by the preceding reply. The [word decision](../src/response/replay.rs) separates the retained vector and the uncommitted remainder. [Walker](../src/response.rs) drops the latter at the call site. Using another editor or starting with a zero budget used to pass. Both now fail, as do losing the release or the editor destructor. | The callback controls any handles it removes or keeps separately. Each decrement counts all other live occurrences for that file. Private registered slots remain stable across caller effects. |
| Disposal of the walker's files preserves the actual release observations. | The [session](../src/response/replay.rs) passes the [observed end](../proof/response_walker.rs) through each public projection. Only a replacement carries the owners out. On every other returning path the [pinned vector and Arc drops](../nix/native-arc.nix) use the [same release proof](../proof/command_drop.rs) as command cleanup. Reporting a different count even with identical close behavior, using the pre-drop table or closing twice fails. | The syntax and editor destructors return in that order and respect private stages. Each atomic decrement observes the live strong count. Interrupted or aborted destructors are outside this returning claim. |
| Each private registration has one occurrence in the walker's owners. | [`private_prefix` and `registered_delivery`](../proof/response_walker.rs) derive multiplicity from freshness and the actual history. Removing live occupancy, accepting the private slot again or excluding a possible sibling fails. Transfer preserves the binding. On disposal the recorded prior determines whether the next event attempts close. | Editors preserve retained slots and their proposals exclude private registrations. An additional strong owner can keep a binding alive. The [source check](../nix/native-arc.nix) guards the reviewed moves. It cannot prove absence of hidden clones. |
| Response reads and stages use one descriptor table. | [Regular input](../proof/response_open.rs) and the [typed session](../proof/response_walker.rs) preserve the exact path, owner, requests, bytes and cause in order. Duplicating a lookup, swapping measure and rewind, skipping a release, losing the history or returning empty bytes instead fails. Every temporary open uses a free slot. Each read preserves earlier [stages](../src/files/staged.rs) at every descriptor observation and restores the table on return. A reader starting from a separate table fails the session proof. | Linux supplies the observations. Allocation, user callbacks and repeated interruptions have the [file read premises](./io-model.md#file-reads). |
| Each exact positioned transfer retains its physical calls. | [Transfer law](../proof/transfers.rs), [read](../proof/elf_exact_read.rs) and [write](../proof/artifact_exact_write.rs) keep the original descriptor, offset, capped length, reply and errno consumption. Reducing a request or sampling errno twice fails even with the same result. | Stable descriptor and initialized buffers. Libc supplies the signed return and thread-local errno. |
| Each planned ELF payload visit advances this editor once. | [Visit semantics](../src/artifact/sections.rs) use the caller’s state before and after the actual reborrow. [Adapter](../proof/elf_wire_admission.rs) starts at the metadata endpoint. [Transfer frames](../proof/native_artifact.rs) preserve control and opposing histories. Omitting, doubling or inverting the call, issuing an extra read, reporting allocation failure on a read or write error, and fabricating a read errno each fail. | The editor can be called again after its own returning prefixes and retains the slice extent. Other caller effects and unwinding remain external. |
| Each selected child or end marker comes from this directory stream. | [GNU and musl](../proof/native_readdir.rs) supply the same [iterator](../proof/scratch_acquire.rs) for preparation and removal. The former requires coverage at opening. The latter derives descent from the open parent. Fabricated end, skipped names and missing rank for the last lookup fail. [Controls](./event-audit.md) | Finite whole records and, for preparation, stable complete non-marker enumeration. The [close condition](../proof/native_dirstream_close.rs) applies to the actual stream in a returning traversal. Plain rollback can report any close error. |
| The listing remains attached to the locked candidate. | [Acquisition](../proof/scratch_acquire.rs) transfers the actual Linux state to the stream and takes it back on failure or destruction. Inventing a candidate in a separate table fails. [Focus](../proof/scratch_tree.rs) requires the live listing and represented child. | A retained procfs spelling resolves to the same inode. Equality of device and inode alone cannot identify a mount. Stable finite traversal begins at the observed binding. |
| Both scratch constructors retain the failing observation and all prior descriptor samples. | [The acquisition law](../src/scratch/acquire.rs) uses the actual [preparation](../src/scratch/prepare.rs) and [public result](../proof/scratch_public.rs). [Native operations](../proof/scratch_acquire.rs) share open, flag, directory-buffer and close records with [retirement](../proof/scratch_lease.rs). Substituting an errno before or after conversion, clearing it during cleanup or skipping rollback fails. | The Linux observations refer to one stable candidate while locked. The separate mkdir observation uses the same path. Progress requires finitely many binding retries and returning calls. |
| A new marker is checked through the file that created it. | [Open options](../proof/native_pipes.rs) and [creation](../proof/scratch_acquire.rs) preserve every retry and the status receipt through close. Dropping exclusivity, skipping descriptor zero, retrying another error, changing errno or propagating it before close fails. | [Local open and metadata assumptions](./io-model.md#scratch-directory-contents). Each retry sequence returns. |
| Staging reservation leaves the caller's descriptors alone. | [Reservation](../proof/native_reservation.rs) preserves the history and every prior table into the [builder handoff](../proof/native_parent.rs). Erasing a table at seed generation, after mkdir or on builder rejection fails. [Publication](../proof/native_publication_io.rs) rejects changed rename exclusivity and a missing parent owner. | Seed acquisition can use time, thread state and TLS. It returns without effects on the modeled descriptors. |
| Direct and staged outputs return launch failures without a launch diagnostic. | The [direct](../proof/public_producer_direct.rs) and [staged](../proof/native_parent.rs) launch paths use the [actual gate and runner arguments](../nix/public-producer.nix). Forcing diagnosis in `producer::gate` fails [`output_gate`](../proof/public_producer.rs) even if both callers still pass `false`. | Cleanup and user callbacks can write independently. |
| A staged command retires before publishing or removing its owner. | [Command return](../proof/native_parent.rs) and [staged completion](../proof/public_publication.rs) share the builder’s real launch image, captured descriptors and silent diagnostics. Only the actual retained pathname selects the cleanup namespace. Changing it, losing earlier samples or omitting the owner after publication fails. | Returning builder and editor, descriptor correspondence at handoff and a stable local namespace during removal. A callback can change the binding before removal. |
| Each scratch admission retains its own samples across retries. | [Acquisition](../src/scratch/acquire.rs) preserves completed checks even on descriptor reuse. [Release](../src/scratch/cleanup.rs) keeps the independently locked sample through later lookup and removal. [Public proofs](../proof/scratch_public.rs) reject extra reads at either boundary, a missing earlier candidate or losing the sampled identity. | Linux and libc supply the raw status operations at each cut. Intervening code retains the descriptor history. No global log of raw status calls is assumed across external callbacks. |
| Scratch descriptor metadata identifies this open file. | The [raw legacy](../proof/native_directory_stat.rs) and [extended](../proof/native_path_status.rs) replies identify the [open description](../proof/native_metadata.rs). [Acquisition](../proof/scratch_acquire.rs) and [release](../proof/scratch_lease.rs) use the actual [sample](../proof/native_fd_status.rs). Extra unreported GNU or musl reads fail the receipt law. A substituted [release report](../proof/scratch_public.rs) fails even with correct cleanup. | The description identifies one lifetime. Reopening the directory samples the same inode. The musl procfs fallback needs stable procfs resolution. |
| A thin archive stops at the first malformed header, read failure or reservation refusal. | [Selection](../src/archive/thin.rs) constrains the physical cursor. The [public visitor](../proof/archive_thin_api.rs) connects reader states to requests and error payloads through [key growth](../proof/archive_hash.rs). A hidden read, a later read past invalid syntax, turning refusal into malformed input or changing allocation failure into capacity overflow fails. | Successful reads describe the stable image. Callbacks return. The allocation primitive reports its result and boxing an error succeeds. |
| The callback receives the selected range of the retained header or name table. | The [reader](../proof/archive_thin_api.rs) records the filled vector. [Retention](../src/archive/index.rs) and [dispatch](../src/archive/thin.rs) keep that owner. The [callback](../proof/archive_api.rs) uses the [ELF slice proof](../proof/elf_wire_admission.rs) to derive the selected displacement. Copies at the read, retention or dispatch site fail, as does a different offset with equal bytes. | Rust supplies initialized bytes and the live vector's data address for each borrow. Moving the vector preserves its allocation. The [native test](../src/archive.rs) compares the reader destination and callback addresses during a visit. |
| Conditional archive success requires finite storage. | [Header bounds](../src/archive/thin.rs) limit the number of retained indices and keys. The [collector](../proof/archive_thin_api.rs) and [hash table](../proof/archive_hash_transfer.rs) need the corresponding typed capacities. Positive key capacity no longer implies a successful maximum-size reservation. | Runtime layouts and allocations up to the specified per-type limits are available for this invocation. Larger requests may fail. |
| A generated file uses the observed path, mode and file owner. | [Native edits](../proof/public_producer_direct.rs) keep the returning cleanup cut and [generated rewrites](../proof/generated_file.rs) read from the actor that observed the flags. The [shared rewrite](../src/artifact/rewrite.rs) retains the actual callback input and reply and the prior I/O prefix. A substituted path, omitted close or mode probe on a discarded copy fails. | Linux supplies the status and file operations. Callers retain a stable binding and own editor effects. |
| One launch uses the same calling thread and Linux ABI. | [Invocation](../proof/native_task.rs) indexes the descriptor, signal and process ID actors. [Delivery](../proof/native_delivery.rs) and [parent session](../proof/native_parent.rs) reject a swapped PID and TID, a different libc family or a different architecture. | The observed PID and TID refer to this invocation. The two architectures are checked in their respective native builds. |
| Parent mask changes survive either fork result. | [ParentFork](../proof/launch_channel.rs) is issued at the parent return and consumed once. Replay fails linear checking. Dropping the observation on error or substituting the input mask fails [handoff](../proof/native_stdio_guard.rs). The [failed-restore witnesses](../proof/fork_mask.rs) allow different entry and return masks. | Libc's internal mask saves succeed. The witnesses check consistency of the fork traces. Linux supplies the actual schedule. |
| A returning launch retains the actual SIGCHLD action. | [Return law](../src/process/signals.rs) and [native round trip](../proof/native_signals.rs) distinguish a failed install, failed reinstall and successful restoration. Losing the saved restorer, dropping failure preservation or weakening the [wait guard](../src/process/wake.rs) fails verification. | Exclusive signal control. Equality with the original action assumes it was installed through the same libc. |
| The reported launch error comes from this attempt. | [Stdio and command admission](../proof/native_stdio_guard.rs) reject stale reservations or losing the supplied NUL. [Channel and packet](../proof/launch_channel.rs) and [report](../proof/native_parent.rs) reject swapping two error numbers even if the inverse decoder would round-trip. | Linux supplies truthful replies and intact private-channel traffic. EOF alone cannot certify exec. |
| The primary supervision error and every cleanup outcome come from the admitted child’s history. | [Accounting](../src/process/supervision.rs) and [cleanup](../src/process/reap.rs) join the actual [Linux adapter](../proof/native_child.rs) to the [public report](../src/process/launch.rs). Replacing a failure with errno 123 at any of six adapter returns fails. | Exclusive reaping, live storage, Linux replies and eventual progress under the [lifecycle premises](#lifecycle-proof-boundary). |
| A direct attempt uses the requested command and the linked libc, including on failure. | [Public execution](../proof/public_exec.rs) retains the [prepared table](../proof/native_pipes.rs), then the [command law](../proof/supervised_command.rs) checks one ordered [lookup](../proof/execvp.rs) if setup and hooks succeed. The stopping table loses only the temporary owners before command destruction. Omitting either set of closes, losing remaps, replacing hook effects or erasing the failed lookup at teardown fails. | Original live environment, thread-local state, native effects and user-supplied callback outcomes. |
| An authorized `run_then` callback runs once and determines the returned result. | [Completion](../proof/native_completion.rs) consumes the original `FnOnce` through [the extracted call](../nix/public-producer.nix) and only then observes the caller’s effects. Skipping the call or substituting success loses the [reply law](../proof/public_producer.rs). A second call would reuse a moved value. | The caller meets its invocation precondition. Returning callbacks and destructors preserve the earlier descriptor history. Opaque caller errors are distinguished by identity. |
| A returning producer still owns its original scratch lease after the command drops. | [Native acquisition](../proof/scratch_acquire.rs) supplies the same [owner](../proof/scratch_lease.rs), descriptor and NUL-free spelling used by [completion](../proof/public_producer.rs). [Placement](../src/process/launch.rs) adds only the fresh duplicate. [Destruction](../proof/command_drop.rs) derives survival through every callback and standard stream. Losing the stream choices, original ownership separation or caller preservation fails the [checks](./event-audit.md#process-and-descriptor-lifetime). | The original is a separate Rust owner. Returning caller destructors preserve its binding. Stable cleanup begins when that operation observes the current namespace. |
| The parent drops the original callbacks in order, even after rejection. | The [registration law](../src/process/launch.rs) carries the supplied prefix and the [actual snapshot](../src/files/inheritance.rs) through spawn. The [public return law](../proof/native_parent.rs) connects the resulting command to [destruction](../proof/command_drop.rs). The sole private owner closes before the stdio suffix. Skipping this close, sharing the private duplicate or undercounting a later staged occurrence fails. | Rust supplies returning destructor behavior, initialized slice order and an atomic count covering each remaining staged occurrence. External owners can change between drops. |
| A visited hook is a call to the selected closure. | The [common callback visitor](../proof/native_parent.rs) checks the actual append with that key, ordinal, result and before/after image. Skipping, doubling or changing the index or key fails. | User code supplies the individual call's effects, whole error and control flow. |
| Only an admitted artifact reaches the supplied editor. The public result determines its reply. | [Generated files and direct producers](../proof/public_producer_direct.rs) and [both publication routes](../proof/public_publication.rs) carry the [actual callback](../nix/public-values.nix) through [the descriptor receipt](../proof/native_publication_io.rs). Skipping the call, substituting its result, misclassifying a sync or letting cleanup failure erase an editor success fails. | Returning closure with a stated postcondition, stable borrowed slot, corresponding backing at admission and the caller's own effects. The closure may replace its argument. |
| Failure of an output operation retains its stage and cause. | [Publication](../src/output/publication.rs) and [direct cleanup](../src/files/direct.rs) each prove `failure_attribution` over every returning trace. Swapping sync and editor failures, dropping a lookup error or refusing cleanup solely because the size changed fails. | Stable binding between authorization and unlink or rename, Linux effects and caller editor behavior. |
| A transferred command carries the prepared words and owners, including repetitions. | [Direct forwarding](../proof/public_exec.rs) and [supervised submission](../proof/public_producer.rs) use the same [prepared Tool](../proof/tool_values.rs). [Child installation](../proof/launch_channel.rs) covers a trailing optional scratch lease. Selecting that lease as the prepared argument batch, removing an owner or changing argv[0] fails. [GNU replay](../proof/response_walker.rs) uses the exact public rewrite result and the installed child's reads. | Matching fork observations for supervision and live bindings at each flag call. A later arbitrary callback must preserve the selected slot and its flag. Expansion requires direct vendor transfer, stable reopened contents and the specified grammar. |
| A child stops at the failing operation. | [Setup](../proof/child_setup.rs) retains each [process group reply](../proof/native_group.rs). The [fork child](../proof/launch_channel.rs) joins that prefix, one [SIGPIPE reset](../proof/native_invocation.rs), callbacks and lookup to termination and any sent packet. Changing the packet and reported errno together, or repeating a successful reset, fails. | The child actors denote the same fork, installed libc and current task. A private channel can close without a packet. |
| A cleanup wait stops at its first decisive reply. | [Reaping](../proof/native_wait.rs) admits only interruptions and nonterminal words before the [reported reply](../src/process/reap.rs). Discarding the first wait fails. [Blocking receive](../proof/native_delivery.rs) requires [service under weak fairness](../src/process/wake.rs). | Exclusive wait and signal consumption, eventual waitability and notification, finite interruptions, fair service and resumption after stops. |
| An anonymous writer and its retained copy occupy fresh slots. | [Public helpers](../proof/public_files.rs) and [staging](../src/files/staged.rs) compose the [actual creation and duplication](../proof/response_stage.rs). Assuming the returned writer was already open or silently creating a second writer fails verification. | Fresh Linux open descriptions, truthful write replies and exclusive slot ownership. |
| The selected redirections and supervisor survive built-in child setup. | [Preparation](../proof/native_pipes.rs) fixes the sources in the [fork origin](../proof/launch_channel.rs). Substituting another live null writer fails at child entry. Altering the evidence with it fails the installed-stream law. Replacing the parent PID, saved mask or action fails the [session](../proof/native_parent.rs), even for a child that reports a launch failure. | Parent and child share the same fork observation of cloned memory and descriptor bindings. Arbitrary hooks may replace descriptors. |
| Failed lease attachment reports the original error and skips spawn. | [Lease duplication](../proof/response_stage.rs) and [parent release](../proof/native_parent.rs) join one fresh request to [the report](../src/process/launch.rs). Omitting the request or replacing its error with the pipe diagnostic fails. [Native exhaustion](../nix/tests/descriptor_effects.py) checks the public result. | Linux duplicate and descriptor-table semantics and exclusive ownership. |
| Empty input skips classification. A nonempty option has its exact name and lookahead. | [`option_group`](../src/response/option.rs) returns the decision, the original rejection or the borrowed name with no conversion to text. Calling on empty input, losing either form of empty operand, replacing the name or relabeling a classifier error fails. | The classifier supplies its own reply and must admit the indicated arguments. The caller chooses how to present the failure. |
| The ELF edit plan is for the requested name. | [Both public adapters](../proof/elf_wire_admission.rs) relate the original image, policy, reservation budget and admitted table values to the [planner](../src/artifact/elf.rs). Substituting an empty name fails on both paths. [The long-name fixture](../src/tests.rs) distinguishes the selected bytes. | Stable input outside the edit, truthful typed borrows and allocation replies. The parser remains `object`. |

Use this section to track changes in proof scope. For each boundary, record
the public behavior, the evidence that checks it, and what remains open.
Whole-program coverage requires a checked refinement for each supported public
entry point through the operations it actually calls. For each dependency,
record the remaining primitive contract and the assumptions that make it
applicable. Success, failure, visible prefixes and conditional progress need
their own claims. Kani's bounded families and native trials provide separate
evidence for the concrete adapters.
When closing an item, link the executable proof or fixture and record which
deliberately wrong behavior it catches in the [event audit](./event-audit.md).
The [December boundary investigation](#boundary-investigation-december-2026)
records earlier proof results, Linux experiments and consumer findings.
The flake runs Verus, Kani, and native tests. Its Kani gate requires every listed harness, including proofs without cover statements, and checks each named outcome in its own harness on both architectures. [Harness inventory](../nix/kani-cases.json) · [Receipt checker](../nix/kani-results.jq) The per-revision Kani receipts identify the checked scope. The source set keeps all production modules and selects the Kani roots, their imported Rust modules, C models and shared oracles. New imports must be present in this set to compile. [Check definitions](../flake.nix) · [Kani gate](../nix/proof.nix)

| Boundary | Checked connection | Premises and limits |
| --- | --- | --- |
| Signal receipt, child wait and exit | The report retains the primary outcome, any unrestored job-control disposition, direct-child cleanup evidence, and each final restoration result. The detailed output APIs retain that report when completion is skipped. Kani runs the Rust signal and exit adapters against modeled libc calls. For all three job-control stop signals it checks the singleton mask, action restoration, cleanup attempts and both public error fields. [Stop ABI](../proof/signal_stop.rs) A live Linux wait trace checks the vendor PID, flags, retry after interruption and exit status. Verus follows the pinned libc receive paths to Linux and connects a terminal wait to the returning wrapper's exit byte. At [public status propagation](../proof/native_exit_signal.rs), a fatal delivery ends the request history without a byte. [The driver](../nix/native-delivery.nix) preserves the production admission test. A pending SIGUSR1 distinguishes termination at unblock from a later self-send. [ABI checks](../proof/sigwaitinfo.rs) · [Exit checks](../proof/exit_status.rs) · [Wait trace](../nix/tests/process_lifecycle.py) · [Composition proof](../proof/lib.rs) | Kernel delivery, scheduling and exclusive reaping remain environmental assumptions. [Setup and restoration](../proof/signal_restore.rs) |
| Descriptors and response owners | Verus checks ownership and flag operations for arbitrary collection lengths. With stable bindings and initially private descriptors, a successful restoration recovers the exact descriptor table even after partial enabling. Kani checks concrete Rust reference counts for bounded hooks and public rewrites. At the native response storage entry it checks that a short write either completes and publishes the relocated owner or fails and releases the unpublished slot. [Response storage](../proof/response_storage.rs) The Linux fixture traces memfd creation, duplication and flag changes, including cleanup after failure. [Descriptor fixture](../nix/tests/descriptor_effects.py) · [Response owners](../proof/response_owners.rs) | Rust and Linux supply hook invocation, fork isolation and slot lifetime across exec. For matching successful file reads, an induction relates recursive visits to the pinned GNU expander’s token sequence. Vendor lookup, custom syntax and arbitrary user callbacks retain their own obligations. [Recursive correspondence](../proof/gnu_expansion.rs) [Lexer correspondence](../proof/tujob_gnu.rs) |
| Artifact writes, direct edits, publication and scratch | The [public producer](../proof/public_producer.rs) uses the [native parent](../proof/native_parent.rs) to derive the launch, original command, lease, wait and retirement report. Clean zero permits completion. A [direct edit](../src/files/direct.rs) separates its original failure from cleanup. [Publication](../proof/public_publication.rs) distinguishes known noninstallation, uncertain rename, visible installation with uncertain durability and durable success, preserving the separate staging close result. Kani also checks the [runner](../proof/producer_runner.rs) with a symbolic launch result. [Linux trace](../nix/tests/producer_effects.py) | Linux supplies the replies. Direct unlink and replacement of an existing destination require stable bindings. Create-only rename enforces absence. Durability requires storage to honor the file and destination directory syncs. |
| Standalone generated output | The initial pathname lookup supplies the stored version. The public edit and byte rewrite pass the same path and callback to the direct driver. Each actual edit event has an admission witness for its exact descriptor and size. After admission, append-mode inspection or snapshot failure invokes no byte callback. Successful reading invokes the supplied returning callback on the exact bytes, including malformed UTF-8. Its observed reply determines the byte effects, cleanup and final report. The error source borrows the primary cause and display retains a failed cleanup separately. [Byte refinement](../proof/generated_file.rs) · [Native owner and callback](../proof/public_producer_direct.rs) · [Source binding](../nix/public-values.nix) · [Controls](./event-audit.md#files-and-byte-processing) | Stable namespace and admitted descriptor observations, length/content/status through I/O, and a returning callback respecting that stability. Native pread, resize and positioned write supply the physical effects. Linux pathname and metadata operations, Unicode classification, diagnostic writer effects, nested I/O error text, allocation and unwinding supply the primitive contracts. |
| Scratch lock ownership | Explicit release and Drop take one lease and use the same cleanup driver. Reopening `.` relative to the live directory yields the same directory identity and a fresh close-on-exec open file description. The old slot is retired before the exclusive nonblocking probe, including when reopening fails. The reopened owner supplies both flock and descriptor status. The path identity is sampled without following the final component, and its exact spelling and the current physical state reach recursive removal after a match. Every returning cleanup retires the reopened slot. A second release has no effects. Moving the original close after cleanup fails the release admission proof. [Effect law](io-model.md#scratch-directory-contents) · [Native refinement](../proof/scratch_lease.rs) · [Public release and Drop](../proof/scratch_public.rs) · [Linux fixtures](../src/scratch.rs) | Linux supplies returning descriptor allocation and close, identity snapshots for the same slot and naming scope, and the conflicting holder at the instant of flock. The descriptor identity status is modeled as one native snapshot of the live slot. Release records the exact Rustix openat retries and OwnedFd closes in the shared physical descriptor history. The shared driver and both public release paths carry the earlier observations and their measured descriptor cuts through every returning result. With no owned lease, Drop returns the same native state. Removing the open or close history guarantee fails the shared driver proof. Open and both close sites preserve the namespace and DIR ownership frame. A mutation that changes the held-directory spelling from `.` to `..` fails the reopen contract. The close cut starts at the libc call after any optional Rust I/O-safety precheck. The acquisition open and its candidate-discard path retain their separate result and retirement projections. Stable ownership of the reopened description and stable path binding delimit the lock and recursive removal guarantee. [openat(2)](https://man7.org/linux/man-pages/man2/openat.2.html) · [flock(2)](https://man7.org/linux/man-pages/man2/flock.2.html) |
| Scratch acquisition and preparation | Both [constructors](../proof/scratch_public.rs) pass the anchored spelling to one [Linux actor](../proof/scratch_acquire.rs). Its mkdir reply distinguishes a creation error from a subsequent missing open. A successful open starts status, exclusive lock, status and binding checks on that candidate. [Acquisition](../src/scratch/acquire.rs) closes a rejected candidate and transfers only the accepted one. [Preparation](../src/scratch/prepare.rs) derives its child map from the retained procfs root. Each observed name selects the same joined child for type checking and removal. Partial removals preserve other bindings. The first I/O error ends preparation. Even failed inspection of a freshly created marker consumes the marker descriptor and can leave the marker in place. Changing a spelling, mode or errno, repeating mkdir, skipping the lock, retrying a stable candidate or dropping marker checks fails. | [The local creation law](../proof/native_mkdir.rs) applies at the creation reply when the parent and name meet its conditions. Later rebinding is possible. Conditional return needs finitely many lost bindings, returning lock and descriptor operations, cooperating lockers and [stable traversal](./io-model.md#scratch-directory-contents) of disjoint subtrees. Linux supplies the observed directory records and metadata. Libc allocates the stream. Rust runs the stated drops. |
| Scratch recursive removal | Scratch release and Drop pass the exact spelling, locked descriptor and physical state from authorization into the pinned Rust named traversal. The traversal performs its own initial no-follow status before its first removal operation. Its returned report uses the subtree derived from the ordered unlink effects. A read error ends its level, including `ENOENT`. An `ENOENT` returned by a child action allows the parent to continue. Only exhaustion licenses the final parent-relative `AT_REMOVEDIR`. For finite nested calls, the proof derives the exact order, descriptor, raw name and reply of primitive removals. Every intermediate state preserves entries outside the target. Success leaves no reachable entry below or at the target. Failure can leave a partially removed subtree. A checked two-level example loses a file before a child iterator's I/O failure reaches the caller. Omitting that child's effects or returning it under the wrong parent descriptor fails verification. [Native release and per-level errors](../proof/scratch_remove.rs) · [Call composition and namespace effects](../proof/scratch_tree.rs) · [Pinned source binding](../nix/scratch-lease.nix) | The top-level removal is connected to the public report. The pinned walker recurses through returning native unlink calls. The chronological log carries the observed descriptor-relative request, errno, selected native key and before/after entries through every completed and failed frame. The ordered state samples follow from these observations. The directory stream opens, adopts and closes on the same physical table, including iterator and child failures. The linked walker derives the coordinate of each observed native key from its matching root spelling or live directory binding and the exact native component. At each prefix the law projects reachable entries from the initial layout and the ordered native operations. The recursive driver uses the checked native open, fdopendir, cursor and destructor on the same physical descriptor and DIR allocation maps as removal. The open parent supplies one remaining lookup even at maximum height. A buffered name can already be absent. The unread suffix shrinks on every positive record, including skipped dots. Native observations require C-representable paths, stable descriptor and entry bindings, component-valued Linux directory names, a stable non-aliased layout of finite height, finite stream enumeration, normally returning stream destruction, and the local effect of each unlink/rmdir. Scratch release uses its existing native actor across both pathname observations and the recursive traversal. Other publication and preparation cleanup paths have separate obligations. Under those premises a successful unlink, or `ENOENT` for its target, leaves that entry absent. The namespace is reachable through its parent directory. Concurrent rebinding, external namespace mutations, remote filesystems with different removal semantics, and exceptional stream destruction lie outside the state claim. |
| Native no-follow status | The pinned GNU and musl Rust pathname and directory-entry status calls preserve the exact no-follow operands and errno. GNU entry metadata uses the descriptor field of its live `DIR` allocation and the raw name. Musl uses the retained root and name from that entry. The GNU `statx` request, relaxed availability samples, NULL probe, glibc ENOSYS emulation and Rust fallback have exact ordered traces. The legacy request is `newfstatat` on aarch64 and on GNU x86_64, and `lstat` for musl x86_64. [Native status refinement](../proof/native_path_status.rs) · [Pinned sources](../nix/native-path-status.nix) | The kernel supplies initialized metadata fields on success and the returned errno on failure. GNU weak binding selects the pinned symbol or the direct syscall branch. The Rust atomic runtime supplies the availability observations. The shared physical named-removal actor dispatches through this leaf. Acquisition samples its exact anchored pathname on the same native actor that preparation then uses for marker and directory-entry status. The named sample projects only `ENOENT` to absence and preserves other errno. Both acquisition descriptor samples around flock use the same owner that opened the candidate slot and the shared pinned [descriptor status leaf](../proof/native_fd_status.rs). The Linux identity-snapshot premise ties a successful status of that live slot to the candidate inode. Each sample preserves the owner’s physical frame and reports the status fields or exact errno. Mapping all descriptor status errors to `ENOENT` fails the extracted metadata projection. Changing the acquisition lookup to `.` fails the exact pathname receipt law. Changing the GNU entry query from the live descriptor to the current working directory fails the exact entry receipt law. |
| Scratch descriptor metadata | The pinned Rust `File::metadata` uses its live descriptor. GNU tries its shared `statx` schedule with the empty C string, `AT_EMPTY_PATH`, and mask 0xfff. A legacy fallback uses the same descriptor. Static musl uses the pinned legacy path and its conditional `F_GETFD`, empty-path, and procfs branches. Verus ties the device and inode to one initialized record and preserves the slot and canonical descriptor history. [Descriptor status](../proof/native_fd_status.rs) · [Pinned Rust status](../nix/native-path-status.nix) · [Legacy status](../proof/native_directory_stat.rs) | Linux supplies initialized success fields, returned errnos and stable descriptor identity. The rare musl procfs fallback needs a working `/proc/self/fd` binding to the same descriptor. The GNU weak symbol and relaxed cache use the existing runtime contracts. |
| Standalone scratch directory and identifier | `acquire` selects `.tool-wrapper`. Both constructors sample the effective UID with the pinned Linux raw Rustix opcode and return the same prepared, locked handle and path exposed by the public accessors. Invalid markers or failed anchoring retain the supplied spelling. Later failures carry the anchored spelling and original reason. The native anchor applies the pinned Unix absolute-path routine to the validated final component. Absolute and rejected spellings leave the working-directory observer untouched. A relative spelling uses the shared native `getcwd` adapter for the same libc and architecture as acquisition, carrying its raw capture and GNU fallback through the constructor. The independent release port preserves the stored path bytes for its binding lookup and recursive removal. Explicit release returns its cleanup report and leaves its destructor silent. Automatic cleanup attempts one stderr diagnostic only for a failed removal, with the corresponding path and error. The acquisition error exposes its original I/O cause. For any number of byte fields, the public `StableId` methods produce the 16 lowercase hexadecimal digits of wrapping FNV-1a over every field, including its terminal NUL. A different default marker, a changed public rejection, or reporting the wrong cleanup case fails Verus. [Public contracts](../proof/scratch_public.rs) · [Path coordinates](../proof/path_coordinates.rs) · [Stable identifier](../src/scratch/stable_id.rs) | The kernel supplies the effective UID, cwd and filesystem replies. The pinned `DirBuilder` rejects an embedded NUL before any mkdir syscall and keeps that Rust invalid-input error distinct from an OS errno. The verified native constructor preserves the anchored spelling on this failure. Rust supplies Unicode classification, operating-system error formatting and the stderr write outcome. A write can fail after a partial diagnostic. Automatic cleanup requires the destructor to run. FNV does not guarantee uniqueness and embedded NULs can give distinct field sequences the same input stream. |
| ELF, archives and arithmetic | Verus checks admission, row coordinates, cache capacity and edit footprints. The exact-read and cache proofs carry the successful reservation's base and the selected displacement through the pinned typed borrow. Pinned NEON, SSE2 and AVX2 searches and atomic dispatch satisfy first-match semantics under the instruction, pointer and CPU observation contracts. [Arithmetic inventory](#index-and-arithmetic-safety) · [ELF admission](../proof/elf_wire_admission.rs) · [Search](../proof/archive_search.rs) | The proof uses Rust allocation and reference premises and the modeled Linux positioned-read outcomes. The thin layout checker and pinned object parser differ on some malformed size fields. [Native boundary matrix](#remaining-proof-obligations) |
| Byte and argument values | Ordered edits denote exact splices. Normalization leaves no store-hash candidate, so applying it twice preserves the first result. Joining encoded path maps composes their lookup functions. [Client laws](../proof/lib.rs) · [Path rule composition](../src/path_prefix_map/remap.rs) · [Counterexamples](./event-audit.md#value-and-composition-laws) | Successful allocation, the callers’ intended span selections and each vendor’s interpretation remain premises. |
| Startup, installer and consumers | [Packaged entry](../proof/exec_runtime.rs) connects the linked capture and runtime checks to successful transfer, a fatal prefix, or the application byte and [shutdown](../proof/static_exit.rs). The [library entry](../proof/library_entry.rs) uses the callback and a live reporting lock. [Installer checks](../nix/tests/install-adjacent-wrapper.sh) cover atomic exchange and both directory syncs. Tujob has a pinned GNU lexer comparison. The CUDA wrappers have [vendor regressions](./simplification.md#native-effects-and-the-two-consumers) for response separators and quoted environment flags. | Linux supplies process replacement and the observed signal and descriptor effects. Shutdown progress needs returning runtime operations. Installer durability depends on the filesystem. Each consumer supplies its callback and vendor grammar. |

File, scratch and response diagnostics share one quoted path spelling. The
production closure calls pinned Rust's Unix Path, OsStr and byte Debug
implementations on the original bytes. Verus checks the opening and closing
quotes, the ordered valid and malformed runs, uppercase escapes for invalid
bytes, and the exact formatter failure and accepted prefix. Rust supplies the
UTF-8 partitions, per-scalar Unicode escapes and primitive writer effects.
Nested OS error text still follows its formatter's contract.
[Path refinement](../proof/quoted_path.rs) · [Source binding](../nix/native-diagnostic.nix) · [Native prefix control](../src/files.rs)

The scratch diagnostic adapter takes the original stored path, removal
report and parent state at the post-cleanup cut. The extracted destructor
branch keeps the parent unchanged for every report except `RemovalFailed`.
A returning diagnostic borrows the parent's live stderr facet and uses
its descriptor 2 and open-file description. The shared quoted path proof
establishes the concatenated path bytes. The pinned formatter contracts
supply the fragment boundaries and the `Display` bytes for the original
errno. The shared writer accounts for accepted prefixes, suppressed
`EBADF`, and nonreturn on an unblocked default `SIGPIPE`. The public
`run_then` completion proof and the standalone public destructor supply
the same actor and original report directly from the release attempt. The
writer uses the descriptor table at that cut without requiring a fork
history for standalone use. Explicit release empties the lease before the
same destructor runs, so it adds no warning and no descriptor observations.
The completion proof retains the prior history through any later callback.
A live injected `EIO` check retained the escaped path and original errno
and observed both descriptor closes before the first diagnostic write.
Successful removal was silent. [Scratch adapter](../proof/scratch_diagnostic.rs) · [Source binding](../nix/native-diagnostic.nix) · [Native writer](../proof/native_diagnostic.rs)

The directory alias, special-file and regular-input APIs use one followed
status observation. The exact pinned Rustix request uses live CWD, no flags,
the caller's raw pathname and the target ABI's `newfstatat`. The native
adapter returns the corresponding mode and device/inode tuple or original
errno. An embedded NUL yields `EINVAL` locally. The alias check stops at its
first failed observation. Its two successful requests inspect `.` and the
nominated path, in that order. The special-file predicate maps a failed
observation to false and the regular-input path retains the errno. Linux
supplies pathname, permission and status outcomes. Stable cwd and namespace
bindings are required when treating two identity samples as a persistent
alias. The no-follow mutation fails the native request theorem and a
regression using symlinks, dangling names and malformed filename bytes.
[Native status](../proof/native_direct_output.rs) · [Public routing](../proof/public_files.rs) · [Source binding](../nix/native-commit.nix)

CLI completion, direct editing and staged publication use the same verified
producer gate. It returns the original report when the wait word or signal
restoration withholds permission to run the callback. The returning CLI
projects that report after the gate releases its resources. Kani runs the
gate and CLI projection with symbolic wait words and restore results.
Direct editing and publication derive their executable driver and
trace relation from the same sequence of requests. The independent caller
theorems require direct editing to retain the edited descriptor during unlink
and publication to retain the original error and operation.
The Linux fault fixture distinguishes artifact preparation, editor failure,
close failure, file sync, rename and directory sync. Verus rejected a mutation
that authorized cleanup by comparing the new pathname identity with itself.
[Producer gate](../src/process/producer.rs)
· [Lifecycle harness](../proof/completion_kani.rs) · [Caller laws](../proof/lib.rs)
· [Fault fixture](../nix/tests/producer_effects.py)
· [Independent mutation checks](./event-audit.md#value-and-composition-laws)

The shared artifact admission checks the descriptor metadata and status flags
in order. Direct and staged editors use the same verified entry to prove that
preparation errors end before any callback and successful preparation invokes
the exact editor on the retained descriptor at its authorized length. The
native adapter supplies `File::metadata`, `F_GETFL` and invocation of the
Rust closure on the constructed artifact. Their descriptor observations and
the stability of the editing environment remain premises. The changed-length
regressions distinguish preparation failure from an editor failure that could
trigger cleanup. [Admission law and driver](../src/artifact/admission.rs) ·
[Native adapter](../src/artifact.rs) · [Direct edit regression](../src/files.rs)

The public artifact constructor now projects that admission law over the
LP64 Rustix `fstat` mode and size and `F_GETFL` observations of the same
open descriptor. Verus follows the public memory and file write branches.
A rejected extent leaves the file untouched. The observed append flag or
flag error stops before positioned writes. An accepted write inherits the
exact positioned-write result and prefix on the original descriptor.
The public rewrite checks edit mode before its snapshot or editor, then
derives its read, optional resize, and write sequence from the editor's
decision. The native backing must witness that sequence on contiguous
states. The snapshot uses the exact allocation and positioned-read result.
Resize and write must each report the flag check failure or the subsequent
operation's own result. The native resize proof checks the signed length conversion,
every repeated `ftruncate64` operand and the first terminal error. A
subsequent write failure retains a successful resize and updates the
artifact's length. File descriptor bindings and status remain stable by
premise. The kernel supplies the primitive metadata, flag, truncate,
positioned-read and positioned-write observations.
[Public artifact adapter](../proof/native_artifact.rs) · [Native source binding](../nix/artifact-mutation.nix) · [Artifact law](./design.md#artifact-file-mutation)

The production publication adapter has bounded Kani checks at the filesystem
library calls. They exercise a symbolic directory descriptor, byte spellings
and every Linux errno from 1 through 4095. The destination recheck preserves
its directory and basename, does not follow the final symlink, and treats only
`ENOENT` as absence. The rename uses the original source, that directory and
basename, and uses `RENAME_NOREPLACE` in create mode. Sync retains the supplied
descriptor and error. The independent publication law composes these choices
with the ordered protocol. The lookup and rename checks bound the basename to
one byte and the source to an absolute one-byte component. Linux traces check
the dependency calls on real paths. [Native adapter checks](../proof/native_publication.rs)
· [Publication law](../src/output/publication.rs) · [Linux trace](../nix/tests/producer_effects.py)

The public publication branches preserve the reservation owner and its child
path through construction, inspection, and commit. The proof checks
`PendingOutput::publish` and the `Tool::publish_output` dispatch with the
same ordered publication and producer laws. After the publication observations
the consuming proof calls the pinned `TempDir::close` on the same owner and
preserves its result in the cleanup field. Compiled scopes for both panic
strategies check that a builder error explicitly closes that owner and that
both supervision discard branches pass the same retained callback to the
adapter that closes it. Completion preserves the identity of
that callback through discard and any subsequent scratch release. The
native rejection fixture observes the retained name from the uncalled
editor's destructor after both a nonzero exit and a signal. In each case
the staging directory has already been removed.
[Drop-order fixture](../src/process/tests.rs) The owner passes its exact
pathname to the shared named removal. The same concrete traversal implements
that interface for the locked scratch lease and staged-directory retirement. A stable resolved binding confines
removals to the admitted subtree. A failed removal can leave a prefix of
the allowed unlinks, with any remaining entries drawn from the original.
The primary publication or producer result survives cleanup failure. The
native fixture makes a populated staging directory read-only during command
construction and observes both the original builder error and the separate
permission error. Before reservation succeeds, the report has no cleanup attempt.
A public fixture moves the reservation aside, installs a symlink in its
place and verifies that drop removes the link while keeping its target
and the moved reservation. [Retained pathname fixture](../src/output/tests.rs)
Each invoked builder and editor follows its own
call contract. The error formatting proof preserves the knowledge label,
operation label, and original cause, stopping after the first formatter
failure. `Error::source` borrows the original error.
[Public proof](../proof/public_publication.rs) · [Cleanup adapter](../proof/native_reservation.rs)
· [Compiled drop check](../nix/tests/editor-unwind.py) · [Public fixtures](../src/output/tests.rs)

The native publication proof also checks the returning paths on both
supported Linux ABIs for arbitrary admitted pathname bytes. The parent
open uses `openat(AT_FDCWD, …)` on aarch64 and `open(…)` on x86-64,
selects the architecture's read-only directory, nonblocking, close-on-exec
and large-file flags, and adopts the returned descriptor into the file.
Each interrupted open repeats the original operands. The rename chooses a single `renameat` or `renameat2(RENAME_NOREPLACE)` with
the original source, destination descriptor and basename. Both syncs
retain the supplied descriptor across retries and preserve the first
non-interrupted reply through the pinned std and musl branches. Verus proves
termination of the extracted open and sync loops when each syscall returns
and the unchanged request encounters finitely many consecutive `EINTR`
replies. Each such reply decreases a ghost bound for that exact request.
A source mutation that continues before the close-on-exec open leaves the
trace unchanged and fails the decrease check. The proof checks conversion of every admitted raw Linux result, including
all error numbers from 1 through 4095. A native trace injects `EINTR` at the
staged file and directory syncs and observes each retry on the same descriptor.
Removing `O_DIRECTORY` or `RENAME_NOREPLACE`, or suppressing a sync error,
fails verification. The proof assumes the Rustix raw backend, live handle
and C-string contracts, and the kernel's effects on the namespace and
stable storage. [Native syscall refinement](../proof/native_commit.rs)
· [Pinned branches](../nix/native-commit.nix) · [Producer fixture](../nix/tests/producer_effects.py)

The concrete pending publication and producer entries derive publication
events from contiguous spans of the same Linux history. The staged open supplies the
original path and read/write, no-follow, no-ctty, nonblocking, close-on-exec
and large-file flags. Removing the no-follow flag from the production
staged open fails its syscall-history postcondition. Descriptor stat and
the staged pathname recheck derive their metadata from the shared Linux reply. Artifact admission
observes fstat and F_GETFL on that same descriptor and authorizes the
returning editor only for the accepted initial length. The trace records
where its own operations finish and the caller's editor starts.

The post-edit source-linked checks use the basename and the parent open's
returned descriptor. The final no-follow stat classifies the original
mode and distinguishes only ENOENT as absence. The exact operands
connect the terminal parent-open result, the final destination check, any
rename and every directory-sync attempt to the same live descriptor.
Embedded NUL in a requested path gives EINVAL at C-string conversion
before any syscall for that step. The pathname must keep identifying the
edited inode through rename. Linux supplies descriptor identity and
effects on the namespace and stable storage. The callback supplies its
own behavior after admission.
[Public entry](../proof/public_publication.rs) · [Native trace refinement](../proof/native_publication_io.rs)
· [Source binding](../nix/native-commit.nix) · [Symlink recheck regression](../src/output/tests.rs)

The compiler gate follows each successful open through its result
adapter, checks the actual returning Rust scope, and pins the
`File`–`OwnedFd` destructor. Verus links that scope to the production
syscalls on the shared slot map. It uses the Linux table at cuts in the
same native history. A successful open assigns a fresh description to a
vacant slot. The staged owner keeps its description through admission,
the returning editor and all subsequent calls. The parent owner keeps
its description through lookup, rename and every subsequent sync attempt.
A close leaves aliases and every other slot alone. GNU and musl
both use the original descriptor in the returning libc sync and close
routes. Each published report has already been selected by the time
that scope drops its acquired owners in reverse order. The two public
entries retire those slots before returning past the outer reservation.
The returning close premise releases a live slot on any late error and
the pinned destructor discards its reply. The callback must respect
the borrowed slot. The optional Rust library `F_GETFD` diagnostic is
pinned and projected out of the close trace. Closing the staging owner
before publication returns fails the compiler check.
Syncing the staged file after rename fails the parent-descriptor law and
the native trace's directory-sync check.
The native fixture injects `EINTR` into close and checks its single
attempt, position before staging-directory removal and preservation of the
original success, staged sync error, rename error or directory-sync error.
The publication receipt uses the descriptor map at the end of its close
scope. An append-only extension preserves the native calls, table samples
and retired-owner facts for that prefix, including when a later operation
reuses a retired slot. The source-linked `PendingOutput::publish` proof
moves that same physical actor into the retained owner's explicit close and
keeps the selected publication outcome. Its named lookup observes the
exact temporary pathname. A returning lookup error keeps its raw errno
in the cleanup receipt and reaches no unlink or directory-open phase. The
public error uses the dependency's path context and derived error kind. A
successful lookup goes to the shared named traversal on the same actor
and returns with the same descriptor and directory-allocation maps. The
proof assumes the publication cut's Linux slot sample and the traversal
view describe the same map. An admitted scope before the no-follow lookup
is enough for traversal because lookup preserves that physical frame and
returning context. The lookup-error case needs no traversal scope.
Allowing successful lookup to enter traversal without an admitted scope
fails the removal proof. The native retained-pathname fixture distinguishes
the current pathname binding from the directory created earlier.
Identification with the original reservation requires the separate stable
pathname premise.
The native destructor handles an unused pending owner without any
publication. The producer completion adapter refines the actual
`OutputCompletion::discard` call at both rejection branches of the shared gate.
Its staged owner uses the same named cleanup driver before the caller's editor
destructor. The gate's returning report identifies the discarded callback
and the exact cleanup receipt. The native completion proof feeds the
same physical actor into both branches of the source-linked producer
projection. On rejection, the original supervision report reaches
`ProducerReturned`, the publication trace stays empty, and closing the
staging owner precedes the uncalled editor's destructor. On authorization,
publication starts with the same native syscall prefix and sampled slot
tables, and the exact retained owner closes after publication descriptors
retire. The opening and cleanup drivers now derive their physical descriptor
map from the same history. The publication retirement cut determines the
map handed to cleanup. Cleanup status comes from that close in both branches. The producer
projection depends on the actor and report supplied at completion entry
and the caller's editor contract. The native parent proof now passes its
returned actor directly into the initial publication view. The projection
from that view's physical slots yields the descriptor table after command
destruction. The original report keeps both the wait result derived from
the native supervision stage and the recorded signal restoration. The
handoff also retains the inherited capture proof on launch and the ordered
command destruction report.
The source-linked reservation passes its exact staged child to the user's
builder. The pinned compiler constructs the original reservation error with
`NoOwner` before dropping the unused editor, scratch argument and builder
in that order. Public publication supplies `None` for scratch. The check
follows drop unwind cleanup and the corresponding unreachable panic-abort
edges. Moving the builder drop first, substituting the error, or recording
attempted cleanup fails the compiler check. On an ordinary return, the
adapter carries the unused builder value through the reservation failure
so it can account for both caller destructors in that order. Their live
effects are supplied by the caller and preserve prior observations.
The actual callback return
supplies its command or error and records a checkpoint in the native
chronology. The checkpoint preserves earlier receipt prefixes and descriptor
samples. The current table and namespace can change on either result.
A builder error passes that same actor to close the original staging owner,
reports the original `BuildProducerCommand` error, and keeps the close result
separate. This assumes a represented local cleanup lookup at the callback
cut. The compiler check follows the returning error past cleanup and
through the unused editor's destructor. With unwind enabled, it follows
the builder's unwind edge through the retained stage and unused editor
drops, including termination on a second panic. It checks that the
builder's unwind edge is unreachable with panic abort. A
successful builder hands over its exact command, stage and actor. The
publication view moves the original path buffers and uses the pinned Rust
split to preserve the destination basename and the retained staging directory.
The native parent adapter consumes the command and capture using the actual
producer gate operands. Public publication selects no scratch lease and
disables launch diagnostics. The built-command theorem passes the original
stage and editor through native supervision and gives completion its exact
wait and signal report and the physical actor returned by command destruction.
The theorem covers decline and publication under the local lookup contract
at the relevant cleanup points and the correspondence between the runner's
descriptor table and the cleanup driver's physical map. From the start of
command destruction, the original samples survive completion and cleanup.
The proof follows the ordered flag updates, caller destructors, last-owner
closes and configured stdio closes. The optional Rust ownership probe is
projected to the consuming close under the live-descriptor premise.
The ordinary launch proof carries earlier physical descriptor samples through
the optional lease duplicate, guarded spawn, child peer release, signal
restoration and the returning publication driver. It composes with the
returning branches of the reservation and builder proofs. The signal and
wait actor ports preserve the parent descriptor frame and retain their own
signal and wait observations. The same physical history covers the temporary terminal owner and the
native group reads. The relative order with signals and waits still
requires a common process trace. [Parent adapter](../proof/native_parent.rs) ·
[Launch driver](../src/process/launch.rs)
The standard descriptor guard now retains earlier samples through each
pinned probe, placeholder allocation and destructor. Its returning close
consumes only the admitted slot, after the optional Rust ownership probe.
Probing a fixed slot or omitting the enabled diagnostic fails Verus. The
guard carries the same physical history through stdio and the fork
channel. At the observed fork cut the child inherits the recorded table.
The parent consumes both channel owners before Rust returns and restores
its standard reservations. On the musl fallback the same history records
the unmarked socket allocation and both actual flag replies. A private
writer with its flag still clear survives a successful child exec.
Atfork actions must preserve the full represented descriptor frame at
child birth and on parent return.
[Descriptor guard](../proof/native_stdio_guard.rs) ·
[Fork channel](../proof/launch_channel.rs)
A cleanup lookup error returns directly. On success the proof selects
the exact no-follow stat or statx reply supplying the returned metadata.
The stable local lookup contract identifies the current binding and its
directory classification in the same namespace map. The driver derives
traversal admission after that observation and can use a different binding
from the creation-time sample.
Replacing the declined producer report with an invalid-path
error fails the native completion theorem and the reservation result law
after authenticating the changed shipping source. Attributing the builder
error to directory creation fails the native rejection theorem.
Passing the destination to the builder instead of the staged child fails
both the native callback-operand proof and the producer result law.
Swapping the publication path buffers fails the operand-preservation law.
Forgetting the unused editor after closing the stage fails the compiler
check, as does moving its destructor before the retained stage on unwind.
Replacing a nonzero wait result with zero before publication fails
the native report handoff and the completion join. Removing the last-owner
close from the pinned Arc adapter fails the descriptor retirement law.
[Same-actor cleanup](../proof/public_publication.rs)
· [Native supervision return](../proof/native_parent.rs)
· [Exact lookup and drop](../proof/native_reservation.rs)
Inverting the source-extracted destructor's cleanup flag fails the
independent enabled and disabled cleanup obligations.
[Compiler gate](../nix/tests/editor-unwind.py) · [Pinned drop](../nix/native-commit.nix)
· [Native trace](../nix/tests/producer_effects.py)

The direct adapter shares one output-entry conversion with staged publication.
Kani checks the exact no-follow lookup, read/write nonblocking close-on-exec
open and inode inspection on the newly opened descriptor. A failed open
forwards its errno, an interrupted open can retry, and a failed descriptor
inspection releases the newly acquired slot. Unlink passes the original path
while the caller retains the open file. These checks use symbolic one-byte
pathnames, modeled metadata, and a bounded interrupted-open history. Linux
supplies the namespace and descriptor semantics, including the stable binding
required between lookup and unlink. [Native direct checks](../proof/native_direct.rs)
· [Output entry conversion](../src/file_identity.rs) · [Linux trace](../nix/tests/producer_effects.py)

Verus also checks the native direct adapter for arbitrary NUL-free pathname
bytes on the aarch64 and x86-64 Rustix raw routes. Lookup issues one
`newfstatat` with the original path, `AT_FDCWD` and `AT_SYMLINK_NOFOLLOW`.
The shared stat refinement also accepts a borrowed directory descriptor for
publication. `fstat` uses the exact opened file descriptor. The source
checks the field layout of both LP64 buffers and the projection of one
stat observation into regularity, device, inode, size, link count, modification
time and change time. Only `ENOENT` from lookup establishes absence. The open
retry loop preserves the original read/write, no-follow, no-controlling-terminal,
nonblocking and close-on-exec request until its first other result. A failed
`fstat` returns its errno and drops the new file through one close attempt.
Unlink submits the original pathname with flags zero and keeps the edited
descriptor borrowed. The GNU Linux fixture injects `EINTR` into the first
descriptor stat and observes release of the same slot before any editor,
unlink or retry. Removing `O_NOFOLLOW` or reading change time in place of
modification time fails verification. The proof assumes Rust's ownership and
drop rules, the libc close call, the C-string encoding contract, and the
kernel's returning observations and stable namespace where required.
[Direct refinement](../proof/native_direct_output.rs) · [Source binding](../nix/native-commit.nix)
· [Native trace](../nix/tests/producer_effects.py)

The publication reservation proves the original spelling is checked before
normalization. A directory-only spelling returns `NotPublished(InvalidPath)`
with no resolution, lookup, or creation. The public regression distinguishes
`out/` and `out/.` from a valid basename ending in dots.
[Reservation proof](../src/output/reservation.rs) · [Filesystem regression](../src/output/tests.rs)

Destination inspection uses the same raw pathname bytes through the pinned
Rustix short and allocated C-string paths. An embedded NUL returns the original
`EINVAL` before a stat request. The public fixture passes both sizes and
checks the reported operation, the raw error and the unchanged parent.
[Lookup refinement](../proof/native_publication_io.rs) · [Public fixture](../src/output/tests.rs)

Each returning reservation preserves the history and every earlier table
of the descriptor actor, including before cleanup on builder rejection.
The proof propagates this frame through the seed, retry loop, each mkdir
and both outcomes of the builder. A returned builder can change other
bindings. The cleanup view starts at the actual retained pathname.
[Reservation](../proof/native_reservation.rs) · [Builder](../proof/public_publication.rs)

The native directory adapter derives each staging candidate from the pinned
tempfile and fastrand sources. From every initial `u64` state the sampler
terminates and supplies an ASCII alphanumeric byte. The proof uses the
distance to an accepting state in the wrapping generator. It permits repeated
names. The compiled feature graph supplies a seed without tempfile's optional
`getrandom` reseeding. Allocation and seed acquisition must return. Replacing
an alphabet entry with `/` in the pinned source fails the alphabet proof.
[Generator refinement](../proof/reservation_names.rs) · [Pinned sources](../nix/native-reservation.nix)

Each attempt passes the requested parent, prefix and mode through Rust's
nonrecursive `DirBuilder` and the pinned GNU or musl `mkdir` path. The proof
checks arbitrary returning Linux histories. Only `EEXIST` and `EADDRINUSE`
retry. An immediate error keeps its cause and the attempted pathname, and
exhaustion reports the parent after 65,536 retryable failures. The retained
owner names the exact successful candidate. The native process gate injects
each retryable error and observes the next request, the private sibling mode
and the pathname supplied to the producer. A missing-parent fixture checks
the public error kind, contextual pathname, and tempfile's projection of the
inner kernel error into its display. Under the isolated local creation
contract, the last successful syscall inserts one fresh directory binding at
the returned scope's resolution of the candidate. The reservation proof
derives that binding from the actual owner's pathname and the raw request
for mode `0700`. Both the resolved name and its directory identity come
from the namespace used by traversal. A negative reply records the original
error and actual namespace samples. The creation-time binding is available
at reservation return. When the sampled frame admits the traversal layout,
the public constructor establishes that its staged pathname is admitted
by that same frame. Replacing the native mkdir operand with an unrelated
pathname fails the creation-effect postcondition. A later lookup supplies
the current binding after any callback effects or rebinding.
[Staging refinement](../proof/native_reservation.rs) · [Linux creation](../proof/native_mkdir.rs) · [Native process check](../nix/tests/producer_effects.py) · [Public error fixture](../src/output/tests.rs)

The source-linked `PendingOutput::new` constructor runs the native
reservation and returns its exact owner. Both public callers use the same
reservation body. It derives the destination bytes from the pinned absolute-path
operation and uses that pathname to determine the parent and basename.
The initial stat and exact stage creation replies determine the public
result. Rejected destination inspection cannot create a directory.
The native constructor and producer bind relative paths to the pinned
Rust and libc cwd sample for the reservation's exact target. The proof
retains that sample through the reservation, including the GNU fallback
and returning error. Absolute, empty and directory-only input makes no
cwd request. Introducing a cwd request on the directory-only rejection
branch fails the reservation law.
The returned owner and staged path derive from the successful native
creation, including when the original pathname starts with two slashes.
Returning the final destination from `PendingOutput::path` by storing it
in place of the staged pathname fails the constructor refinement.
[Constructor refinement](../proof/native_reservation.rs) · [Byte coordinates](../proof/path_coordinates.rs)

The pinned Unix path proof checks the production `absolute` and
`parent`/`file_name` calls for every admitted spelling. It derives the
original final component, the bytes of the initial lookup and the matching
parent and basename for the final directory-relative operations. Relative
paths use the exact returning cwd observation or its original error. The
proof accounts for repeated slashes, discarded `.`, retained `..`, and the
single-root parent of `//name`. Swapping the parent and basename in the
production adapter fails Verus. A native fixture follows a relative symlink
before `..` and confirms the rename reaches that directory. Linux supplies
cwd, component lookup, descriptor identity, permission and path-length
checks, and namespace stability.
[Coordinate refinement](../proof/path_coordinates.rs) · [Native fixture](../src/output/tests.rs)

The scratch spelling proof identifies the unique final ordinary component
after disregarding trailing separators. Its returned slice preserves every
earlier byte. A spelling without that component returns
`InvalidDirectoryPath` before lookup, locking or mutation. The acquisition
proof propagates the original typed result. The public fixture distinguishes
`work/.` and `work/..` from `work//`. Linux and Rust supply absolute-path
anchoring and earlier component resolution.
[Spelling and acquisition](../src/scratch/acquire.rs) · [Public fixture](../src/scratch.rs)

The pinned `/proc/self/exe` read loop checks each returning buffer against
the same stable target. It retries a full buffer, proves a finite number
of returning retries under successful allocation, checks the entire first
short reply, and passes through each exact error. The static Linux fixture
uses a path beyond 256 bytes and injects EIO into the second lookup. Command
setup also selects inherited environment and standard streams with no
pipe creation or environment override on this entry point.
[Link resolution](../proof/startup_path.rs) · [Command setup](../proof/command_runtime.rs)
· [Static fixture](../nix/tests/startup_hooks.py)

The Rust runtime proof uses the pinned startup repair and dispatch branches.
A returning or fatal repair prefix preserves each previously occupied slot
and its descriptor record. Every successful repair adds the lowest free
slot while a missing standard slot exists. A completed poll repair fills all
three slots, while the fallback can miss a slot when `F_GETFD` fails with a
different errno. Rust’s fallback calls its own two-argument `F_GETFD`.
At that pinned standard-library site, the platform ABI premise permits
the libc implementation to forward an unspecified third register value
that Linux ignores for `F_GETFD`. The wrapper’s separate capture and
reservation probes explicitly supply that word. The default startup
selection sets ignored SIGPIPE and
stores the argument coordinates before application dispatch. The runtime
failure cases prevent that dispatch. The linked gate binds the default
SIGPIPE operands in the two shipped images. The remaining primitive frame
for Rust's stack handler follows the pinned Linux-musl branch. It reads
page size and auxiliary signal stack size, can use a fresh anonymous stack
mapping with a guard, and queries or configures only SIGSEGV, SIGBUS and the
alternate signal stack. The musl main guard returns no address. These
operations assume valid nonoverlapping runtime and Linux entry storage.
[Startup proof](../proof/rust_startup.rs) · [Pinned source](../nix/rust-startup.sh)
· [Linked image](../nix/tests/linked-startup.rs)

For the x86-64 position-independent image, the linked check identifies the
unique relative relocation for each physical constructor slot. The composed
entry derives that slot's address and value from the corresponding CRT
write at the load bias, then runs the constructor loop on the resulting
words in physical order. Reusing the first relocation for every slot fails
the checked address equality. The capture target follows from the same relocation
as the loaded slot. Mapping the image and applying those writes before the
constructor loop rely on the checked CRT and loader frame.
[Relocation writes](../proof/musl_startup.rs) · [Composed entry](../proof/exec_runtime.rs)

Musl installs the original `envp` in its global environment cell. The
linked gate checks that Rust's `environ` symbol and musl's `__environ`
are that same cell and checks the store, load and kernel exec number in
each release image. The default `Command` captures no replacement array,
so its exec path passes the original environment pointer unchanged. Musl
reads PATH before selecting the direct path. The absolute vendor pathname
takes the branch where that value is unused. The combined static entry reads
the count at the original stack pointer. Its first argument slot follows that
word, and the environment begins after the argument slots and their terminal
null. Rust copies the bytes before the first NUL of each addressed argument.
The empty argument list selects the resolved basename. The CRT proof retains
the pointer actually stored in musl’s environment cell through the constructor
sequence. On successful exec Linux reads the pointer passed to it. The first
null slot and first NUL byte in each reached string uniquely determine which
environment bytes the vendor receives. Substituting the argument pointer at
the musl store or a different aligned pointer at exec fails verification.
The proof assumes a valid stable entry image, visible initialization and
truthful kernel reads. The native fixture distinguishes this law from an
environment map by using duplicate names, including repeated identical
entries, malformed spelling, arbitrary bytes and a zero-length vector.
[Physical word law](../proof/native_arguments.rs) · [Environment handoff](../proof/rust_environment.rs) · [Command setup](../proof/command_runtime.rs)
· [Raw fixture](../nix/tests/inherited-environment.py)

The returning library entry checks both invocation modes from the
production startup, tool construction, callback and report bodies. Its trace
preserves the original byte words, the launcher option split, the tool's
installed and vendor names, the empty input owners, the supplied callback
identity and its exact argument. A startup failure prevents the callback. An
error reaches one report with its original value and the applicable label,
then returns byte 1. Successful callbacks return the low eight bits and
make no startup report. The source-linked Unix argument copy reads the pointer
at each reached LP64 slot and copies the bytes preceding the first NUL at
that pointer. A null slot stops the sequence even when the count is larger.
A nonnull pointer to NUL contributes an empty word. The same captured
words determine launcher selection, the callback tool and any startup
report. Verus rejects reading slot zero repeatedly, retaining the string
terminator, discarding words before a null slot, and substituting GNU’s
environment pointer for its argument pointer. The Linux Rust main initializer
sets both argument coordinates on GNU and musl. GNU also provides the
initializer through its constructor array. The proof assumes completed
initialization visible to this reader, stable valid native memory, the C
`strlen` contract and successful allocation. Standalone resolution now uses the same native link session and pinned
Rust loop as the static executable. Every request names `/proc/self/exe`.
The log retains capacities and the initialized target prefix of each
successful call. A full buffer forces growth. The first error reads the
current errno and reaches the entry as that exact lookup failure.
A launcher reads no link. Inserting a lookup whose result is discarded
breaks the launcher's history on success and invalid input. This depends
on a stable link target below the allocation limit, returning libc
readlink and errno, and successful allocation. For arbitrary Unix path bytes the library relies on Rust's
`file_name` and `parent` views. The production path adapter now derives
launcher admission, the tool basename and directory from those same
views. The pinned Option combinators preserve the original path if
the name or parent is missing. Substituting an empty directory for
that fallback fails the location postcondition. [Lookup](../proof/startup_path.rs) · [Libc adapter](../proof/exec_runtime.rs)
The entry obtains a live stderr view at report time, after any callback.
Its single optional receipt identifies the label, original error, writer
before and after the attempt, and reply. The same fragment proof as the
CLI report checks the stderr prefix, suppressed writes and terminal
errors. The runtime supplies the live lock view, lossy label conversion,
Display and formatter fragments. Omitting the label from the formatter
input fails the native line postcondition. Callback
effects and nonreturning process prefixes remain environmental observations.
Verus rejects swapping launcher options with callback arguments, discarding
a resolved diagnostic label, and altering the successful status byte.
[Library entry](../proof/library_entry.rs) · [Native original words](../proof/native_arguments.rs) · [Pinned Unix and C-string source](../nix/original-arguments.sh) · [Entry source](../nix/library-entry.nix)

`RunReport::into_cli_status` checks the production projection of
original setup and supervisor errors, the restoration error after exact zero,
and the one launch diagnostic with the original failure and byte 127. A
terminal result uses the same wait word for its status or signal protocol.
Replacing it with zero fails Verus. The native exit adapter also proves
the fatal fallback rule for that word. The direct composition in
`command_status` uses the report and restored caller returned by
`Tool::run_command`. Launch failure takes the stderr writer from the
retired command's caller and passes the original error to the formatter.
A suppressed fragment requires a raw EBADF in that attempt. Reinserting
each failed write's unconsumed buffer at its EBADF reconstructs exactly
the requested diagnostic on success and a prefix on failure. Returning
success at the first suppressed error fails this law. A terminal
writer error requires a matching last errno or zero progress. Rust supplies
the Display bytes and fragment boundaries. The law assumes a returning
stderr lock and formatter and the Linux write contract. Changing the
literal prefix or inventing a suppressed fragment fails Verus.
[Native writes](../proof/native_diagnostic.rs) ·
[CLI projection](../proof/report_cli.rs) · [Source binding](../nix/report-cli.nix)

The [entry adapters](../nix/process-runtime.nix) projected as a single
call check the complete delimited body for original arguments, lookup,
caller state, labels, hooks and command construction. The [diagnostic
adapter](../nix/native-diagnostic.nix) checks the startup and exec write
sites around their extracted formatting operands. An extra argument or
a second startup write fails those checks. They assume the current Rust
source layout and name resolution.

The standalone entry derives a single invocation plan before command
construction. The pinned command and exec proofs consume that plan directly.
They check the same absolute vendor path, argument bytes, environment and
ordered caller-state hook for every returning prefix and transfer. This
derivation starts with the complete link bytes. The pinned Unix component
cursor returns the basename and parent under the installed-path law. That
result gives the adjacent absolute path and the fallback first argument.
Retaining one extra byte in the extracted parent cursor fails the independent
split law.
[Production plan](../src/process/command_words.rs) · [Installed path](../proof/startup_path.rs) · [Invocation composition](../proof/exec_runtime.rs)

The packaged overlay composes the same Linux process state through caller
capture, pinned Rust initialization, the `/proc/self/exe` read loop, SIGPIPE
reset, caller restoration and direct musl transfer. At successful transfer it
derives the adjacent vendor path, every argument byte, the ordered inherited
environment, and the open file descriptions that remain after the actual
descriptor flags are applied. The PID, working directory and blocked signal
set agree with ordinary process entry. Faithful startup probes additionally
give the original standard descriptor state and SIGPIPE disposition. Unexpected
probe errors take the documented captured-bit fallback. A failed hook keeps
its exact descriptor prefix. The wrapper’s capture and restoration
use one verified GNU and musl `fcntl` lowering, with numeric slots,
the exact command and value words, and thread-local errno on a failed
raw syscall. Replacing `FD_CLOEXEC` with zero in the restoration call
fails the refinement. [Libc flags refinement](../proof/native_fcntl.rs)
A successful packaged transfer reads the stored program and the words in
the pinned command's terminated argument array. It takes the inherited
environment address from the CRT. For the absolute vendor path, the
release-image gate checks the linked musl branch, its save and reload of
all three operands, the syscall number and the returning error call to
musl's errno conversion.
The source proof separates terminal transfer from a negative Linux return
and derives the same errno for the Rust overlay error. Substituting the
argument array for the environment register at the linked `execve` call
fails the gate even when both release and symbol-bearing images carry the
same mutation. The image theorem assumes truthful Linux replacement,
ordinary ABI calls and stack storage, and the existing loader contract.
[Packaged transfer](../proof/exec_runtime.rs) · [Linked operands](../nix/tests/linked-startup.rs)
The packaged result retains Rust initialization, the complete lookup history
and the attempted overlay prefix through shutdown. Fatal initialization
precludes lookup. A lookup error requires byte 1 with no overlay. The first
overlay error requires byte 127 and its original errno. Reclassifying either
as a fatal runtime poll error fails Verus. The [raw execve history](../proof/execvp.rs)
starts at process entry and extends through any returning diagnostic.
Failures in initialization, lookup, signal reset or a hook leave it unchanged.
Successful setup leads to one attempt at the absolute vendor path with
the selected argument bytes, original environment pointer and bytes, and
live process and descriptor state. The [Linux boundary](../proof/exec_runtime.rs)
observes the operands and reply on every call, including errors. Inserting
a retry after a negative return fails Verus in the raw adapter and in a
separate change to its caller. The proof covers both CRTs and
identifies the one matching the linked musl ABI using the same host index
as command supervision. Swapping the two target selections fails verification.
[Invocation proof](../proof/exec_runtime.rs) · [Linux target](../proof/native_task.rs)

The `caller_result` postcondition starts with the new observations.
An early CRT trap requires a failed
[thread pointer installation](../proof/musl_libc_setup.rs).
After thread setup the progress premise permits empty lookup and exec
histories and any initial standard streams. The proof establishes that
both histories grow. For each stream whose flag query ended in error, the
[restoration adapter](../proof/native_invocation.rs) records the ABI request
and signed Linux reply in slot order through the first failure. Each request
records how many SIGPIPE assignments preceded it, placing the hook after
reset and before any restoration of the ignored disposition. Zero marks
a live descriptor and `-EBADF` confirms an absent one. Either permits the
next request. A different negative reply ends setup with that errno.
A failed launch assignment of SIGPIPE supplies `SIG_ERR` and the error
read before reporting. Neither setup failure permits exec. A later
diagnostic guard may overwrite errno. Rust startup's own failed assignment
aborts without reading errno.

Every exec request carries the inherited environment and original argument
bytes, using the installed basename when no argument was supplied. Successful
transfer installs that request's image without shutdown.

The fixed and relocated CRT models supply both vector addresses from the same
initial stack. The checked constructor invokes caller capture at its exact
linked slot. The Rust argument getter uses the coordinates stored during
initialization, and the inherited-command branch passes the original
environment address to musl. The same process enters normal shutdown only
when the application returns a failure status. Successful replacement and
fatal Rust initialization take no returning-main exit path.
[Native restoration](../proof/native_invocation.rs) · [Overlay proof](../proof/exec_runtime.rs)

The two consumers choose their own projections. Tujob can run stock after an
ordinary probe failure when child accounting and caller signal state allow
another execution. The CUDA diagnostic probe can use output from an
unsuccessful discovery command. Its output-editing CLIs propagate the
vendor’s terminating signal. The consumer repositories own these policies
and their executable fixtures. [Tujob contract](https://github.com/ConnorBaker/nix-tujob/blob/main/docs/design/rust-port.md) · [Tujob probe fixtures](https://github.com/ConnorBaker/nix-tujob/blob/main/rust/tujob/tests/scan.rs) · [CUDA contract](https://github.com/ConnorBaker/nixpkgs/blob/cuda-tool-wrappers-rust-deps/pkgs/development/cuda-modules/wrapper/README.rust.md)

The returning packaged failures pass through the pinned Rust status
conversion and cleanup, musl's main return path and exit sequence, then
the Linux `exit_group` operands. The Verus theorem applies to every
returned byte. Once shutdown begins, the absence of an aborted or pending
step in the new history is equivalent to reaching normal termination.
An eligible reaper then gets wait word 256 after lookup failure or 32,512
after a returned overlay failure. With an
interrupted or pending cleanup the theorem
retains its ordered prefix and the application's PID, diagnostic, lookup,
SIGPIPE and exec observations. The same history is visible on completed
shutdown. The linked empty exit-handler stub cannot account for a failed
cleanup under ordinary execution. The linked release checks the executable
status operands, finalizer traversal, empty exit-handler stub, and group
syscall on aarch64 and x86-64. Linux fixtures distinguish a startup failure
and an exec failure from a runtime abort before main dispatch. Successful
exec transfers control to the vendor, whose exit is outside this theorem.
The primitive assumptions cover ordinary kernel exit handling, compiler
conformance outside the checked operands, and the action and progress of
the Rust and C cleanup operations.
[Termination proof](../proof/static_exit.rs) · [Linked operands](../nix/tests/linked-startup.rs) · [Native paths](../nix/tests/startup_hooks.py)

### Editor panic and descriptor scope

The [editor panic law](./io-model.md#editor-panic-and-owned-resources) applies
to `GeneratedFile::edit`, `GeneratedFile::rewrite_text`, `Tool::edit_output`,
`PendingOutput::publish`, and the editor phase of `Tool::publish_output`.
The compiler gate starts at the actual callback call in each shipped frame
and follows its unwind edge through all feasible cleanup paths. It propagates
known drop flags and result tags along the normal predecessors and explores
both successors of unknown branches. The direct and staged drivers must
drop the exact descriptor slot they borrowed for the callback, once, and
perform no result handling, cleanup lookup, or publication operation during
unwinding. The byte rewrite's edge drops its snapshot and cannot reach a
resize or write. The staging owner in each public route outlives the
descriptor, so recursive removal begins after the descriptor's drop.
The same calls have no cleanup edge in the abort build.
[Compiler gate](../nix/tests/editor-unwind.py) · [Build check](../flake.nix)

Rust supplies lowering, drop glue, and panic propagation. The gate binds the
pinned Rust destructor chain from `File` through `OwnedFd`, with one Linux
close of that slot and no retry or returned cleanup error. The existing
publication reservation proof supplies the pinned `TempDir` cleanup
operation on its owned path. Linux supplies descriptor release and the
recursive filesystem contract. Completion of the unwind assumes the
descriptor remains live through its drop and that cleanup does not itself
panic, abort, or remain blocked. Callbacks and panic hooks supply their own
effects. Native tests catch the original panic, check released descriptors,
and distinguish staged unlink from rollback by retaining a read handle to
the edited inode. [TempDir adapter](../proof/native_reservation.rs) ·
[Direct fixture](../src/files.rs) · [Staging fixture](../src/output/tests.rs)

### Recursive directory stream ownership

The [directory stream law](./io-model.md#directory-streams-during-recursive-removal)
adds an ordered descriptor projection to the [recursive traversal](../proof/scratch_tree.rs).
A returning frame restores its incoming descriptor table. After successful
admission its child frames preserve the live parent slot. The frame drops
its stream before returning a read or child-action error, or before the
final parent-relative `AT_REMOVEDIR` on exhaustion. Reusing a numeric slot
from an earlier completed sibling is allowed. Admission failure preserves
the sampled error and closes the raw owner. A different relative descriptor,
a truncated terminating NUL or rejecting interrupted close fails the
corresponding executable postcondition.
[Verus refinement](../proof/native_dirstream.rs) · [Pinned sources](../nix/native-dirstream.nix)

The frame bridge uses the unlink adapter's existing native entry map and
live descriptor-to-directory observations. Its single-open contract
preserves the incoming table on failure. A successful open inserts its
returned slot with the directory object found at the exact request
coordinate. Relative coordinates use the live parent slot's directory
identity and a copied component. The initial path uses a native
resolution sample tied to its exact spelling. After the observed close,
the enclosing binding still supplies the original request for final
removal, including the pinned cwd sentinel when needed. These laws give
the recursive namespace proof per-operation obligations for its open,
child and rmdir snapshots. Mount context belongs to the native directory
identity. Alias effects and concurrent namespace changes are covered only
under the corresponding namespace premises.

The recursive adapter carries the caller's existing raw descriptor receipts
and table samples. Recursive open attempts, fdopendir's flag update and one
raw close append receipts. Metadata, unlink and DIR deallocation preserve
those receipts. Removing only the allocator's preservation of earlier slot
samples causes the checked close postcondition to fail even though the
current descriptor table still retires the right slot. The public named
traversal exports the prefix law with namespace pruning and an unchanged
final descriptor table. Linux
supplies the exact raw replies and the physical slot transitions specified
at those boundaries. [Observation law](../proof/native_commit.rs) ·
[Named composition](../proof/scratch_tree.rs)

[Frame bridge](../proof/native_dirstream.rs) ·
[Linux relative lookup](https://man7.org/linux/man-pages/man2/openat.2.html) ·
[Linux relative removal](https://man7.org/linux/man-pages/man2/unlinkat.2.html)

The recursive open proof executes the pinned standard-library request,
GNU `openat64` or musl `openat` flag and mode selection, the returning
libc errno conversion, and Rust's repeat-on-`EINTR` loop. Both kernels
receive the enclosing directory slot or the cwd sentinel, the exact path
and a zero mode. GNU keeps the requested flags. musl also sets the
architecture's `O_LARGEFILE`. The window for a variadic creation mode is
unreachable for the recursive flags. Every interrupted attempt preserves
the current descriptor table and neither the first terminal errno nor the
nonnegative descriptor is replaced. The fresh descriptor is bound by the same
single-open law consumed by the directory stream proof. Progress assumes
finitely many returning interruptions. The returning proof assumes no
foreign pthread cancellation request during the call. Both libc routes
can check a pending request before issuing the syscall or when it returns
`EINTR`. Thread cancellation and its unwinding are separate runtime
effects. [Open refinement](../proof/native_dirstream.rs) ·
[Pinned Rust and libc](../nix/native-dirstream.nix) ·
[Linux open](https://man7.org/linux/man-pages/man2/openat.2.html)

The stream release proof follows the stored slot through both pinned
`closedir` implementations. GNU frees the `DIR` allocation before its
non-cancellable close. musl closes the same slot before freeing the
allocation and preserves the sampled errno through that free. At the
kernel boundary both issue one close, numbered 57 on aarch64 and 3 on
x86_64. The proof distinguishes the raw close reply from libc's report.
GNU carries `EINTR` to Rust, which accepts it. musl maps the same kernel
reply to success. Other close errors cause a Rust panic after both
resources are released. Dropping the musl errno normalization, freeing a
different allocation or changing the raw close slot violates the checked
law. Linux supplies release of the live slot and libc supplies valid
allocator and lock operations. The contract covers exclusively owned
streams with no foreign POSIX AIO or cancellation affecting this slot.
Rust's optional diagnostic `F_GETFD` precedes the release on an already
live descriptor. The proof's event order concerns the stream release and
kernel close.
[Stream release proof](../proof/native_dirstream_close.rs) ·
[Pinned release sources](../nix/native-dirstream-close.sh) ·
[Linux closedir](https://man7.org/linux/man-pages/man3/closedir.3.html) ·
[Linux descriptor release](https://man7.org/linux/man-pages/man2/close.2.html)

The process gate checks the actual pinned standard-library recursion after
drop elaboration on GNU and musl, on aarch64 and x86_64, with both Rust
panic strategies. Both recursive call branches in the unwind build drop
the initialized entry and then the iterator. The initiating iterator drop
cannot reach another drop of that owner or the final namespace operation
on unwind. Changing the ancestor's cleanup-termination edge to resume
fails the check. The abort build has no unwind edge at those sites. Native
fixtures call `std::fs::remove_dir_all` and report a simulated close error
only after libc closes the real stream and the slot is observed released.
They distinguish the committed prefix after a normal removal error, the
same prefix after a panic that supersedes the error, a late close failure
after descendant removal, ordered ancestor releases, double panic, and
panic abort. The composition uses the stream retirement and strong-release
laws above together with Rust's panic-runtime contract. Panic hooks, foreign
cancellation, kernel/process teardown, and errors before retirement keep
their own contracts.
[Compiler check](../nix/tests/directory-unwind-mir.py) ·
[Native fixture](../nix/tests/directory-unwind.py) ·
[Maintained gate](../nix/directory-unwind.nix)

One physical slot map now supplies both the full descriptor table and
the directory-object bindings. The opening route inserts a fresh open
file description with close-on-exec already set. The pinned Rust
`fdreaddir` calls the matching libc on that slot. Its successful return
carries the fresh DIR allocation identity, descriptor, and initial cursor.
On failure it returns the sampled admission errno after one raw close of
the still-owned descriptor. A close error cannot replace the admission
errno. The retirement theorem consumes the same live allocation and slot
and preserves every other descriptor. The caller can project its namespace
frame from the unchanged context threaded through all these operations.
The returning recursive driver takes its child base from that owner and
advances that owner’s cursor after each errno reset. Child calls preserve
the enclosing slot and DIR allocation. The driver retires the current
scope before any parent rmdir and on both iterator and child failure.
The descent rank uses the observed child coordinate in the initial
namespace. A finite record rank also covers records skipped as dots.
Replacing the source-linked errno reset with `EIO` fails the independent
cursor sample postcondition. The named traversal can start after an
arbitrary existing unlink history on its actor. Its report uses only the
appended observations interpreted in the admitted subtree, with the
earlier observations preserved exactly. The actual pathname status can be
sampled by that same actor before dispatch. The public owner joins use
this entry once their status and physical-state handoffs are linked.
Scoped returning operations exclude foreign thread cancellation and
foreign AIO on the owned descriptor. [Physical directory adapter](../proof/native_directory.rs) ·
[Pinned Rust and libc extraction](../nix/native-dirstream.nix).

The pinned Rust iterator holds one `Arc<InnerReadDir>` and copies each
entry's C name, including its terminal NUL, into an independently owned
buffer. The loop-local entry retains a sibling Arc and the owned name
through the relative child operation. Its drop reestablishes the one-owner
invariant before the next read. Dropping the iterator then releases the last
strong occurrence. Loop scopes, initialized field drops and the contained
`DirStream` destructor use Rust's drop semantics.
[Strong occurrence proof](../proof/native_arc.rs) ·
[Rust iterator scopes](https://doc.rust-lang.org/reference/expressions/loop-expr.html#iterator-loops) ·
[Rust drop scopes](https://doc.rust-lang.org/reference/destructors.html#drop-scopes)

The source boundary covers GNU and musl on aarch64 and x86_64. Both
`fdopendir` variants retain the input slot on failure and adopt the same
slot on success. GNU can report a failed close-on-exec flag update during
admission and checks the directory and status flags before allocation. Musl
checks its status flags before the directory mode, then allocates and ignores
the result of the flag update. A failed musl `F_GETFL` reaches its path-only
bit test as `-1` and yields `EBADF`. GNU returns the errno from its failed
`F_GETFL`. Linux ignores the unused variadic word for that command. The
original Rust open requests close-on-exec, so these admission steps preserve
the descriptor table. GNU issues one raw `fstat`. Musl first issues `fstat`,
probes `F_GETFD` after `EBADF`, and uses the empty-path status request if
the descriptor probe succeeds. An `EINVAL` there leads to the scoped
`/proc/self/fd` lookup. Each branch reports its selected raw error and
reads initialized mode and block size only on success. The kernel's metadata
fields, libc allocation and stable procfs binding remain scoped inputs.
[Pinned admission](../proof/native_fdopendir.rs) · [Native metadata route](../proof/native_directory_stat.rs).
Both libcs can reuse their record buffer
on the next read and translate a kernel `getdents64` `ENOENT` to exhaustion.
Both free the stream and issue one close of its original slot. musl maps a
kernel close `EINTR` to success. Rust also accepts a libc-level `EINTR`.
Another reported close error causes Rust to panic after the attempt and
precludes that frame's final removal. The proof assumes returning native
operations, valid libc allocation and record initialization, thread-local
errno, and stable ownership of live descriptor slots. Linux supplies
successful-open identity, valid directory records and release of the
still-owned slot on close, including interrupted close. Cancellation from
foreign threads and allocator abort remain separate runtime effects.
[Linux directory records](https://man7.org/linux/man-pages/man2/getdents.2.html) ·
[Linux close](https://man7.org/linux/man-pages/man2/close.2.html)

GNU, musl and Rust libc supply the pinned LP64 field order and widths.
The record proof reads the four typed fields from the corresponding spans
at libc's actual cursor and copies the name through the first NUL. It derives
the cursor successor and copied name from the returned byte batch. The
only memory read primitive is a fixed-width initialized span of the
same live DIR allocation. All spans fit before or at the first NUL.
The proof does not assume that the kernel initializes alignment padding
or that the declared C struct extent fits inside a short record. Returning
getdents supplies a chain of complete records and each accepted name's
component bytes under the filesystem scope.
[Record proof](../proof/native_readdir.rs) ·
[Pinned declaration layouts](../nix/native-dirent-layout.sh) ·
[Linux getdents64 implementation](https://github.com/torvalds/linux/blob/master/fs/readdir.c).

### Strong owner lifetime

The [strong occurrence law](./io-model.md#strong-owner-occurrences) uses the
existing hook owner sequence and Linux descriptor table. For staged files,
the pinned Rust `Arc::new`, strong clone and last-drop branches refine it. Clone
returns the same live slot and changes only the strong count. It aborts
after incrementing when the atomic reply was above `isize::MAX`. The
last decrement acquires previous releases and drops the underlying file.
For any live owner sequence and any dropped slice of occurrences, Verus
retains the slot whenever a sibling occurrence remains. The last occurrence
alone consumes the slot. This also covers repeated captures of one slot.
[Strong refinement](../proof/native_arc.rs) · [Pinned Rust source](../nix/native-arc.nix)

The [walker](../proof/response_walker.rs) samples the table after syntax
destruction and again after editor destruction. The [compiled adapters](../nix/tests/editor-unwind.py)
move both values into the walk. A [stateful editor](../src/response/tests.rs)
observes a live earlier file on a later error. A borrowed capture used to
lose this guarantee. An unchanged walk, break or error
releases the actual accumulated vector there. The public proof keeps that
sample, the final table and every observed prior count. Both this batch
and uncommitted files dropped at a callback record each atomic result
against the actual slot and open description. This distinguishes counts
of two and three even when both leave the table unchanged. Exactly the
decrements that return one issue close requests, in vector order. The
[batch lifetime proof](../proof/command_drop.rs) derives the surviving
binding from the last local decrement. The Rust atomic contract counts
all pending occurrences and any independent retained collection. The
proof leaves undisclosed sibling counts to the observed modification
order.
The caller supplies the effects of its callback, including any handles
it takes out of the proposed collection.

The existing prepared-argument proof moves occurrences into the tool. The
command recipe copies each selected occurrence into the current hook. The
lease adapter moves the fresh duplicate directly into one hook. The
flag pass treats that owner as one file. Its logical view allocates nothing. The pinned `pre_exec` boxes and appends the move closure to
the same command. The normal returning public exec release refines
the exact initialized callback extent from pinned `Vec::drop`. It checks
ordered dispatch of those captured callbacks and restores armed flags
before releasing their owner occurrences. Each shared release uses the pinned
Arc decrement, acquire and last-drop branch. A nonfinal decrement
leaves the descriptor live. The last occurrence retires its numeric slot
before returning to the next callback. Configured owned stdio slots retire
after the callbacks and borrowed slots remain available. The callback
range mutant omits the last initialized entry and fails the completion law.
[Prepared arguments](../proof/tool_values.rs) ·
[Command recipe](../proof/command_materialization.rs) ·
[Command destruction](../proof/command_drop.rs) ·
[Native destructor source](../nix/native-arc.nix)

The [release theorem](../proof/command_drop.rs) counts the still-owned
suffix across all hooks at each observed atomic decrement. Its premise
concerns the count at that instant. Other references may come and go.
`repeated_owner` constructs a command with two captures in the first hook
and one in the second. Its receipts witness both last-drop and sibling
outcomes, including a disappearing outside reference. This checks that
the premises admit these schedules. The induction in `lifetime` covers
an arbitrary number of returning callbacks.

The supervised duplicate has one owner by construction. On normal
command destruction, `closed_copy` identifies the actual close immediately
before the configured stream closes. Earlier built-in releases preserve
that slot. If prior caller closures respect its binding, the duplicate
is live at this close. The final table lacks its slot on either spawn
outcome. No count observation is needed for either scratch descriptor.
 The caller
provides separate ownership and returning opaque destructors preserve
that borrowed binding. [Acquisition](../proof/scratch_acquire.rs) returns
the same [owner type](../proof/scratch_lease.rs) used in cleanup. Its
invariant justifies passing the signed Linux descriptor. The
[producer](../proof/public_producer.rs) derives the original owner's
survival before observing the current cleanup scope. The
[completion contract](../proof/native_completion.rs) permits a returning
destructor of an uncalled callback to change unrelated bindings. If that
destructor precedes scratch release, the [cleanup view](../proof/scratch_public.rs)
uses the namespace at release and preserves descriptor and syscall history.

For a successful transfer from this fork the [installed command](../proof/launch_channel.rs)
keeps each original capture at its ordinal. A borrowed scratch file adds
one high duplicate after those hooks and before the supervisor. This
duplicate starts close-on-exec. It crosses exec with its original open
file description. For a slot supplied by an earlier hook the [retention
proof](../proof/native_parent.rs) needs only later caller callbacks to
preserve that binding and its flag. The standard Tool command has no such
callbacks. The [public handoff](../proof/public_producer.rs) covers both
`run_command` and `run_then`. A positive spawn alone cannot imply a
successful transfer. Earlier callbacks must respect the lease's borrowed
binding at each successful flag operation.

Rust supplies the initialized storage and drop glue for struct fields,
slice order, the actual boxed trait object, and heap deallocation. The
proof takes each admitted caller destructor's returning effects from
that caller and each atomic prior count from the modification order.
The scope preserves live Rust descriptor ownership and excludes competing
descriptor mutation during each primitive observation. Linux supplies
numeric close on each last release. Normal parent command destruction
shares the callback and stdio traversal after the supervised report is
formed. The whole registered supervisor closure owns only copied setup
state, so its destruction preserves the descriptor table. A return
delivers the report formed before any caller destructor, including the
original primary error, cleanup and restoration observations. An abrupt
caller destructor hands off the exact completed prefix, active callback
and pending command to the external runtime. The completion law rejects
a traversal that continues after that handoff. Rust unwinding supplies any
subsequent destructor effects, while abort, exit, replacement and pending
execution have no ordinary report. The count stays below machine wrap
while any overflow abort is pending.
[Supervised parent](../proof/native_parent.rs) ·
[Public command scope](../nix/native-delivery.nix) Fork
and abrupt termination use the process lifecycle contracts. Application
leaks can leave an owner permanently live. No production owner uses `Rc`
or exports a weak reference. The Linux response fixture retains a staged
descriptor through two sibling commands and repeated spawns, then observes
release. The lease fixture independently observes the same lock before and
after its command drops. [Native cases](../src/process/tests.rs)

### Obligations by owner

The ELF admission adapter checks the section-before-name schedule
independently of the rule that generates the table driver. For extended
name numbering, the section table has already retained row zero. Reordering
those operations can introduce a physical read and change the first I/O
error. The independent schedule rejects that mutation.
[Stage contracts](../src/artifact/table_driver.rs) ·
[Cache admission](../proof/elf_wire_admission.rs)

Each row separates a checked connection or consumer question from the
conditions under which it holds or could be extended.
The [boundary investigation](#boundary-investigation-december-2026) records the counterexamples and affected revisions.
The [simplification review](./simplification.md) records earlier experiments and their dispositions.

| Owner and boundary | Checked scope or open question | Premises or further work |
| --- | --- | --- |
| Supervised standard descriptor reservation | The returning launch path reserves slots 0, 1 and 2 in order, opens close-on-exec path handles only for missing slots, and launches with every standard slot occupied. All returns restore the original parent standard descriptor table and report either the first reservation error or the exact Rust spawn result. The native fixture checks that the parent slots are absent after return, that inherited placeholders disappear at exec, and that launch errors retain their errno. Verus checks the pinned Rustix backend request and raw error or exact owned-slot result for the single placeholder attempt, and the GNU and musl libc mapping for the read-only raw probe. Removing `O_CLOEXEC` from the placeholder fails the refinement. [Domain and driver](../src/process/stdio.rs) · [Native refinement](../proof/native_stdio_guard.rs) · [Libc descriptor flags](../proof/native_fcntl.rs) · [Process fixture](../nix/tests/process_lifecycle.py) | Linux must honor lowest-free allocation, root pathname resolution, descriptor flags and ownership. The libc ABI and calling thread’s errno storage must follow the pinned target. The scope requires exclusive parent descriptor-table mutation. Ordinary Rust spawn allocations therefore use descriptors above 2. Child hooks can inspect or change descriptors in the child, and abrupt process death remains external. [Effect law](./io-model.md#process-effects) |
| Parent stdio ownership | Verus follows the pinned Rust `/dev/null` call through GNU and musl syscall operands and errno on both architectures. It adopts the kernel's exact slot and retries only `EINTR`. The retry sequence and the repeated musl flag write on the already marked slot are derived from the canonical descriptor history. The GNU and musl duplicate proofs record the exact lowest available slot, source description, and close-on-exec flag. The musl EINVAL retest records any temporary allocation and consuming close, or the final errno from ordinary duplication at a stable zero soft descriptor limit. The stdio setup proof preserves all earlier samples through each stream, including retirement of every initialized owner on partial failure. The parent also releases initialized owners after an error from the ordinary fork path. Erasing GNU write access, clearing musl close-on-exec, or omitting a parent close fails the proof. Each atomic `pipe2(O_CLOEXEC)` records its exact errno or both ordered endpoints in the canonical Linux history and preserves every earlier descriptor sample. The two Rust owners adopt those slots. Swapping the two returned cells or omitting the source-extracted musl flag repeat fails the refinement. [Effect law](./io-model.md#process-effects) · [Native pipes](../proof/native_pipes.rs) | Requires ordinary Rust drop scopes, stable slots, returning Linux allocation and close, and unmodified thread-local errno between libc and Rust. The same descriptor table tracks the reservations and all returned high slots. On a successful return each unrelated binding is unchanged and on error the entire prelaunch table is restored. Releasing a child after cleanup consumes its returned output peers without touching unrelated bindings. The Linux fixture checks the parent’s pipe inventory before and after rejection. Replacing the release with a leak fails that fixture. GNU reports `ENOSYS`. Verus checks the musl fallback's architecture-specific unmarked allocation and ordered flag writes. Musl returns the allocation error or the two slots, ignoring either flag-write error. Omitting the write-end update fails the proof. Typed stdio ownership permits either flag-write error. Parent retirement binds the exact slot and description, and the fork and child remapping preserve the physical flags of high endpoints. Assuming both returned owners are always marked fails verification. An unrelated concurrent fork could observe the unmarked slots. Duplication assumes implemented Linux commands, actual kernel replies, and a stable soft descriptor limit during the musl retest. The launch and publication adapters preserve earlier samples through ordinary peer retirement, command destruction and publication cleanup. The same actor retains the terminal owner and its earlier raw replies. The fork is bracketed by the parent's observed signal setup and restoration, and its entry mask is the actual setup result. The calling thread's signal state moves through the child admission and supervision adapters and back for restoration. The first restoration receipt starts at the mask left by supervision. [Scope](../src/process/stdio.rs) · [Composed adapter](../proof/native_pipes.rs) |
| Fork child standard descriptor transfer | Verus checks pinned Rust source preparation and the actual ordered `dup2` calls. The duplicate preserves the requested open file description and uses a minimum descriptor of 3. Interruptions repeat the exact operands, a terminal error preserves its errno and leaves the successful prefix, and a successful transfer derives the close-on-exec projection from the reservation law. [Native stdio transfer](../proof/native_pipes.rs) | Requires truthful Linux duplication and descriptor flags, inherited prepared handles, stable descriptor bindings, and finite returning interruptions. Later hooks and executable startup can modify descriptor state. [Descriptor effect law](./io-model.md#process-effects) |
| Wrapper spawn selection and credential setup | The registered hook declines the Rust fast path after successful validation and stdio setup. The stable GID, optional supplementary group clear and UID prefix keeps the first returning setup error and the effects of successful earlier calls. Verus checks the pinned launch guard and credential branches. The process gate observes the private fork route with zero caller changes, the ordered native calls, the wrapper hook after tolerated EPERM, and its absence after fatal errors. Reversing the EPERM check fails verification. [Admission](../proof/supervised_command.rs) · [Credentials](../proof/command_setup.rs) · [Native preparation and transfer](../proof/child_setup.rs) · [Child writer](../proof/launch_channel.rs) · [Fault fixture](../nix/tests/credential_setup.py) | Linux and libc determine credential permissions and effects. Unstable Command settings and caller hook behavior require separate contracts. |
| Optional supervised lease | The launch path uses the same pinned Rustix descriptor duplicate as response staging. The exact syscall operands and raw reply extend the physical history. Verus derives the returned lowest vacant slot, open file description and atomic close-on-exec bit in the parent's descriptor table from the physical slot effect. An error preserves that table and the command captures and reports the original errno before fork. The checked command hook keeps the exact duplicate, immediately before the supervisor hook. The ordinary fork origin retains the binding through stdio reservations and private channel setup and identifies the same child PID. On successful transfer, the child's installed image retains the description at the captured slot. The parent retains its copy through child cleanup and into command destruction. Changing the minimum to 4 fails Verus. The native fixture checks the exact Rustix request and the absence of fork on `EMFILE` or `EINTR`. A separate fixture locks the source at stderr and checks the inherited alias in the vendor. [Descriptor law](./io-model.md#process-effects) · [Pinned duplicate](../proof/response_stage.rs) · [Parent](../proof/native_parent.rs) · [Child](../proof/launch_channel.rs) · [Descriptor fixture](../nix/tests/descriptor_effects.py) · [Lock fixture](../nix/tests/contracts.rs) | Linux supplies the returning raw fcntl result, same-description allocation and fork separation. The caller's borrow and hook contracts keep live captured bindings valid. Atomic ownership and release use the Rust and Linux contracts in the command destructor refinement. [Destructor](../proof/command_drop.rs) · [Linux duplication](https://man7.org/linux/man-pages/man2/F_DUPFD_CLOEXEC.2const.html) |
| Library and native command adapter | One launch admission identifies the owned handle, PID, configured group and both pipe observations through release. Verus checks ordering and composes the descriptor capture and duplicate error laws on the same command passed to spawn. Kani checks the native handoff of that command and the optional borrowed lease. Verus follows the pinned Rust stdio choices to the exact parent pipe endpoints and process identity. Each pipe is allocated in stream order, the wrapper closes only the captured stdin writer, and either captured output triggers rejection. Swapping stdout and stderr, closing stdout in place of stdin, and rejecting only when both output pipes are present each fails the refinement. Linux checks all pipe combinations and the vendor PID, and verifies both lease inheritance and the absence of spawn after an injected duplication failure. The child trace checks the parent-death registration, parent PID, signal restoration and exec. It checks the public results after failed registration, a zero parent PID and independently failed child signal restoration. Both child restore attempts precede a returned failure, with the first errno retained by the spawn result and separate parent restoration. Verus checks the registered closure and the pinned Rust spawn packet's errno round trip. The actual parent-death calls refine the phase order and a zero parent PID denotes absence. [Native pipe refinement](../proof/native_pipes.rs) · [Child hook refinement](../proof/pre_exec.rs) · [Child hook trace](../nix/tests/process_lifecycle.py) | The concrete adapter relies on fork preserving closure captures, Linux forwarding ordered sequenced packets on the two isolated descriptions, private channel progress, and consuming waits under exclusive reaping. The pinned channel proof checks closure of the parent endpoints, the child error send, and the exact packet, EOF, interruption and assertion branches. [Private channel refinement](../proof/launch_channel.rs) Arbitrary caller hooks, abrupt death before exec and kernel progress remain external. [Launch](../src/process/launch.rs) · [Handoff](../proof/producer_runner.rs) · [Descriptor faults](../nix/tests/descriptor_effects.py) · [Lifecycle fixture](../nix/tests/process_lifecycle.py) |
| Library and pinned `object` ELF reader | Verus derives ordered requests, cache reuse and the first failed miss. It carries the first covering allocation and byte displacement through the pinned cell, `ReadRef` and POD address and size guards into the final typed reference, including through section and program reads. An altered constructor address or count fails the proof. | Depends on valid Rust cell access, live Vec storage and the final raw reference constructor obeying its checked provenance, alignment, initialization and extent premises. [Cache](../src/artifact/metadata_cache.rs) · [Cell proof](../proof/once/index.rs) · [POD reborrow](../proof/elf_typed_reads.rs) · [Admission](../proof/elf_wire_admission.rs) |
| Library and pinned `object` thin-archive reader | For arbitrary retained bytes, Verus composes common-header decoding, member storage and callback delivery. It checks scalar, SWAR and the pinned NEON, SSE2 and AVX2 wrappers for one- and two-needle search. The x86_64 proof composes Rust’s AVX2 detector and feature cache with the relaxed dispatch cache for arbitrary histories of competing detectors. | Requires raw load validity, truthful and stable CPU and OS observations, same-cell atomic load provenance and correctly typed function-pointer round trips. [Search](../proof/archive_search.rs) · [NEON](../proof/archive_neon.rs) · [SSE2 and AVX2](../proof/archive_x86.rs) · [Feature detection](../proof/archive_x86_features.rs) · [Admission](../proof/archive_admission.rs) |
| Library archive cursor and thin-member selection | The positioned cursor's trace determines its requests, delivered header bytes and terminal result, including the original read or visitor error. The thin collector retains the initial headers needed for format detection and selects the first physical occurrence of each ordinary or reference field. Equality covers all 16 bytes. A reference requires a unique preceding name table. Distinct fields that resolve to the same path can each produce a callback. Changing both the executable and its former recursive specification to deliver duplicates passed the old proof. The physical-order law rejects that change. [Cursor](../src/archive/layout.rs) · [Selection law](../src/archive/thin.rs) · [Refinement and witness](../proof/thin_archive.rs) | The positioned driver verifies calls to the actual Rust reader and visitor closures for arbitrary returning histories. Their call contracts describe their own external effects. The caller supplies the size and the reader's bytes. Thin selection assumes stable archive bytes while collecting and reading the table. Collection may stop on an I/O or reservation error before any callbacks. The actual Rust path visitor’s entry and exit states are linked by one call for each resolved name, including the prefix before a later invalid name. Before dispatch its state is unchanged. Verus rejects both a second call with its result discarded and a call with different bytes. The collector uses the pinned standard HashSet insertion on the same physical keys used by growth and lookup. Both paths hash the complete length-prefixed field using the map's retained seed. Rust array equality is proved to compare all 16 bytes. Erasing the last key byte fails both Verus and the public path fixture. The pinned reservation chain preserves the set, establishes one spare entry, and proves that insertion does not grow the table. Allocated growth enumerates and copies every occupied key on the pinned raw branch, with exact resize counters. Raw allocation, initialized control and key access, the seed source, deterministic SipHash state transitions, and visitor effects remain dependencies. [Key reservation](../proof/archive_hash.rs) [Hash input](../proof/archive_hash_provider.rs) [Occupied-bucket transfer](../proof/archive_hash_transfer.rs) [Public thin-path composition](../proof/archive_thin_api.rs) [Pinned candidate](../proof/archive_admission.rs) [Public fixtures](../src/archive.rs) |
| Library response adapter | The exact public `visit_until` and `rewrite_until` result branches follow the recursive session from the original arguments, byte budget and empty owners. Every raw group, callback, field, read, encoding and stage reply has one occurrence. Their history determines the returned argv and the retained owners. Successful traversal covers the entire argv and all reached lists. Each staged image comes from its own observed file record and completed child argv, with the retained descriptor supplying the exact slot and bytes. The source-linked group, callback, field and encoder projections establish the request operands and returned observations. Skipping a final group, fabricating a successful stage or discarding the field separator fails Verus. | All four entry points compose the supplied classifier, typed callback, loader and codec. The [grammar intervals](./io-model.md#file-reads) admit changes to unrelated descriptors across grouping, field operations, decoding and preparation, validation, and image checks and encoding. They retain live owners and private registrations. The library observes the table at each return to its own descriptor operations. Intermediate effects within caller code remain opaque. The composition uses the native observations and the contracts of `Syntax`, the caller callback, Rust allocation and descriptor ownership, Unix path operations, and Linux. The public run takes no schedule of future replies. Kani covers bounded reference counts and failures. [Public and native refinement](../proof/response_walker.rs) · [Session](../src/response/replay.rs) · [History law](../src/response/render.rs) · [Owner checks](../proof/response_owners.rs) |
| Native environment lookup | The fixed map key goes through the pinned short-key conversion, GNU and musl lookup under the Rust read guard, and the owned C-string byte copy. The lookup preserves the first exact match. Absence and an empty value yield an empty path map. Non-UTF-8 bytes go to the same decoder as explicit input. Returning the separator or keeping the terminal NUL fails the proof. [Domain law](./design.md#denotational-design) · [Public entry](../proof/public_values.rs) · [Native lookup](../proof/public_values_environment.rs) | The environment array and counters remain stable while the Rust read guard is held. Each admitted entry points to a live terminated C string. External mutators bypassing the Rust lock are outside this contract. |
| Native current directory and mapped identity | The pinned Unix `current_dir` adapter retries only a range error with increasing space. It returns the exact initialized path bytes from the first successful libc query, or the first other errno. Public remapping performs no identity lookup after a terminal query error. When remapping reaches the lookup pair, it compares the followed device and inode of `.` and the absolute nominee. [Domain law](./design.md#denotational-design) · [Source sharing](../nix/public-files.nix) · [Public composition](../proof/public_files.rs) | Libc supplies a valid, NUL-terminated, canonical absolute directory spelling on success. The conditional progress premise is finite range errors with available allocation. Linux supplies directory status. The directory and relevant bindings must stay stable through the identity comparison. |
| Native response input | The actual regular-read entry composes the pathname check, exact Rustix open requests, descriptor mode check, measure, rewind, bounded stream and release. The shared raw Rustix stat proof ties the followed pathname, descriptor, regular mode and returned file version to the production call sites on aarch64 and x86-64. The pinned open loop links to the shared raw Rustix request on both architectures. It retries the exact path, flags and mode on the raw `EINTR` reply, converts the terminal errno and adopts the returned slot through the pinned Rustix and std conversions. Descriptor status rejection or failure releases the same opened handle and returns the original error. The [pinned raw fd accessor](../nix/exact-read.nix) takes its operand from the opened file itself. The [stream](../proof/response_input.rs) records each new seek and read on that descriptor, preserving the terminal cause. Passing a neighboring fd at either read branch, seek, descriptor check or close fails. The capped collector establishes the exact initialized prefixes and their ordered append. Failure discards the vector while preserving those observations. A failed reservation can follow a prefix only while collection is pending. Its simple `OutOfMemory` value follows the [pinned conversion](../nix/response-stream.nix). Success below the cap requires a final zero-byte success on a positive Linux read count during this collection. Returning the initial positive stack probe as the entire input fails that postcondition. The pinned reuse of the open retry and both read retry loops consumes a natural interruption rank, and the collector must consume part of the actual `Take` budget on every continuing iteration. Using no-follow for the initial lookup, mutating the mode predicate, omitting `O_CLOEXEC`, adopting a different slot, or omitting release fails the proof. The GNU fixture distinguishes the pathname check, open flags and descriptor check and injects failures before the first seek and after a positive read prefix. | The native admission proof assumes C-string admission, a live open descriptor, truthful Linux stat replies, transfer of ownership on a nonnegative open reply and Linux close. The [read history](../proof/response_open.rs) keeps the opened descriptor through measurement, rewind, transfer and close. The stream assumes Linux seek and read, the live open file description, and the borrowed-buffer, Vec and allocator contracts. For progress, each primitive invocation must return and consecutive `EINTR` replies must be finite for the repeated request. The proof admits an arbitrary new interruption rank after a successful read. [Progress law](./io-model.md#file-reads) · [Counterexample](./event-audit.md#files-and-byte-processing) · [Admission](../proof/response_open.rs) · [Raw observations](../proof/response_input.rs) · [Capped collector](../proof/response_take.rs) · [Linux trace](../nix/tests/response.py) |
| Native response staging | The actual `stage_encoded` call takes the descriptor table after the [admission prefix](../proof/response_position.rs) and encoder return. On refusal it skips storage. Otherwise the public stage composes exact Rustix memfd creation and low-slot duplication with the pinned signed descriptor and errno conversion, the standard-library positioned-write loop, and consuming close. Staging commits any returning sequence of acknowledged write prefixes in order, keeps the offset unchanged, and registers only a completed image. The operation tag determines the final descriptor events. A failed write releases the exact partially filled file. A failed duplicate releases either the completed low slot or an empty reserved writer at any slot. Each preserves the original error and earlier owners. The GNU fixture distinguishes the encoded bytes and offset, and injects failed creation, failed write and zero progress. | Linux supplies allocation of a fresh slot and open file description, live same-description duplication, truthful buffered writes and slot release. Linux transfers an owned slot matching each nonnegative return. Rust ownership adoption, memory and `Arc`, and successful allocation remain premises. The recursive public refinement uses these stage results together with its observed child words and preserved file occurrence. [Native stages](../proof/response_stage.rs) · [Storage law](../src/files/staged.rs) · [GNU fixture](../nix/tests/response.py) |
| Nixpkgs CUDA response syntax | Which inputs and read failures have the same meaning for the installed vendor and the wrapper? The library verifies field traversal and splices. The wrapper accepts terminal NUL padding based on vendor comparisons. The vendor's treatment of interior NULs depends on physical read boundaries. | Establish the vendor grammar for a wider domain of byte spellings and I/O outcomes. The shared loader requires regular files. [Traversal](../src/response/paths.rs) · [CUDA adapter semantics](https://github.com/ConnorBaker/nixpkgs/blob/cuda-tool-wrappers-rust-deps/pkgs/development/cuda-modules/wrapper/README.adapters.md) |
| Tujob argument scanner | A mutable response-file lookup, including a missing file, causes a successful scan to decline reuse. A real GCC fixture previously accepted a nested response file as a reusable step. | To admit reusable steps with response files, make scan, probe and replay consume the same immutable bytes. Compare cached and fresh successful and failed reads under that guarantee. [Consumer evidence](#boundary-investigation-december-2026) |

**Environmental assumptions** have different closure criteria. A stronger startup theorem requires a contract for Rust’s pre-exec hooks, fork and successful exec. Progress requires an eventually waitable child and fair delivery. Stable namespace bindings, truthful I/O, and storage honoring successful syncs are premises of the corresponding filesystem laws. Native tests exercise particular environments. [Startup and lifecycle](#lifecycle-proof-boundary) · [Filesystem assumptions](./io-model.md)

### Completed integrations

Both architectures passed the Rust, Verus, process, Kani, formatting and
pre-commit gates at `3d4c5e9`. Verus discharged 2,674 items and 10 separate
installer comparison obligations on each. The installer now verifies the
staged bytes before publishing the adjacent shim. The native gate exercises
the previously successful bad sparse copy and failed comparator reads and
closes. [Published library revision](https://github.com/ConnorBaker/tool-wrapper/commit/3d4c5e9613d01787103f9db9a86dbd1a50f7c349)

Both consumers pin the archive with
`sha256-LCd5ZUFIwwOhRP+aDRoUWqT3lbv5KBFYeCbZ9aSwHRw=`. Both architectures
passed the packaged installer check at that exact pin. The CUDA NVCC
packages source its installer during post-install.

| Destination | Checks against `3d4c5e9` |
| --- | --- |
| Tujob main `9e42a53` | The packaged executable, 274 Rust tests, formatting and Clippy passed on both architectures. [Published pin](https://github.com/ConnorBaker/nix-tujob/commit/9e42a53dfa4d3f93435e27f7d17cb98ecbf15d98) |
| Nixpkgs CUDA branch `e7964c3` | Each architecture passed 118 library tests, six wrapper tests and packaged CUDA 13.5.37 regressions. Packaged CUDA 12.6.85 passed on x86-64. CUDA 11 used synthetic fixtures. [Published pin](https://github.com/ConnorBaker/nixpkgs/commit/e7964c385b4e4dcec84c48672fd5cba6bb480e0f) |

Both architectures passed the Rust, Verus, process, Kani, formatting and
pre-commit gates at `9f88c18`. Verus discharged 2,591 items on each. The
linked process checks cover the exact process and thread operands sent to
Linux for self-signalling. [Published library revision](https://github.com/ConnorBaker/tool-wrapper/commit/9f88c18791a623e28c9bcecc400bb26581f3a9c9)

Both consumers pin this archive as
`sha256-gJrKvI3qW1bbr4umoU0erFszkzPGvH2ezYwTjP5MW+0=`.

| Destination | Checks against `9f88c18` |
| --- | --- |
| Tujob main `228a341c` | The packaged executable, 274 Rust tests, formatting and Clippy passed on both architectures. [Published pin](https://github.com/ConnorBaker/nix-tujob/commit/228a341ca8fa4f7efee196ba3dbcd38c5981ab4f) |
| Nixpkgs CUDA branch `76469ebb` | Both architectures passed 118 library tests, six wrapper tests and the packaged CUDA 13.5.37 regressions. Packaged CUDA 12.6.85 passed on x86-64. CUDA 11 coverage used synthetic fixtures. [Published pin](https://github.com/ConnorBaker/nixpkgs/commit/76469ebbe8fb765166de8ec09c82d8c59d1a1e0c) |

Both architectures passed the Rust, Verus, process, Kani, formatting and
pre-commit gates at `1071366`. Verus discharged 2,532 items on each.
Both consumer pins use source hash
`sha256-p9E4OA0qbcmQXHgoHwplJuuh31dQKPtjHa1Dn5Oqg4Y=`.
[Published library revision](https://github.com/ConnorBaker/tool-wrapper/commit/10713662e6e9e778c213ec7cd104356313ce9463)

| Destination | Checks against `1071366` |
| --- | --- |
| Tujob main `7917d63a` | The packaged executable, 273 Rust tests, formatting and Clippy passed on both architectures. [Published pin](https://github.com/ConnorBaker/nix-tujob/commit/7917d63a5b0bfefa0ef5d56672e0a4d7345784ce) |
| Nixpkgs CUDA branch `f49f9345` | Both architectures passed 117 library and six CUDA wrapper Rust tests and the packaged CUDA 13.5.37 regressions. Packaged CUDA 12.6.85 passed on x86-64. CUDA 11 used synthetic fixtures. [Published pin](https://github.com/ConnorBaker/nixpkgs/commit/f49f93458d521edc7a659764b4cbbaf19ba9b65c) |

Both architectures passed the Rust, Verus, process, Kani, formatting and
pre-commit gates at `34b9714`. Verus discharged 2,408 items on each.
The checked consumer packages used source hash
`sha256-YQBgOXOKjcwq5URiXB31LC/omMgK7wADKtKG0dOEsOw=`.
[Published library revision](https://github.com/ConnorBaker/tool-wrapper/commit/34b9714021985ebdb7853a46057c6b0089fd7074)

| Destination | Checks against `34b9714` |
| --- | --- |
| Tujob main `8a71c03a` | The packaged executable, 272 Rust tests, formatting and Clippy passed on both architectures. [Published pin](https://github.com/ConnorBaker/nix-tujob/commit/8a71c03a74d59c0df8da7179696f2704178305de) |
| Nixpkgs CUDA branch `62364fb3` | Both architectures passed 116 library and six CUDA wrapper Rust tests and the packaged CUDA 13.5.37 regressions. Packaged CUDA 12.6.85 passed on x86-64. CUDA 11 used synthetic fixtures. [Published pin](https://github.com/ConnorBaker/nixpkgs/commit/62364fb34a01aca8ca9af25aaf9bdaa39140505f) |

On December 11, both architectures passed the Rust, Verus, process, Kani,
formatting and pre-commit gates at `c4aaaaf`. Verus discharged 2,274 items
on each architecture. Kani's bounded checks remain a separate gate.
The checked consumer packages used source hash
`sha256-wFszP233LAbuI0X3zGmr2V1eRzqjG11EKXHq9V6V+cM=`.
[Published library revision](https://github.com/ConnorBaker/tool-wrapper/commit/c4aaaaf5460191b16876cb322c6053af4f846ae9)

| Destination | Checks against `c4aaaaf` |
| --- | --- |
| Tujob main `b4492048` | The packaged executable, 271 Rust tests, formatting and Clippy passed on both architectures. [Published pin](https://github.com/ConnorBaker/nix-tujob/commit/b44920487b9ae16e7fd2678398bb1055c5458dd4) |
| Nixpkgs CUDA branch `dc6ca3d9` | Each architecture passed 115 library and six wrapper Rust tests. Packaged CUDA 13.5.37 passed `nvlink` output and `nvcc` mapped-working-directory checks on both. Packaged CUDA 12.6.85 passed `nvlink` output and `nvcc` options-file checks on x86-64. CUDA 11 used synthetic fixtures. [Published pin](https://github.com/ConnorBaker/nixpkgs/commit/dc6ca3d9f44e72995a678d1d6ca15f8c79a9f60e) |

`8baa85c` and `62e54b7` passed Verus, Kani, Rust, Linux process,
formatting and pre-commit on both aarch64-linux and x86_64-linux before
publication. The later revision also checks guarded launch, exact fd
release and child lifecycle through the native adapter.
[Latest revision](https://github.com/ConnorBaker/tool-wrapper/commit/8baa85c78df4145094486d4626dd361a62d8deb9) · [Earlier revision](https://github.com/ConnorBaker/tool-wrapper/commit/62e54b7ac9a385b880f4ab113b4515e25130f52c)

Both consumers published pins to `8baa85c` using source hash
`sha256-JxAtzWvicejYRnR7l8i0xCV6IaI4MTjcaxmmx6lDVpo=`.

| Destination | Checks against `8baa85c` |
| --- | --- |
| Tujob main `29d19f1d` | The packaged executable, 267 Rust tests, formatting and Clippy passed on aarch64-linux and x86_64-linux. [Published pin](https://github.com/ConnorBaker/nix-tujob/commit/29d19f1dc40defc71af7cc119823cc30c38954f3) |
| Nixpkgs CUDA branch `c55357bc` | Both architecture packages passed 111 library and six wrapper Rust tests. Packaged CUDA 13.5.37 passed `nvlink` output and `nvcc` mapped-working-directory checks on both targets. Packaged CUDA 12.6.85 passed `nvlink` output and `nvcc` options-file checks on x86-64. CUDA 11 coverage used synthetic files. [Published pin](https://github.com/ConnorBaker/nixpkgs/commit/c55357bcd183bd71dd3c45153706e8a79bd82ccf) |

On December 11, `7d9d29a` and `19a4d4b` passed the Rust, Verus,
Linux process, Kani, formatting and pre-commit gates on aarch64-linux and
x86_64-linux before publication. The latter also checks protected signal
disposition reset and uses the regular input's sampled `FileVersion`
through the native metadata refinement.
[Published revision](https://github.com/ConnorBaker/tool-wrapper/commit/19a4d4b193de2d495a40e36f6747e0bb9f6f0005)

Both consumers published pins to `19a4d4b` on December 11 using the source
hash `sha256-3buod3nuA2owSPna5iWb7DOB1YKlz1gjKsIi3/t7Zkg=`.

| Destination | Checks against `19a4d4b` |
| --- | --- |
| Tujob main `fa12cd82` | The packaged executable, 266 Rust tests, formatting and Clippy passed on aarch64-linux and x86_64-linux. [Published pin](https://github.com/ConnorBaker/nix-tujob/commit/fa12cd825561d641cb9f855d295c842a165a5574) |
| Nixpkgs CUDA branch `654c57a1` | Both architecture packages passed 110 library and six wrapper Rust tests. Packaged CUDA 13.5.37 passed the `nvlink` output and `nvcc` mapped-working-directory checks on both targets. Packaged CUDA 12.6.85 passed `nvlink` output and `nvcc` options-file checks on x86-64. CUDA 11 coverage used synthetic files. [Published pin](https://github.com/ConnorBaker/nixpkgs/commit/654c57a10a6d5db731ae6c3b0ce4ff9657fc40e1) |

Earlier on December 11, both consumers published pins to `3871a3a`. This library
revision passed the Rust, Verus, Linux process, Kani, formatting and
pre-commit gates on aarch64-linux and x86_64-linux. Its public source NAR
hash is `sha256-H8EX3lwEaFmWqEdOTIYlhHpgeGzxrdcJOk+4HyesAxI=`.

| Destination | Checks with the new pin |
| --- | --- |
| Tujob main `3268d87a` | The Rust check and packaged executable passed with 260 tests per architecture. [Published pin](https://github.com/ConnorBaker/nix-tujob/commit/3268d87a58014f32790a9e4de5ef5775cf037191) |
| Nixpkgs CUDA branch `45643950` | Both Rust wrapper packages passed with 110 tests per architecture. NVIDIA CUDA 13.5.37 passed the packaged `nvlink` output and `nvcc` mapped-working-directory checks on both architectures. CUDA 12.6.85 passed the packaged `nvlink` output and `nvcc` options-file checks on x86-64. Synthetic ELF fixtures cover CUDA 11 and 12 header versions. [Published pin](https://github.com/ConnorBaker/nixpkgs/commit/456439502fad28452f3e9b757ed8b8ece351df4b) |

On December 11, `86d96aa` passed the Rust, Verus, Linux process, Kani,
formatting and pre-commit gates on aarch64-linux and x86_64-linux.
Each Kani run checked 57 bounded harnesses and reached the 128 inventoried
covers. Both consumers built from the published source with hash
`sha256-1k7NWAde4jaLjfIwyLmovaiuLgEJuVSrf2itUPH+AXU=`.
[Published library revision](https://github.com/ConnorBaker/tool-wrapper/commit/86d96aa87ad5297af3bba750f9346b91d4bdc061)

| Consumer revision | Checks against `86d96aa` |
| --- | --- |
| tujob main `d44ebc49` | Native Rust gate and packaged executable on aarch64-linux and x86_64-linux. [Published pin](https://github.com/ConnorBaker/nix-tujob/commit/d44ebc4956fb18450e448108a1599c30e80aa358) |
| Nixpkgs CUDA branch `8552ae5a7889` | Nixpkgs `tool-wrapper` and the actual static `cudaToolWrapper` package on both architectures, including each package's own tests. These builds did not run NVIDIA's vendor fixture matrix. [Published pin](https://github.com/ConnorBaker/nixpkgs/commit/8552ae5a7889bd537871aef7aa88afd8c5b363ac) |

On December 11, `34d0f6c` passed the Rust, Verus, Linux process, Kani,
formatting and pre-commit gates on aarch64-linux and x86_64-linux.
Each Verus run verified 903 items. Each Kani run checked 51 bounded
harnesses and reached all 116 covers.
[Published revision](https://github.com/ConnorBaker/tool-wrapper/commit/34d0f6c6688ce57a88e54aca53837574faa4a224)

The following revision receipts are historical. The working obligations above track current coverage.

Both consumers published pins to library `1f828fbc` on 2026-12-05. They built
with the exact public source at `sha256-BGeb+SMuCWONBEfKjWQ5Mi6z0ecyICfpYCUH9Dj+z50=`.

| Consumer revision | Checks against `1f828fbc` |
| --- | --- |
| tujob main `58654c23` | Native Rust and package builds on aarch64 and x86-64. Each architecture passed 249 tests, formatting and Clippy. [Published pin](https://github.com/ConnorBaker/nix-tujob/commit/58654c2382acf3fb4a155d7bc9fc328fea1c4c49) |
| Nixpkgs CUDA branch `932b5407` | Six packaged CUDA 13.5.37 checks on each architecture, including process and options files, plus two CUDA 12.6.85 checks on x86-64. Six Rust tests passed on each architecture. [Published pin](https://github.com/ConnorBaker/nixpkgs/commit/932b54078911b4b5c8e28f00143be3e0cac5d3ab) |

The archive cursor follow-up passed 546 Verus items and the native Rust
gate on each architecture. Kani passed 45 harnesses and reached 101
required covers per architecture. Both Linux process checks passed.
Kani and process ran on the snapshot before the final Verus-only
stable-image simplification. The consumer checks above used `1f828fbc`.
[Archive cursor revision](https://github.com/ConnorBaker/tool-wrapper/commit/ad2e376eb5f4f878dcdeb950d8555f80d3158502)

1. **Signal setup and restoration — checked.** Verus checks the production
   `LinuxSignalIo` bodies under primitive Linux and libc contracts. Each
   returning call preserves its actual operands, saved ABI values and exact
   errno. The call observations supply the existing phase, the restorable
   mask and the pending-set sample. The proof covers the libc projection
   of reserved signals. Linux delivery, handler effects, and concurrent
   changes to signal state remain environmental.
   [Native Verus bridge](../proof/native_signals.rs) · [Signal assumptions](./io-model.md#process-effects)
   Kani runs the production `LinuxSignalIo` methods with independent saved masks, dispositions and errno outcomes. Changing the restored mask, skipping the second restoration after the first fails, or returning the second errno when both fail each failed verification. Seven named cases require reachable setup, rollback and restoration outcomes. [Native methods](../src/process.rs) · [Driver](../src/process/signals.rs)
2. **Producer to filesystem — checked under the native effect contracts.** Direct and publication drivers consume the exact wait result. The proofs tie postprocessing to the original editor and target. A Linux trace checks that the edited inode is the vendor's, a failed staged-file sync stops before rename, and an injected failure before the rename reaches the kernel preserves the old destination and its original errno. Deliberate wrong-target, early-sync and reversed-rename mutations failed. [Composition theorems](../proof/lib.rs) · [Native conformance](../nix/tests/producer_effects.py)
3. **Published source and consumer pins.** On 2026-12-04, both consumers pinned the published library commit `973440fa`. A fresh GitHub archive and both Nix pins matched the source hash `sha256-yL0v/Wl+3GeR4zWYImuWzMb+pbHjXX05RebZB8s4ROc=`. [Library revision](https://github.com/ConnorBaker/tool-wrapper/commit/973440fa3dba1cfe64cfaacaeed92d3db7b4c21c)

| Published revision | Checks on each of aarch64-linux and x86_64-linux |
| --- | --- |
| Library `973440fa` | All six flake checks passed. Verus reported 321 main-root items plus one separate SysV theorem. Kani passed 35 harnesses and all 72 named covers. Rust passed 85 all-feature and 36 core-only tests. |
| tujob main `b0a898b7` | All 33 release targets linked. All 236 tests in the full native release check passed, including the nine focused response, archive and lifecycle cases. [Published pin](https://github.com/ConnorBaker/nix-tujob/commit/b0a898b7b3ed9311379e12ad2ec3193140ee0dee) |
| Nixpkgs `cuda-tool-wrappers-rust-deps` at `f51336f73168` | Ten packaged checks passed, covering all seven installed shims. The separate CUDA 13.4 NVRTC and nvJitLink check produced byte-identical PTX and cubins across architectures and working directories. [Published pin](https://github.com/ConnorBaker/nixpkgs/commit/f51336f73168be4d67da7b7d0ad8f49fd3a8a6f9) |

The [numbered property inventory](#properties-verified-in-rust) covers the wider
library. The [13 simplification proposals and their dispositions](./simplification.md#implementation-draft)
track implemented changes, measured alternatives and dependency work. The
[remaining obligations](#remaining-proof-obligations) describe what each
stronger whole-program claim would require.

## Process lifecycle

The public contract gives the result at each API boundary, including the
distinction between a failed launch and a vendor that exits 127. Supervision
requires a single-threaded wrapper with exclusive responsibility for reaping
its direct child and for consuming blocked `SIGCHLD`. The model represents
kernel calls by their observations, errors and attempted effects. Verus checks what the production Rust does
for observations allowed by those contracts. [Caller-visible outcomes](./wrappers.md#invocation-semantics)
[Linux observations](./io-model.md#process-effects)

| Application property | Verified production behavior | Linux evidence and assumptions |
| --- | --- | --- |
| Keep the launch target and forwarding target consistent | The native probes refine one terminal-group decision that sets the command's group and selects the forwarding policy. The source-linked terminal scope preserves earlier descriptor samples and retires the exact temporary open slot on both returning branches. The pinned compiler check follows the drop on nonpositive local PGID and the ownership move to rustix before the standard streams. Removing the early drop fails the returning-state proof and the compiler check. Verus follows the exact argument through Rust's pinned storage and the fork child's returning `setpgid` call. Mutations that probe stdin for stdout, omit the no-controlling-terminal flag, or replace the group argument with zero fail verification. Every poll and cleanup operation uses the identity derived from the spawned handle. A consuming wait is the final access. Forwarding a shared-group continue requires a poll of that child after receipt. Each suspension must match the actual stop delivery and child wait observation. | The theorem uses the sampled terminal observations and assumes a truthful `/dev/tty` binding and the inherited command field. The shared device proof supplies the pinned std/libc open operands and exact retry prefix. The terminal, lease, spawn and release steps use one descriptor actor. The getpgrp proof checks the four request and return paths, including the GNU AArch64 error projection. The returning driver derives the command's group from the exact local and foreground replies. If the foreground group differs, the raw standard-stream probes follow 2, 0 and 1 and stop at the first positive result. The group and command field remain tied to that prefix on launch rejection and after supervision. The scope assumes finite returning interruptions, stable descriptor ownership and Linux close semantics. The GNU AArch64 errno storage remains an external libc effect. Later group changes remain environment effects. Linux reserves an unreaped child's PID while the wrapper owns reaping. Group signals address the membership at send time. PTY tests exercise a conflicting group setting, closed stderr, Ctrl-C, Ctrl-Z, shell foregrounding and both session-leader and group hangups. [Group policy](../src/process/group.rs) [Native group refinement](../proof/native_group.rs) [Compiler cleanup check](../nix/tests/editor-unwind.py) [Native effects](./io-model.md#process-effects) [PTY tests](../nix/tests/supervision.py) |
| Observe exit even when notifications coalesce | Each blocking receive reaches persistent signal availability at a finite schedule position unless it has already left the wait. Completed nonterminal iterations decrease the time remaining to waitability. The public exit status comes from the consuming wait on the exact fork handle, including after a continue repoll. A reaped cleanup result carries the same provenance, with the probe or final wait flags and the full initialized word. A receipt with the same PID and a different handle identity, or an altered raw status bit, fails verification. The native adapter proves the exact raw wait request, initialized status use, and the finite interrupt prefix through pinned rustix. The Linux kernel supplies the owned child's wait sample and the first eligible terminal word. An earlier sibling receipt can leave a fresh pending notification or consume a coalesced wake whose terminal word is already available. | Assumes exclusive reaping and `SIGCHLD` consumption, eventually waitable child and notification, weak fairness for continuously enabled work, returning syscall retries and eventual resumption after a stop. The fairness premise fixes no signal delivery order. A gated Linux test exercises exit on either side of consuming an earlier notification. [Wake model](../src/process/wake.rs) [Loop](../src/process/supervision.rs) [Wait refinement](../proof/native_wait.rs) [Linux test](../nix/tests/supervision.py) |
| Preserve caller state across launch and failure | The parent blocks the watched signals, saves the mask and `SIGCHLD` action, and installs a hook carrying those original values. The child arms parent-death protection, rechecks its parent and restores the saved state before proceeding to exec. Every ordinary post-setup parent return attempts both restorations for the original pair before disarming the guard. | Rust and Linux perform fork, hook invocation, exec, signal delivery and mask changes. Native tests observe reparenting before registration, parent death after exec, and a pending signal becoming deliverable on failed launch. [Launch protocol](../src/process/launch.rs) [Child lifetime tests](../nix/tests/process_lifecycle.py) [Signal fixtures](../nix/tests/contracts.rs) |
| Preserve the vendor's termination and distinguish launch errors | A terminal poll supplies the exact wait word. The raw word controls completion, re-raise, fallback and the adapter's exit byte. A reported launch error maps to 127 at the convenience API. The detailed API retains its error or actual child status. | An arbitrary adapter chooses what to return. The exit-byte theorem applies when it returns the supervised result unchanged. Kani compares decoding with Unix `ExitStatus`. Linux distinguishes actual `SIGTERM` death from normal exit 143. [Decoder](../src/process/child.rs) [Completion](../src/process/completion.rs) [Entry theorem](../src/process/entry.rs) [Kani](../proof/kani.rs) |
| Preserve failures and release resources before propagation | Cleanup probes the owned child before any kill and preserves the first fatal error. Completion runs once after an exact zero child wait, successful signal restoration and scratch release. On child failure the unused callback drops before status propagation. | Verus checks cleanup against the pinned raw wait adapter. A traced stop admits termination during the probe and keeps the final wait open. Only the exact terminal word can produce `Reaped`. The blocking phase assumes finite returning interruptions and eventual waitability. A failed cleanup syscall can leave an outstanding child. A successful direct child can leave descendants holding a lease. Native fixtures check a traced stop, cleanup with a live sibling and forwarding to group members. [Native wait](../proof/native_wait.rs) [Cleanup](../src/process/reap.rs) [Process tests](../src/process/tests.rs) [Group tests](../nix/tests/process_lifecycle.py) |

### Lifecycle proof boundary

The source-linked `Tool::run_command` entry carries the supplied command,
borrowed lease and live PID from one architecture-specific Rustix `getpid`
query through the concrete Linux parent adapter. The terminal probes select
one group. The pinned Rust setter stores that group on the same command
that receives the supervisor hook and reaches guarded spawn. The stored
field is also the one the pinned fork child reads. The wrapper appends its
hook after any caller hooks and successful lease registration. It captures
the same PID, previous mask and previous `SIGCHLD` action that the parent
saved. A failed duplicate retains its error and prevents supervisor hook
registration and spawn.

The GNU and musl constructors build the same LP64 watched mask from the
production member table. Parent setup, guarded spawn and synchronous
receipt use that value. Parent signal setup retains the original errno and
distinguishes a failed block from a failed disposition change with a mask
rollback attempt. Ordinary post-setup returns preserve the exact result of
both restoration calls against that saved pair. The pinned libc and Linux
signal projections derive the exact eight-byte syscall mask, input filtering
on GNU and saved-mask filtering on musl. Each raw mask or action receipt
carries the pending-set sample from its effect. The SIGCHLD action captures
the supported fields and restores their kernel projection under the same
libc. The pinned Linux action check rejects writes for `SIGKILL` and
`SIGSTOP` with `EINVAL`. Installing an explicit ignore, or a default for a
signal in Linux's default-ignore class, purges the signal's membership
sampled at that effect. The current set may include
later arrivals. The schedule's pending bit derives from SIGCHLD membership
in the native set. The [guarded arrival proof](../src/process/wake.rs)
admits arrival before or after an unrelated action's effect and rules out
returning with that notification missing. The job-control model uses the
same projected action, including
musl's possible initial unmask of signals 33 and 34. Its returning queue
sequence uses the pinned libc syscall ABI to derive an exact Linux
`getpid`, `gettid` and `tgkill` prefix and preserves the first errno.
Successful setup establishes the blocked `SIGCHLD` and default child
disposition with neither suppression nor automatic reaping. The raw
setup observation and successful fork receipt establish the live wait
guard, under stable parent signal configuration across the fork. The
stop adapter uses the same native ABI projection and preserves this
guard. An admitted child may become waitable during a stop and its
notification remains pending until consumed. Live C buffers, exclusive
signal-state ownership and receipt, and actual Linux delivery and
scheduling remain environmental.
[Mask projection](../proof/raw_signals.rs) · [Action projection](../proof/raw_sigaction.rs) ·
[Source connection](../nix/raw-signals.sh) · [Domain law](./design.md#deriving-native-signal-state)

The parent fork receipt derives its returned calling-thread mask from the
pinned GNU and musl operations. GNU saves the full mask around clone and
musl nests a full-mask scope inside an application-mask scope. The source
check retains the raw mask inputs, eight-byte size, slot ownership,
syscall arguments and scope order for both ABIs. With initialized saves
and stable atfork effects, a failed restore can leave additional signals
blocked and preserves the wait guard. The outer restore's success gives
the exact original mask under Linux's normalized mask storage.
Both libcs ignore internal mask syscall errors. A failed save can leave
uninitialized storage and invalidate the guard even after a successful
fork. In the returning musl model, a successful outer restore can hide
an interval when an uninitialized inner restore lost the guard. A mask
check after fork observes only the returned state. Admission assumes the
raw saves complete successfully and that other participants preserve the
calling thread's mask and disposition. The proof checks the intermediate
mask cuts before applying the guarded Linux pending-set contract. The
same parent pending state reaches the new child admission on success and
returns to the signal adapter before restoration on failure. Only admission provides a
new child timing epoch. A wait for an exec-failed child can reap its
status without consuming SIGCHLD. This contract assumes no other receiver
drains the shared or thread-local queue. The wrapper's report uses the
original Rust launch result. Swapping the GNU save and restore
in the pinned C body fails the exact operation order proof.
[Native fork proof](../proof/fork_mask.rs) · [Source connection](../nix/fork-mask.sh) · [Launch receipt](../proof/launch_channel.rs)

Adding `SA_NOCLDWAIT` to production setup fails the child-admission
guarantee. Replacing job control's unblock with a block fails the exact
raw mask-call assertion.
[Setup](../proof/native_signals.rs) · [Stop](../proof/native_stop.rs)

A successful guarded spawn carries the handle, PID and exact output peers
into the shared supervision and cleanup driver. Its admission derives pipe
presence from the owned descriptor identities. Wait, signal receipt,
forwarding and job control advance one Linux schedule for that owned child.
The ordered native history retains the action and mask syscalls, including
an incidental libc unmask, and the raw PID, TID, queue and returning errno
observations. The suspension law admits only the returning install prefix
or the exact queue, eligibility, reblock and restoration sequence allowed
by those observations. The proof uses the same history to place a matched
suspension after polling and before receipt or failure cleanup.
The detailed report gives the exact terminal word or the original failure
and its cleanup result. A failed suspension requires the matching child
stop and signal request before the first stop action. The launch history
must grow strictly between setup and restoration for an admitted child.
Cleanup uses the same child and retains an
unrestored job-control disposition. After accounting, the same owned
handle releases exactly those returned output descriptors before normal
parent signal restoration. Stdin had already been released by the launch
adapter.
[Concrete parent refinement](../proof/native_parent.rs) ·
[Native signal setup](../proof/native_signals.rs) ·
[Descriptor refinement](../proof/native_pipes.rs)

The parent launch follows the pinned Rust fork channel with the descriptor
table prepared by the stdio guard. Its origin records the same newborn
process, configured command and inherited descriptor table for the
positive parent and zero child projections. The pinned environment read
guard also supplies the child's inherited environment at that fork.
The parent releases the guard before closing its writer and retries
interrupted receives. A failed fork drops the guard before the private
descriptors. The zero branch sets abort-on-panic and forgets the guard
before closing the reader, preserving the inherited environment without
an unlock in the fork child. Replacing the child's `mem::forget` with
`drop` fails the fork trace law. A complete valid error record supplies
the original errno after waiting for the same child. EOF admits that
child's actual Rust Process for supervision under the exclusive-wait
premise. A successful exec closes a marked writer. An early exit or signal
death can also close the writer without a packet. The public outcome follows the child's terminal
wait word. Other read, packet and asserted wait failures take Rust's
nonreturning paths. Changing the pinned resolver to admit a one-byte
record fails Verus.
[Private fork protocol](../proof/launch_channel.rs) ·
[Process admission](../proof/native_pipes.rs)

The parent uses the pinned Rustix duplication request to obtain a new
close-on-exec owner above stderr with the same description, bytes and seek
offset as the borrowed descriptor. The child uses the registered ordinal
on the same command to reach the retained owners. The pinned hook clears
close-on-exec through `F_SETFD` in capture order. An error preserves the
acknowledged flag prefix and carries the first errno into the private
channel. The shared callback visitor projects the exact pass from the
native call history at this hook. Its direct path retains the same
failure. Substituting errno 5 after a rejected lease operation or failed
caller-state restoration fails the callback proof on either path.
All earlier callbacks must return successfully before the saved
supervisor hook runs. Installing the supervisor ahead of the optional
lease fails Verus at the public driver's spawn call. Duplicating below
stderr and inverting the requested descriptor flag each fail the native
descriptor refinement.
[Native lease and hook refinement](../proof/native_parent.rs) ·
[Private channel](../proof/launch_channel.rs) ·
[Shared Rustix descriptor refinement](../proof/response_stage.rs)

One fork-child state carries the descriptor table through stdio remapping,
the cwd change, every returning hook and image replacement. The child's
table and the channel agree on the original private socket. After the
child closes the read endpoint, its table is the inherited table plus
one fresh close-on-exec writer. Typed hook owners remain bound to their
original descriptions in the inherited table, so none can target this
writer. Modeled caller hooks preserve its slot and binding. Successful
exec omits the writer from its installed image. The installed image
projects the actual ready table of the same child, so retained response
inputs stay available after replacement when intervening callbacks
preserve their bindings and the enabled flags. The zero-side projection
runs this source-linked child body after the exact close of the reader.
It derives the group and execution views from the newborn’s PID. The
pinned `setpgid(0, ...)` targets that process. Descriptor moves, the
directory change, returning hooks and the environment installation
preserve the PID, so the installed image identifies the same process
that the parent admits and waits for. Changing Rust to request
`setpgid(1, ...)` fails the native group refinement.
The kernel supplies the authentic birth and isolated inherited state,
packet and EOF delivery, and progress under the exclusive-wait premise.
The exact program and ordered argument words come from the same native
command's C string and sole-null-terminated array. The pinned child reads
them through Rust's execution getters before entering libc lookup. A
successful transfer identifies the original request on that fork origin;
the checked libc law governs any script fallback's replacement arguments.
Replacing the pinned program getter with a constant fails its source
refinement. The fork records the original process environment and the
optional array captured from the command environment. The captured array
uses the inherited snapshot at capture time, ordered after the command's
edits. The later fork guard supplies its own live environment observation.
Rust's sticky NUL flag rejects invalid values before its stream setup and
fork. A wrapper reservation error can return before Rust sees the command.
Inverting the pinned NUL guard fails the returning spawn law. At exec the
borrowed override supplies the installed image's environment after the
callbacks have returned. With no override the lookup uses the live
environment at exec, including modifications by earlier callbacks.
The same fork origin supplies the configured group and user IDs to the
pinned credential sequence and the optional directory to Rust's cwd
getter. Credential failure suppresses the directory operation and later
steps. Directory failure suppresses group setup, hooks, and exec. The
returning error uses the exact child packet when the child reaches its
writer. Lock observations, CStringArray storage, native authorization
and successful directory bindings remain environmental premises.
[Child setup](../proof/child_setup.rs) · [Installed child](../proof/launch_channel.rs)
[Command words](../proof/command_runtime.rs) · [Admission](io-model.md#supervised-command-admission)

The aarch64 GNU fixture observes a single signal set at both the eight-byte
kernel block and wait calls and compares the sampled PID with the vendor's
parent PID. The model relies on Linux keeping an unreaped PID assigned to
the owned child, exclusive reaping and signal receipt, and finite returning
observations under the stated wait progress and delivery assumptions.
[Native child refinement](../proof/native_child.rs) ·
[Source adapters](../nix/native-child.nix)

The production post-drop MIR connects the launched guard's borrow to the
owned `LinuxLaunch` temporary, and checks its destruction on the unwind
edge before either owning command's cleanup. While supervision still owns
the child handle, cleanup drops it before the parent guard. Verus follows
the guarded driver's saved pair into the destructor and proves the two
restoration replies on returning native calls from the ready phase. Normal
release clears the saved pair, and an armed destructor takes the pair and
attempts disposition and mask in order. The MIR check covers both panic
strategies and rejects a source mutation that wraps the guard in
`ManuallyDrop`. Progress through earlier callbacks, native operations and
destructors, and Rust's execution of the checked cleanup edges are external
contracts. A second escaping cleanup panic terminates the process. An
aborting panic traverses no unwind edge. Earlier partial restoration may
already have changed signal state before unwinding.
[Unwind law](./io-model.md#parent-signal-restoration-during-unwinding) ·
[Compiler cleanup check](../nix/tests/editor-unwind.py) ·
[Entry and delivery refinement](../proof/native_delivery.rs) ·
[Pinned branches](../nix/native-delivery.nix) · [Linux fixture](../nix/tests/process_lifecycle.py)

For a caller-configured supervised command, the native launch law starts
with the cwd and environment configured on that command. Setting cwd with
a NUL makes the command invalid even if a later call replaces the cwd.
Only final serialized environment entries can add an environment NUL
failure. Capture precedes that check. Rejection returns Rust's
`InvalidInput` before Rust stdio setup or fork. The wrapper can already
have taken its descriptor and signal guards, which still follow their
restoration laws.

An unchanged environment uses the child's inherited `environ` pointer
and preserves its complete vector, including malformed entries, order,
and duplicate keys. An environment override without clear takes a
protected snapshot before fork. The first equals sign after byte zero divides an inherited
entry. A record without such a separator is skipped, and the last
inherited value for each byte key wins. Final caller edits override or
remove these values. Clear starts with an empty map. The child uses
`key=value` strings in byte-key order, including a distinct empty vector
for a cleared environment with no entries.

The registered wrapper hook forces the pinned Rust fork path. In the
child, descriptor setup and stable credential operations precede the
optional single `chdir`. Its returning error stops subsequent setup and
hooks with the original errno. Explicit supplementary groups, chroot,
setsid and pidfd are outside the stable projection. Process group and
signal setup precede
registered hooks. Each returning hook sees the current cwd and environment,
and the first hook error ends the launch protocol. After the hooks, exec
uses the final cwd and inherited environment they left in place, or the
captured override if one is configured. A returning exec error restores
the exact pre-install environment pointer after saving the errno. The
parent does not inherit child cwd or environment changes.
The pinned SIGPIPE reset starts the hook sequence with its own result.
A failed signal or descriptor call leaves a pending errno until the
matching read. Observing the child at that point preserves the pending
value. The hook loop carries the resolved state from one callback to the
next. Assuming every child observation has already resolved errno would
rule out every returning failure between the call and that read. Verus
now rejects that conclusion for both the direct and supervised adapters.
[Signal and descriptor calls](../proof/native_invocation.rs) ·
[Hook boundaries](../proof/native_parent.rs) ·
[Source-linked launch refinement](../proof/supervised_command.rs) ·
[Pinned Rust and wrapper adapters](../nix/supervised-command.sh) ·
[Both-architecture process fixture](../nix/tests/inherited-environment.py)

The proof uses the pinned byte-string, BTreeMap, allocation and C-array
representations, with lexicographic iteration and terminating null
pointers. The fork contract supplies separate child memory and cwd
state, retained bytes and registered callbacks. Lawful environment access
makes the lock-protected snapshot and inherited fork view coherent.
The child prefix uses the named descriptor, credential, session and
signal effects. Linux resolves `chdir` from the child's root and cwd and
returns its error when it fails. The libc `execvp` call uses the actual cwd,
program, argv and `environ` at dispatch. The libc lookup refinement below
checks how the pinned libraries turn these operands into ordered kernel attempts. Hook effects, premature termination,
kernel progress and the failure channel's progress remain in the
lifecycle boundary. The fixture distinguishes environment application
before hooks, discarded environment order, and execution after cwd or
hook failure. The verifier also rejects an inverted clear guard and a
child setup that skips `chdir`.

The pinned GNU 2.44 and musl 1.2.6 lookup adapters refine the
[program lookup law](./io-model.md#program-lookup-and-image-replacement)
through the exact `execvp` environment argument and their native
`execve` operand projections. The proof derives the first live PATH
binding, each candidate and the result after any finite returning search.
The GNU `ENOEXEC` case contributes a shell attempt with the candidate
pathname and the original argument suffix. Its failure retains the raw
reply for that candidate. The musl trace has no such attempt. The source
check uses the patched Nixpkgs libcs and includes the GNU default path
and per-thread stack allocation cutoff. Advancing past the colon when
skipping an oversized GNU field fails the candidate-position proof.
Live C storage, stable cwd and environment through lookup, thread-local
errno, compiler and ABI behavior, and Linux request effects remain
premises. The source-linked Rust child dispatcher calls the verified
lookup on its current environment, cwd and ready table. The high-level
launch event derives its installed image from the successful raw call,
including the shell arguments when GNU has used its fallback. The raw
execution receipt carries the submitted pathname, arguments and environment,
the surviving descriptors, the post-exec SIGPIPE disposition and the
same process, directory and blocked signals. Interpretation by a
kernel-selected script or binary loader is under the Linux image
contract. Substituting an empty argument vector in the extracted Rust
call violates the launch event's argument law.
[Lookup refinement](../proof/execvp.rs) · [Pinned source](../nix/execvp.py)

The supervised entry registers its own child hook on the command it
passes to Rust. Once argument and environment validation and Rust stdio
setup have succeeded, this hook makes Rust's `posix_spawn` predicate decline
the fast path. The private fork channel is the only next launch route for
these entry points. The guarded spawn path checks that predicate on the
same command with the registered hook, immediately after stream setup.
Removing the closure test from pinned Rust allows the fast branch and
fails the source-linked fork admission check.
The wrapper's in-place `Tool::exec` takes the native exec entry directly.
[Native admission](../proof/native_pipes.rs) · [Pinned source](../nix/native-pipes.nix)

Stable caller options can request a UID and GID. The child first
configures stdio. It then applies a requested GID. A requested UID
makes Rust attempt to clear supplementary groups with `setgroups(0,
NULL)` before applying the UID. Rust continues past `EPERM` only for that
group-clear operation. An accepted `EPERM` leaves the supplementary
groups inherited. Any other returning error stops the remaining setup,
including cwd, process-group setup, hooks and exec, with the same errno.
An earlier successful credential change remains in the child until it
exits. A returning failure of the same setup in `Tool::exec` can leave
earlier changes in the caller process.

For one admitted fork child, an ordinary return from native setup reports
the first fatal error in the order of descriptor moves, credential
changes, optional cwd, and the configured process group. Each attempted
phase leaves its own completed effects in that child, including any
successful prefix of a phase ending in error. Later phases have no
effects. After setup succeeds, Rust initializes its selected SIGPIPE
policy before invoking the registered hooks. A returning failure in any
of these phases prevents the hooks and the exec attempt. A successful
setup preserves the original command's standard-stream identity, the cwd
selected by that command, and the group's configured argument. The checked setup calls preserve the other child-state projections used
here. The pinned prefix joins the guarded remap,
credential, cwd and process-group refinements with the same incoming child
projection. Each failure returns before signal initialization, the hooks
and exec. The standard-descriptor moves preserve all higher descriptors,
including the private close-on-exec error socket. The pinned default
SIGPIPE reset, returning hooks and exec tail compose with that prefix.
A returning OS failure retains the failing operation's errno separately
from the attempted packet and the native exit or abort decision. In
`launch_channel::paired_reply` the two projections have the same
origin, endpoints and pre-fork trace. A successful receive carries
the queued record or the observed EOF. The proof derives admission of
the same PID, a consuming wait and exact reported errno, or the read or
wait failure at which Rust panics. Either read or wait can fail after
a successful send. Substituting the missing
errno fallback for an earlier hook error fails the writer contract.

When the launch log is unchanged, [the guard](../src/process/stdio.rs)
and [stream setup](../proof/native_pipes.rs) identify the deciding reply
in the existing syscall history. [The projection](../proof/native_stdio_guard.rs)
skips cleanup closes, their optional validity probes and musl's zero-minimum
duplication probe. A fallback supplying the result still counts. A failed
reservation takes precedence over a NUL in the command. For invalid
input the history must contain this attempt's successful check or
placeholder open for slot 2. Group configuration, lease attachment and
supervisor registration preserve the supplied command's NUL condition,
including Rust's environment capture. [The pinned validation branch](../nix/native-pipes.nix) reports a NUL as
invalid input without a raw errno. [The session](../src/process/launch.rs)
carries the cause to the [public report](../proof/native_parent.rs).
Replacing reservation failure with invalid input, returning a fixed errno
from stream setup or relabeling the NUL error as unexpected pipes fails
the corresponding contract. Reusing offset zero, citing slot 1 or
clearing the NUL flag on group selection also fails verification.

On a returning rejection, [the parent](../proof/native_parent.rs) carries
the channel observations through signal restoration into the library
report. [The pipe adapter](../proof/native_pipes.rs) records the actual
trace at entry and return. [The error type](../proof/native_stdio_guard.rs)
gives the OS number its meaning for descriptor setup and channel errors.
Under the same delivery premises, `launch_channel::reported_child`
derives the public outcome from the child transfer. A reported failure
carries its original errno in the report and library result. A returning
parent admits the same handle and PID after an unreported exit or abort.
There is no assumption that this launch was rejected.
Swapping ENOENT and EACCES in both conversion directions still round-trips
but fails the parent report law. Rust's raw OS error representation,
private endpoint isolation and intact transport remain external contracts.

Caller callbacks here supply the OS errno projection. The packet encoder
separately maps an absent raw errno to EINVAL. Exec replacement sends
no packet and closes only a marked private writer. The process-group failure mutant bypasses its native error and
violates the prefix law. [Pinned prefix](../nix/child-setup.sh) ·
[Composition](../proof/child_setup.rs) · [Private error writer](../proof/launch_channel.rs)

The wrapper registers its parent-death signal after credential setup.
Linux can clear an earlier registration when effective or filesystem
IDs change. The registration survives ordinary exec and can be cleared
again by a set-ID or file-capability exec. The writer proof requires that
arbitrary caller hooks preserve the private descriptor. A hook that
does not return follows its own terminal effect. The verification reads
the supervisor's last hook from the child command snapshot taken at fork,
before Rust can admit a parent handle. The hook's direct exit when its
parent has changed leaves the error channel without a packet. The parent
may then obtain the direct child handle and observe status 127 at wait.
[Parent-death signal contract](https://www.man7.org/linux/man-pages/man2/PR_SET_PDEATHSIG.2const.html)

The fork child applies cwd after credential setup. It then uses the
process group that the wrapper derived from terminal observations. This
overrides the caller's earlier group field. Rust's configured SIGPIPE
initialization follows before child hooks. Supplementary group lists,
chroot, new session and pidfd are unstable Rust command extensions at
this pin. They are outside the supported stable command law. Arbitrary
caller hooks can make additional effects under their own contracts.

The kernel decides whether namespace, saved IDs and capabilities allow
a credential change. A successful setter establishes the requested
effective ID, and a successful group clear empties the supplementary
list. Real and saved IDs, capabilities and libc's multithread
credential synchronization remain external semantics.
[Source extraction](../nix/command-setup.sh) · [Refinement](../proof/command_setup.rs) ·
[Native fixture](../nix/tests/credential_setup.py) · [UID](https://man7.org/linux/man-pages/man2/setuid.2.html) ·
[GID](https://man7.org/linux/man-pages/man2/setgid.2.html) ·
[Supplementary groups](https://man7.org/linux/man-pages/man2/setgroups.2.html)

The launch driver admits each operation from the preceding stage and uses the
same saved signal state for the child hook and the parent guard. The session
owns the spawned child from polling through cleanup. Each operation requires
a phase that permits it and preserves the session's identity and group
policy. A terminal poll closes both supervision and cleanup. An uncertain
final cleanup wait also closes access. The current observation determines
the report. PID reservation while access is open and group membership at the
time of a send are Linux premises. [Session](../src/process/supervision.rs) ·
[Native effects](./io-model.md#process-effects)
For the optional lease, the native runner passes the borrowed file and the
same mutable command directly into the launch driver. An absent lease leaves
descriptor captures unchanged. A failed duplicate preserves its error and
prevents the supervision hook and spawn. The success law adds one fresh,
close-on-exec owner of the same open file description. The closed-stderr
fixture distinguishes this from reopening the file by holding an exclusive
lock on the original descriptor and acquiring it through the inherited one.
It observes the lease only in an above-stderr slot in the child and sees
only the original slot in the parent once the command is dropped. Native
fault injection checks exact `EMFILE` and `EINTR`, successful restoration
and the absence of a spawn syscall. [Capture](../src/files/inheritance.rs)
· [Kernel fixture](../nix/tests/contracts.rs) · [Fault fixture](../nix/tests/descriptor_effects.py)

The composition theorem follows the exact wait word into completion, direct
edit and publication, and into the byte from a returning wrapper whose
adapter passes that result through. It also covers reported launch errors,
supervision errors and callback errors. [Launch](../src/process/launch.rs) ·
[Cleanup](../src/process/reap.rs) · [Composition](../proof/lib.rs)

Nonreturning exec, fatal signals and any core dump are Linux effects. The
proof assumes Rust runs the installed hooks with their captured values and
that the system calls have their documented effects. Rust 1.99.1 configures
the child's process group before invoking the registered hooks. Its error
channel reports a raw errno for a returned hook error and uses `EINVAL` for
a hook error lacking one. A handle returned after channel EOF may represent
a child that exited before exec. The native fixture distinguishes these
observations and a real exit 127.
[Rust spawn implementation](https://github.com/rust-lang/rust/blob/1.99.1/library/std/src/sys/process/unix/unix.rs) · [Fixture](../nix/tests/process_lifecycle.py)
For an ordinary stable Rust command, the private fork channel reserves two
fresh connected sequenced-packet endpoints. The direct Linux request
allocates both with close-on-exec. On `EINVAL` or `EPROTONOSUPPORT`, the pinned
musl path retries without the flag, then independently sets it on each
returned slot. Musl ignores both flag replies. The proof retains the original
failure, retry, both flag replies, and each affected descriptor cut in one
native history. A successful exec consumes the writer when the flag was set
and inherits its same description when the flag write failed. The launch
guard reserves the standard slots, so neither
endpoint is a standard descriptor. A socket pair or fork error is the
launch error, and the parent releases any pair it acquired. A successful fork transfers the same
descriptions to the child, while each process releases the opposite endpoint.
The child writes one eight-byte record for a returning setup error and calls
`_exit(1)` if the write succeeds. The record carries the original errno,
or `EINVAL` when there is no raw errno. A failed write triggers the runtime
abort path.

The parent retries an interrupted receive on that same endpoint.
EOF admits the exact forked child for supervision. The child's subsequent
wait status remains independent of the preceding EOF, which can follow
image replacement or pre-exec death. A valid error record requires a
consuming wait on that child before returning its errno. The wait retries
only when interrupted. A hard receive error or a short record attempts
the same wait and then panics. A wrong footer panics before wait. A hard
wait error also reaches a Rust assertion. A panic may unwind or abort
according to the caller's runtime.

These laws assume the libc call bridge supplies a truthful errno on
failure and fork gives both continuations the same initial descriptor
descriptions. Registered atfork handlers and concurrent code preserve all
represented slots through fork birth and the returning continuation. Hooks
preserve the private channel. The parent retains exclusive reaping of the
identified child. Normal endpoint drops use the owned-descriptor close
contract. Linux provides the allocation and flag effects, ordered whole
sequenced packets, inherited descriptor descriptions, and consuming waits.
Conditional progress additionally needs a peer close or packet, a waitable
child where needed, and finite interruption. An unmarked writer may survive
exec and delay the parent’s EOF. Rust's optional unstable
pidfd setting precedes this receiver with its own ancillary exchange and
has a separate obligation. The verifier rejects dropping `SOCK_CLOEXEC`
and returning a valid packet's errno before the consuming wait. The
fallback proof rejects marking the reader twice or returning a flag-write
errno after the pair succeeded. The native fixture injects pair and fork
failures, receive and wait interruption, and observes both endpoint
releases and the exact eight bytes.
[Source-linked refinement](../proof/launch_channel.rs) ·
[Pinned adapters](../nix/launch-channel.sh) ·
[Native fixture](../nix/tests/process_lifecycle.py) ·
[Socket allocation](https://man7.org/linux/man-pages/man2/socketpair.2.html) ·
[Packet delivery](https://man7.org/linux/man-pages/man7/unix.7.html) ·
[Fork](https://man7.org/linux/man-pages/man2/fork.2.html) ·
[Wait](https://man7.org/linux/man-pages/man2/waitpid.2.html)

The wake model makes no deadline promise for a vendor that keeps running or
a job that remains stopped. A later signal delivery during parent mask
restoration can also prevent the wrapper from returning. [Launch](../src/process/launch.rs)
[Wait and cleanup](../src/process/reap.rs) [Linux observations](./io-model.md#process-effects)

## Choice of verifier

Some client laws follow directly from public contracts. After the first
store-hash normalization, the scanner predicate is false. The second call's
postcondition then implies that its return is false and every byte is
unchanged. For scratch acquisition, a single verified `From` conversion
preserves the original I/O error. The driver can use ordinary Rust `?` at
each syscall. The induction needed to establish a contract belongs with
the implementation so each caller can use the result directly.
[Client laws](../proof/lib.rs) · [Scratch error conversion](../src/scratch/prepare.rs) · [Pinned Verus conversion contracts](https://raw.githubusercontent.com/verus-lang/verus/f823b28/source/vstd/std_specs/convert.rs)

The Kani runner harness supplies arbitrary observations at the launch boundary
and compares the report returned by the native runner. It checks every field,
including the identity of an original boxed error, and checks the command,
parent PID, watched mask and lease passed into launch. Verus proves the launch driver over its
effect contracts. Kani can generate a verified stub from a contract proved
by Kani, which would require its own Rust contract for this driver. The
completion harness observes the release order of the command, scratch lease
and callback. [Runner](../proof/producer_runner.rs) · [Completion harness](../proof/completion_kani.rs) · [Pinned Kani contract guide](https://github.com/model-checking/kani/blob/kani-0.68.0/docs/src/reference/experimental/contracts.md)

Keep the mathematical rule with the code that establishes it. In the archive
index, a retained header has an absolute offset and bytes equal to the source
image at that offset. The collector proves that fact as it retains each header.
The sparse reader uses it to prove that a sub-slice has the requested file
coordinates for any number of headers. Keep induction and sequence reasoning in
local Verus lemmas. Opaque predicates and local `reveal` calls let a proof open
a recursive definition where it needs one more step.
[Index](../src/archive/index.rs) [Collection](../src/archive/thin.rs)
[Verus unfolding rules](https://verus-lang.github.io/verus/guide/reference-reveal-hide.html)

Use Kani where an independent observation can distinguish two implementations
that satisfy the same byte-equality assertion. For the GNU table, that
observation is the address of the returned slice. Generate the whole small
input family and check both acceptance and rejection. When investigating an
unexpectedly unreachable assertion, `kani::cover!` can show whether a
particular branch has a witness. Kani 0.68.0 returns success when an
assertion passes even if a cover is unsatisfiable. The flake checks that
each required lifecycle, descriptor, exit-status, signal-receipt, signal-restoration,
archive and response-owner outcome has a witness in its own harness. It also
requires every reported cover to be satisfied. The output includes the
standalone and dependency receipts, an archive-branch receipt and a separate
receipt for each linked libc model.
Removing an inventoried harness, duplicating its identifier, or moving a required witness into another harness fails the gate. Unwinding assertions stay enabled. [Check implementation](../nix/proof.nix) · [Required cases](../nix/kani-cases.json)
[Kani check and cover results](https://model-checking.github.io/kani/verification-results.html)
[Loop unwinding](https://model-checking.github.io/kani/tutorial-loop-unwinding.html)

Two alternatives are worth revisiting as the library grows. If several Cargo
crates start sharing verified types, `cargo verus` can follow the verified
crate graph and Cargo feature selections. Today the proof root imports the
production modules directly. If repeated verification of an expensive helper
starts dominating Kani, a `proof_for_contract` harness can check a contract
for use by `stub_verified` callers. For the thin-name harness, executing the
reader and validator together is what tests their agreement on the borrowed
address. [Verus Cargo integration](https://verus-lang.github.io/verus/guide/cargo_verus.html)
[Kani function contracts](https://model-checking.github.io/kani/crates/doc/kani/contracts/index.html)

Earlier Kani harnesses checked an escaped-byte GNU argument case and compared
the artifact range calculation with widened arithmetic. They detected a
dropped empty argument and a wrapping-add mutation. The native regression
covers the escaped byte, and Verus proves the artifact calculation at full
width. The earlier symbolic GNU round-trip experiment was inconclusive.
Verus now proves that round-trip for arbitrarily many NUL-free arguments.

One Kani harness checks the production raw wait-word decoder against the
pinned Unix standard library for every 32-bit input, including stop,
continue, exit, signal death and the core flag. Another runs wrapper entry
and completion with symbolic wait words, observed PIDs, syscall errors,
launch errors and callback outcomes. It checks the wait word, returned byte, original error, explicit scratch
release, the order of command, scratch and callback destruction, and signal
attempts. A symbolic position in the event history checks its contents at
every index, alongside a separate check on its length. Linux checks exercise the static musl shim.
[Kani harnesses](../proof/kani.rs) [Wait encoding](https://codebrowser.dev/glibc/glibc/bits/waitstatus.h.html)

A separate Cargo binary executes the public `process::exit_status` adapter
with symbolic wait words. The pinned Kani driver links a C model into this binary using its experimental C FFI support. Five linked C functions observe the ordered libc
calls, the handler, the signal number, the signal mask buffer and
`SIG_UNBLOCK`. Each function returns to Rust in this model. The harness
checks the fallback byte even when the calls fail. Linux process fixtures
exercise actual termination by signal. [Public ABI harness](../proof/exit_status.rs)
· [C observations](../proof/exit_status.c) · [Pinned Kani driver](https://github.com/model-checking/kani/blob/kani-0.68.0/kani-driver/src/args/mod.rs#L223-L226) · [Linux lifecycle](../nix/tests/process_lifecycle.py)

The descriptor harness runs the closure installed on a command with two
concrete `Arc` owners. It drops the original collection, then checks the
owners' lifetimes, flag changes, and cleanup on closure drop. Its symbolic
inputs cover an unused command, both successful flag changes, and failure
at either handle. An independent failure mask drives restoration, including failure at both slots. The oracle checks that both calls are attempted in the original order. It models Linux flag-setting and runs reference counts
sequentially. Verus covers capture and cleanup for arbitrary collection
lengths. Linux process checks exercise actual fork, exec, and descriptor
reuse. [Hook harness](../proof/kani.rs) [Command hook](../src/files/hook.rs)
[Native checks](../src/process/tests.rs)

Verus follows the native watched-set constructor and `receive_signal`
through pinned GNU libc and musl to the actual `rt_sigtimedwait` request.
It checks syscall 137 on aarch64 and 128 on x86-64, the original mask,
writable siginfo storage, null timeout and eight-byte kernel set. Linux
supplies a watched value with initialized code or a raw error. GNU libc
makes one returning attempt and normalizes `SI_TKILL` to `SI_USER`.
Musl retries `EINTR` on the same operands, recording each attempt before
the final raw reply. The signal notice and the optional TLS errno read
derive from that sequence. The source-linked supervisor retains those
events across forwarding, wait, and cleanup, including a consuming wait
after a CONT delivery. Verus rejects a 16-byte GNU kernel set, returning
the interrupted musl attempt, and treating GNU `SI_TKILL` as `SI_KERNEL`.
The native exit refinement checks the selected signal and call order and
rejects an ignored disposition in place of the default. The production
reset crosses the same raw action boundary as setup, with the libc's
exact handler mask and restart flag. Its event retains the old-action
request, raw word and pending sample. A blocked occurrence that survives
installation remains available across a continuously blocked interval
with exclusive receipt. For `SIGABRT` the returning restoration settles
the selected occurrence using the saved mask. The GNU `siginterrupt`
state read, abort lock and kernel delivery remain environmental contracts.
The private mask calls use the same raw syscall model as public unblock.
The proof checks the full unfiltered input, output request, syscall
number, width, ordering and restoration of the saved word. Both libcs
ignore the private replies. Only the initial save needs a successful
kernel reply with valid storage. Failed private restoration keeps the full
temporary mask. Treating the saved word as installed regardless of the
reply fails the private mask postcondition. Public unblock can still fail. Omitting GNU's singleton handler mask
from the extracted action fails the exact request check.
The public unblock uses the shared raw mask adapter and records the
singleton kernel set, null output, raw reply and pending sample. The
returning law derives the selected bit from the kernel reply. Under
exclusive receipt and stable dispositions, a pending fatal occurrence
at that sample rules out returning from a successful unblock, including
when it arrived after reset. Kernel scheduling supplies delivery and
possible resumption. Requesting the previous mask at this call fails
the raw request law.
[Native exit proof](../proof/native_exit_signal.rs) ·
[Pinned libc sources](../nix/native-delivery.nix)

This receipt proof assumes appropriately initialized Linux siginfo,
ordinary return through the libc cancellation point without cancellation
substituting a reply, and no competing consumer of the owned notification.
The musl progress claim assumes a finite number of returning interruptions
before the decisive call. Nonreturning or masked cancellation and signalfd
remain outside the verified receive scope.

The Kani signal-receipt harness calls those same production functions.
Linked C checks the mask against the target's
signal constants and supplies one syscall outcome. On a failed call the Rust
adapter must read errno exactly once, disregard stale signal information,
and either retry on `EINTR` or return the original error. On success the
signal kind and origin must agree with the returned signal and `si_code`.
The single-threaded model supplies allowed returns. Native Linux tests
observe delivery, job control and interrupted waits.
[ABI assertions](../proof/sigwaitinfo.rs) [C model](../proof/sigwaitinfo.c)
[Live Linux waits](../nix/tests/process_lifecycle.py)

Seven bounded harnesses call public `rewrite_until` with the GNU grammar
and two ordinary one-byte arguments. The callback inserts `Arc<File>` owners
for two modeled open slots. Independent probes check allocation identity,
owner order and reference counts across callbacks and after the returned
`PreparedArgs` drops. The cases cover a no-op, retaining either owner alone,
retaining two together, breaking after an accepted group, a callback error,
and a replacement containing NUL. The error has transferred to the caller at
the observation point. The harness leaves its eventual destructor outside
the check. In the NUL and first-owner-only cases, taking the include branch is a
checked panic. This verifies that these ordinary arguments avoid recursive
include processing. In the NUL case, the unrestricted comparison exceeded
15 GiB before solving. With the checked include branch it finished at
1.55 GiB peak on aarch64. The other five harnesses execute without this
substitution. Linux slot acquisition, close, arbitrary response nesting and
user callbacks that deliberately keep their own owners lie outside this family.
[Public ownership harnesses](../proof/response_owners.rs) [GNU traversal](../src/response.rs)

Two Kani harnesses check archive arithmetic independently of the Verus
specification. One computes the end of a physical member in `u128` for
every `u64` start, declared length and file size in regular and thin mode.
The other moves a sparse image with two distinguishable headers through the
`u64` address space and checks acceptance, length and every returned byte
for symbolic offsets and lengths, including holes, empty reads at EOF and
addition overflow. Verus covers arbitrary ordered header collections.
Omitting the odd-byte padding or returning the first header's storage for
the second header failed the corresponding Kani assertion in disposable
copies. [Kani harnesses](../proof/kani.rs) [Sparse reader](../src/archive/index.rs)

The Cargo-based Kani check also compiles the dependency versions in
`Cargo.lock`. The ELF harnesses check the pinned `object` accessors against
wire bytes for every 64-byte section header. They derive the direct and
extended counts from those bytes when checking acceptance of program and
section table extents and each returned row's source address. The header
fields, backing bytes and requested offsets are symbolic. For array-backed
images, CBMC's signed pointer representation limits the allocation to fewer
than 2^47 bytes. A second numbering harness uses all 64-bit logical file
lengths and offsets. Each direct count or index requires zero reads. Each
extended lookup issues at most one 64-byte read at the declared section-table
offset. The harness checks the exact conditions for that read, the fields
returned on success, and rejection on a bad range, an injected read failure
or an extended section count above `u32::MAX`. Required covers reach an
in-bounds read failure and the maximum count in the last possible 64-byte
window. This upper limit describes the reader’s `u64` coordinates. Actual
file reads depend on the host and filesystem. The editor also rejects
reserved direct section counts before calling the reader. In a disposable
copy, requesting section zero and discarding it before returning a direct
count preserved the number and failed the read-observation assertion. A separate
harness runs the production `tables` on an
extended-count image with section counts from two through `u32::MAX`,
arbitrary `u32` program counts and string lengths. A required cover reaches
both maximum counts with the last section as the string table. A
three-section family composes native `tables` and `ObjectRow::read` through
the actual borrowed row and table. Equal string tables at different offsets
make the declared name origin observable even when the bytes agree. Missing
terminal NUL fails table admission even when the selected name terminates.
The unbounded wire proofs and the native accessor checks below cover
extended numbering, arbitrary name indices and lengths. A separate native
payload check compares borrowed address and length to every declared
offset and length in a symbolic image, including an empty extent at EOF.
[ELF dependency harnesses](../proof/object_elf.rs)

The wire-row harness runs the production row adapter on every 64-byte row against an empty and a four-byte name table. Its oracle checks the null and no-file-data section types, the compression bit, invalid name indices, and the name's borrowed address. The production adapter passes the original slice to `object`'s section name accessor. Verus checks the pinned slice reader's conversions and bounds and reuses the common first-byte-search proof for `memchr`. It derives that a name is exactly the prefix at the declared index before the first NUL. An invalid window or a missing NUL fails. Kani checks the exact request and the borrowed result, including an address check when equal tables occur at different offsets. The memory-backed admission proofs fail if the editor enters the positioned cache. [Pinned name request](../proof/object_elf.rs) · [Row refinement](../proof/elf_wire_rows.rs) · [Shared byte-search proof](../proof/archive_search.rs)

The four-slot metadata cache check uses up to four independent absolute
origins with equal bytes in distinct allocations. For symbolic retained
widths up to four bytes and nonempty request lengths through that width,
it checks the earliest covering address and the identity of every retained
allocation after the request. A separate check supplies any `i32` OS
error, observes that it blocks reads until it is consumed, and checks that
a fresh lookup then succeeds. Substituting `EINVAL`, returning the start of
a block for an interior hit, or testing the allocation flag for compression
each failed Kani. [Adapter](../src/artifact/object_elf.rs) · [Harnesses](../proof/object_elf.rs)

For any `u64` size and coordinates, Kani checks that empty or
out-of-bounds windows never reach the file reader, including when the end
overflows. A focused Kani check runs the actual `read_exact_at` with
modeled `read_at` replies. It covers an interrupted call followed by a
short read, then completion, EOF or a terminal errno. The kernel supplies
the actual bytes and read progress. [Positioned-read harnesses](../proof/object_elf.rs)

The Linux fixture calls the public editor on 15 three-row ELF layouts.
The fully extended layout requests four metadata reads, one payload read,
and the write at the declared payload offset. The other layouts exercise
direct numbering, absent program headers and overlapping metadata windows.
At every read the fixture injects `EIO` and `ENOSPC`, checking the returned
errno, exact read prefix, absence of callbacks and writes, and unchanged
file. An injected `EINTR` repeats the same read and permits the edit to finish.
A separate sparse layout protects a 224 MB program table and edits under
a 128 MiB virtual-address limit with the same request schedule.
The complete file-backed Kani attempt was stopped after seven minutes
with approximately 38 GiB resident for the successful case. The maintained
checks cover the smaller symbolic laws and the concrete Linux sequence.
[Linux positioned trace](../nix/tests/producer_effects.py)

An attempt to verify the full native table relation in a single arbitrary-image
Kani harness was still solving after 20 minutes and was stopped. Bounding
the image to 512 bytes still left the combined proof expensive. The shipped
checks use independent numbering and table-extent claims and exercise their
native composition on the documented families. The runnable source refinement
uses the stable image and native reference contracts below.

One table admission rule sequence derives both the production reader calls
and the Verus denotation of the same decisions. An independent success
obligation gives the file regions each ordered observation
result designates. Hash-checked fragments from the locked `object` source cover the
identifier, byte order, direct and extended counts, and the default typed
`ReadRef` methods. The typed methods request the wire width, or the checked
count times the wire width, at the supplied offset. A successful reply
locates the bytes in the original image. A checked size overflow issues
no request. The typed defaults use the same positioned byte-read contract as
table admission. The width-indexed borrow and element count then pass through
admission. One wire layout defines the header fields for the mathematical view
and its instrumented reader. The extracted shipping header adapter connects
the pinned parse and byte-order decision, first positioned error, exact
identification diagnostic and declared coordinates to that view. It derives
the declared shape from the one decoded wire header and the artifact length.
Routing the declared section offset through the program offset fails this
public adapter proof. [Source connection](../nix/elf-editor.nix)
The extracted program-count adapter resolves direct and extended numbering
via the pinned `phnum`. Admission derives the protected byte region from
that count, checks a 56-byte stride when the program table exists, and
checks the full extent against the recorded file length. It needs no
program-entry bytes. [Table refinement](../proof/elf_wire_tables.rs)
The shipping section dispatch, name-index projection, row classification and
string-table call refine the same pinned methods. A successful reply supplies
the rows or bytes at their declared interval, and a failed reply preserves
the first error without requesting subsequent tables. The selected row's
wire type and compression bit determine whether the string read is reached.
[Adapter extraction](../nix/elf-editor.nix) · [Table refinement](../proof/elf_wire_tables.rs)
The extracted native name adapter passes the selected name's bounds and NUL
delimiter from the pinned lazy string table to the shared byte scanner.
The shipping row adapter invokes the shared row rule. Shortening the
search interval or skipping the row fails that adapter's result law.
[Name refinement](../proof/elf_wire_rows.rs)
The adapter also checks the production file-length receiver and the
constructor kind and exact text for identification, malformed input,
unsupported versions, compressed names and compressed payloads. The
correspondence uses the Rust `io::Error` constructor contract. Altering
these messages in shipping code fails the checked diagnostic precondition.
[Diagnostic refinement](../proof/elf_wire_tables.rs)
Verus checks the hash-locked ELF64 scalar getters, unaligned integer
decoders, identifier predicates, and lazy string-table constructor.
For arbitrary wire values the checked getters select the declared field
and decode its little-endian bytes. Rust checks the type sizes,
alignments and field offsets used to interpret the actual POD layout.
For the selected endian type Verus derives that the big-endian conversion
branch is unreachable. The constructor preserves the reader and both
bounds used by the pinned name lookup. Kani also compares native scalar
decoding with the wire projections on arbitrary fixed-width records.
The selected table and name paths use the positioned and delimiter
operations of `ReadRef`.
[Locked dependency extraction](../nix/proof.nix) · [Native wire checks](../proof/object_elf.rs)
The Rust compiler checks the native type sizes and alignments. Kani exercises
scalar fields and physical borrowed addresses through the native casts,
including an empty file-backed row's declared address in a memory image.
[Typed read proof](../proof/elf_typed_reads.rs) · [Native type layout](../src/artifact/object_elf.rs) · [Address check](../proof/object_elf.rs)
A successful admission locates each
section row, the program-header region and the selected name table in the
original image. The row theorem then locates each returned name in that
table, including a zero-length name at its original byte coordinate.
[Admission proof](../proof/elf_wire_admission.rs) · [Wire row proof](../proof/elf_wire_rows.rs) · [Structural driver](../src/artifact/table_driver.rs)

Kani runs the public editor on arbitrary headers and all input lengths
through 64 bytes. It checks the policy's five arguments, whether it is
called once or skipped, and that it runs before checking the declared
header size or asking for tables. A stub at the first section-table
lookup checks the address of the typed header and injects `EIO`. The proof
checks the returned errno and makes any payload callback a failure.
[Public admission harness](../proof/object_elf.rs)

One trace records the requests the admission driver actually reached,
including the header and each reached table observation. The denotation
composes decoded results with their read requests. Each step contributes
its own requests and continues only on success. The header decision derives
the version callback from the same admission. Verus derives the order from
the pinned methods and proves it contains at most six logical
requests drawn from four distinct intervals. The physical schedule excludes
empty and out-of-bounds requests. A hit preserves the retained intervals
and avoids the positioned reader. A successful miss adds the requested
window, and the first failed miss preserves the retained prefix and ends
the sequence. A retained interval supplies bytes without a physical effect. An I/O
failure in the admission trace identifies the final physical attempt and
preserves its error. The allocation and exact-read model distinguishes
errno, premature EOF, allocation failure and an unrepresentable request length.
[Admission and projection](../proof/elf_wire_admission.rs) · [Table trace](../proof/elf_wire_tables.rs)

The native byte adapter runs the shared range, cache and error logic.
The refinement computes table locations, row values and name bytes from
the fixed image. It compares admitted borrows through their values. Kani
checks that the native references have those offsets and allocation identities.
The pointwise refinement proves that the shared cache supplies the exact
bytes and status promised to the typed reader. For every nonempty request
it relates the borrow address to the first covering allocation's base and
the requested displacement. On a miss it retains the loader's allocation
and returns its base. The chronological allocation history determines the
physical read history by projecting away each allocation's address.
The loader's successful result must contain the entire requested
interval of the stable image. Verus
also checks that a pending error keeps the same value until returned,
including errors without an errno such as premature EOF. The adapter's
copies share references to the same artifact and cache. The extraction
checks complete artifact-kind dispatch and runs the native latch's
take, read and store sequence. That sequence uses Rust's `Cell` value
movement under the non-reentrant positioned reader. A pinned parse
propagates a failed read before another request. Discarding the saved
cause fails the composed cache history. Native pointer identity across
successive typed borrows is also exercised on bounded layouts.
The file-backed Kani harness keeps typed borrows from two overlapping
retained allocations alive across a later read failure. The pinned
`object` table methods obtain their extended counts from section zero in
one retained allocation and borrow the table views from that allocation.
The program table starts inside section zero. Kani checks both counts,
the exact addresses, the first covering block, an interior name, and a
blocked second read of the failing interval. The physical-read stub
rejects any extra file reads.
The pinned header and table fragments consume the bytes returned by each
call to the shared cache. A miss composes one exact read effect with the
effects of the earlier misses. The effect constrains the file offset,
destination length, syscall outcomes and reservation result. Hits, empty
intervals and rejected ranges leave both adapters unchanged. The physical
proof uses the shared cache contract directly.
[Admission composition](../proof/elf_wire_admission.rs) · [Exact effects](../proof/elf_exact_read.rs) · [Shared cache](../src/artifact/metadata_cache.rs) · [Native harnesses](../proof/object_elf.rs)

Kani runs the public artifact read that supplies cache misses and payloads.
Its C model makes the pinned runtime allocator fail the reservation. The
Rust `Vec` path attempts the exact byte count once, reports `OutOfMemory`,
and never calls the positioned reader. The Linux fixture independently
fails each reservation in the public editor for the disjoint and shared
extended-numbering layouts, including the disjoint form beyond 4 GiB. It
checks the exact read prefix on the original
descriptor, unchanged bytes and seek position, and absence of a payload
callback or write. The allocator model assumes a returning failure. Real
allocation success, OS overcommit and eventual resource availability remain
environmental conditions.
[Allocation check](../proof/elf_allocation.rs) · [ABI model](../proof/elf_allocation.c)
· [Linux trace](../nix/tests/producer_effects.py)

The section-table proof passes the returned byte slice directly into the
row cast. Each resulting row is related to its own absolute file offset.
Verus checks the hash-locked POD width, checked multiplication, alignment,
tail and raw cast address and provenance. The final reference constructor
receives the same live pointer with checked alignment and extent. Its
primitive Rust contract establishes the borrowed region. Kani runs the
constructor in the pinned dependency for each of the three ELF record types,
a symbolic backing length below 2⁴⁷, and
symbolic starting offsets and typed counts. It compares both address and
length for the typed prefix and the remaining byte slice.
[Row proof](../proof/elf_wire_tables.rs) · [POD proof](../proof/elf_typed_reads.rs) · [Native POD check](../proof/elf_pod.rs)

The descriptor image and version policy determine the ordered requests if
physical reads succeed. Verus checks that every actual run follows this
sequence through its first structural rejection or actual failed miss.
The public theorem ties that observation to the starting image and policy.
Successful tables carry their independent image locations, and the retained
physical checkpoints come from the same logical prefix. If the editor fails
on a load, the last logical request has the last physical load's
coordinates and the returned error has that load's original cause. Section
zero can fail before the containing section table is requested. The Linux
fixtures check this case with injected failures on overlapping layouts. The
cache folds that prefix into chronological retained intervals. The fixed
descriptor image determines the bytes of each retained interval. The
physical load order is those coordinates followed by the failed request, if there is
one. Its coordinates come from the last logical request. Verus checks that
the effects for this order compose from the starting adapters to the final
ones. The local reader can model a full cache. Admission proves that this
stop is unreachable. A miss with four retained intervals would require a
fifth distinct window in a reached prefix whose layout permits at most four.
The native fixture includes a successful layout that uses all four slots.
The version-predicate observation records its exact fields,
returned decision and preceding header request. The observation is absent
when admission skips the predicate.
On each tested Linux run, every metadata and payload request uses the same
descriptor from its open through its close. The public call preserves that
descriptor's preexisting seek position on success and injected failures.
[Phase refinement](../src/artifact/table_driver.rs) · [Live composition](../proof/elf_wire_admission.rs) · [Positioned fixture](../nix/tests/producer_effects.py)

The model uses a stable descriptor image and allows any returning histories
that meet the allocator and positioned syscall contracts. It records the
finite observed prefix, following the separation of requests and effects
formalized by interaction trees. The composition passes the actual tables
or error from admission to the production layout planner and payload driver,
using the same initial byte image for both effect adapters. Metadata
rejection returns that error and leaves the payload adapter unchanged.
Replacing the admission error or attempting a payload read after rejection
each fails a postcondition.
The planner interprets the borrowed rows once. The ordered callback ranges
are the selected projection of the declared regions. The plan carries bounds
and pairwise disjointness into the callback proof. Header ranges are checked
first, then rows in table order, then overlaps. A native test distinguishes
the first compressed match from a later invalid name.
The exact-read proof connects each successful reservation's base address
to the returned `Vec`. The cache proof retains that same allocation on a
miss and derives the address of any later hit by its displacement. A
replacement that returned equal bytes in a separate `Vec` failed the
postcondition. The proof uses Rust's live-allocation rules, the pinned byte
vector resize path within sufficient capacity, and the mutable slice
borrow's preservation of the owning vector. It assumes the positioned
kernel results and stable descriptor image supplied to the exact-read proof.
[Editor composition](../proof/elf_wire_admission.rs) · [Exact effects](../proof/elf_exact_read.rs) · [Pinned Vec](https://github.com/rust-lang/rust/blob/1.99.1/library/alloc/src/vec/mod.rs)

The maintained proof interprets the production compiler's hash-locked
`OnceCell` constructor and initialization branches over typed
`UnsafeCell` permissions. Its four default cells start independently
empty. A store consumes only the selected empty cell's write permission
and makes that block available to immutable borrows. The interval and base
address come from the same retained block. The proof establishes that
filling a later cell preserves an earlier borrow and that an interior hit
performs no additional load. A live cell from a different cache cannot
authorize that slot. Substituting the first slot's permission at every
index failed the proof. The primitive contracts are Rust's cell access and
borrow lifetime rules. The private positioned loader supplies no reentrant
access to its cache.
[Checked constructor and cache](../proof/once/index.rs) · [Source extraction](../nix/proof.nix) · [Pinned Rust source](https://github.com/rust-lang/rust/blob/1.99.1/library/core/src/cell/once.rs)

The earlier value-only borrow contract accepted substituting an unrelated
zero byte for a zero-valued interior hit. Kani rejected that substitution
on pointer comparison. The shared cache proof now also rejects returning
an equal neighboring byte from the correct allocation, because the borrow
starts at a different displacement.
[Native pointer harness](../proof/object_elf.rs)

Verus checks hash-locked Rust 1.99.1 bodies for `read_exact_at` and
`write_all_at` against the same finite [cursor law](../proof/transfers.rs).
An induction in a disposable tree checked that the shared cursor agrees with
the separate progress and stopping rules for arbitrary finite histories.
The read supplies bytes from the stable descriptor image. The write preserves
the acknowledged prefix, with any remaining uncertainty confined to the
last attempted direct-I/O interval. The wrapper's allocation and return path
records each miss's read and allocation effects and optional failure. A cache
bypass preserves the loader and allocator state. Allocation success and
eventual return after interruptions are environmental premises.
[Exact read](../proof/elf_exact_read.rs) · [Exact write](../proof/artifact_exact_write.rs) · [Write footprint](../src/file_bytes.rs)

The extracted exact read and write loops return if individual syscall
attempts return and each consecutive run of interruptions is finite. Every
repeat lowers the remaining byte count or, at the same byte count, lowers
the finite interruption rank. The pinned errno adapter preserves the rank
after the syscall has supplied it. The extracted resize loop lowers the
rank at the unchanged descriptor and length, including when a previous
operation has already modified the file. The correspondence between these
ranks and raw kernel replies is a premise on the returning attempts. An
inserted retry before any native write attempt fails the decrease check at
that back edge. [Positioned transfer law](./io-model.md#artifact-source-offsets) · [Exact resize](../proof/native_artifact.rs)

The locked `read_at`, `write_at` and `cvt` bodies refine modeled `pread64`
and `pwrite64` transfers. Verus checks the descriptor, signed offset, count
capped at `ssize_t::MAX` and the one errno sample on `-1`. A nonnegative
reply retains its count without sampling errno. The logical requests retain
the original slice length and unsigned offset. Write requests also retain
the source bytes. The kernel contracts supply the per-call byte effects and
replies.
[Positioned read adapter](../proof/elf_pread.rs) · [Positioned write adapter](../proof/artifact_pwrite.rs) · [Source extraction](../nix/exact-read.nix) · [Linux positioned I/O](https://man7.org/linux/man-pages/man2/pread.2.html)

The fresh byte-vector adapter follows pinned `Vec`, `RawVec` and `Layout`
through the exact size bound and the one admitted allocation request. Its
success receipt identifies the returned block installed in the vector. The
pinned resize fills the same block before publishing its new length. An
extra representable layout byte failed the size law, and changing bytes in
the fill loop failed the initialized-prefix invariant. The primitive
contracts cover the allocator's owned block and Rust's stores and borrows.
[Byte reservation proof](../proof/byte_reservation.rs) · [Allocation law](./io-model.md#artifact-source-offsets)

The Kani harness runs the compiled `FileExt` methods with a C syscall model.
It checks the operation, descriptor, actual slice pointer, length, signed
offset, return value and errno accessor calls for slices of up to three
bytes and every `u64` offset. Kani uses its pinned GNU/Linux nightly. The
Verus source locks cover the shipping Rust code. Native musl dispatch, the
live descriptor lifetime and the kernel transfer remain environmental
obligations. [Native ABI harness](../proof/positioned_io.rs) · [C effects](../proof/positioned_io.c) · [Required covers](../nix/kani-cases.json)

Kani now calls the public editor on every byte string of length zero through 130 and proves it rejects before projecting rows or invoking the callback, preserving the input. A native 131-byte input reaches the editor for an empty matching section. This is a sharp lower bound for this editor. A second native public check makes 131,072 calls on one fixed layout with a nonempty selected section. It exhausts every original byte, replacement byte and callback decision and compares the whole image and returned result each time. [Public editor regressions](../src/tests.rs) The symbolically sized table family above exercises the shipping decoder with a specific layout. The all-images proof follows the public descriptor through the pinned native mode, allocation, positioned transfer and `object` admission adapters. It assumes the recorded descriptor, flags and bytes remain stable outside the editor’s effects, and reuses the Rust and Linux primitive contracts above. [Public composition](../proof/elf_wire_admission.rs) · [Public driver](../src/artifact/sections.rs)

The archive harnesses exercise the pinned `object` reader with an inline
name and a two-entry GNU name table. On the table family they pass the
reader's candidate to the production path validator. Of the ten one-digit
offsets, only 0 and 4 yield whole names. The assertions check bytes and
borrowed addresses even when those entries contain identical text.
The archive harnesses use the pinned `memchr` portable search. A native
test replays all 8,824 inline and table cases with ordinary CPU dispatch.
Two additional Kani harnesses compile the pinned reader's inline-name branch
and complete decimal helper verbatim. The inline-name harness checks the borrowed address
and length for every header. Kani compares these branches against the same
executable reference functions Verus uses in its wire-name theorem. The
decimal harness covers all byte strings of lengths zero through fifteen,
including ten-byte sizes, thirteen-byte BSD name lengths and fifteen-byte GNU
reference fields. Verus compiles the pinned GNU/COFF and BSD extended-name
helper bodies. A GNU/COFF reference selects the suffix at its decimal index.
The first NUL ends a COFF name. A first LF requires a preceding slash,
which is stripped. A BSD length claims that many payload bytes and shortens
the stored data by that length. The name ends at the first NUL or at the end of the prefix. The theorem covers every representable length.
The byte-search contract takes the earliest requested byte, or reports none.
For the GNU/COFF two-delimiter search, Verus checks the locked scalar loop
and the common NEON, SSE2 and AVX2 traversal with a model of loads and masks.
The single-delimiter names use the same law with one needle. Verus checks the
locked generic one-needle four-vector loop, including the probe order within
each group. The aarch64 wrappers use the compile-time NEON setting for
both needle counts. The NEON and SSE2 entries use scalar search below 16
bytes. AVX2 uses the corresponding SSE2 traversal at 16 through 31 bytes
and its own traversal for lengths of at least 32. The locked 64-bit
little-endian portable one- and two-needle SWAR paths use the same law.
Their word test reports whether any needle occurs in the eight bytes. Verus checks the extracted splat, wrapping subtraction, mask,
and scalar-confirmation traversal for every length and starting alignment.
Extraction specializes machine words to `u64` and expresses pointer distance,
advance and alignment as slice-offset arithmetic. The load model interprets
the exact eight-byte window as a little-endian integer. Kani exercises the
original portable implementation at a bounded unaligned GNU/COFF lookup.
The traversal proofs establish the range and alignment of the aligned loads.
They show that an initial or final overlap cannot hide an earlier match.
The search order and chosen offset implement the same first-match law used
by the wire-name proof. The x86_64 feature-selection proof prefers AVX2
when enabled at compile time or reported by the standard library in an
SSE2 build. Otherwise an SSE2 build uses SSE2, and a build without SSE2
uses the portable path. The pinned macro initializes the cache with the
detector pointer. Each detector publishes the selected implementation, and
a relaxed load may recover any recorded value of the same atomic cell.
Verus checks that every possible observation either recovers that
implementation or runs a detector that selects it again. A detector that
observed the initial value can publish after other threads have made their
selection. Each call still returns the same first match. The proof uses
the extracted initialization, publication, read and cast sites. It relies
on stable, truthful CPU availability, Rust's same-cell atomic read contract
and the round trip from each correctly typed target to `*mut ()` and back.
[Rust atomic semantics](https://doc.rust-lang.org/std/sync/atomic/index.html#memory-model-for-atomic-accesses) · [Function pointer cast](https://doc.rust-lang.org/core/mem/fn.transmute.html#examples)

The runtime feature branch uses the detector and the AVX2 cache lookup
from the production Nix toolchain's Rust 1.99.1 source. On x86_64 Linux
without the optional detector environment override, AVX2 is reported when
CPUID leaf 7 exists and its EBX AVX2 bit is set, leaf 1 ECX reports XSAVE
and OSXSAVE, and XCR0 enables both XMM and YMM state. Verus checks that
XGETBV runs only after the required CPUID flags and that other feature
writes leave the AVX2 bit alone. The feature lookup reads slot zero at the
AVX2 bit. A zero word takes the detection path. Any initialized word
published to that slot preserves the same AVX2 answer even when other
feature bits vary. This premise applies across all CPUs on which the
process may run. CPUID and XGETBV must report usable CPU and OS state, and
compile-time target features must be available. [Feature proof](../proof/archive_x86_features.rs)
· [Pinned detector](https://github.com/rust-lang/rust/blob/1.99.1/library/std_detect/src/detect/os/x86.rs)
· [Pinned feature cache](https://github.com/rust-lang/rust/blob/1.99.1/library/std_detect/src/detect/cache.rs)

For little-endian aarch64, both forward traversals compose with the extracted
NEON implementation. The instruction contracts describe the 16 loaded
bytes, splat and equality lane values, the low eight pairwise maxima and
the shift and narrow of each halfword. Verus proves that the sparse mask
selects bit 7 of each even byte and bit 3 of each odd byte. Equality sets or
clears every bit in a lane, so the selected bits report exactly the matching
lanes. Mask union preserves those positions, and the extracted trailing-zero
count gives the first marked lane. The extracted pairwise maximum test
reports whether any lane is nonzero. This proof assumes valid native loads,
available instructions, little-endian register reinterpretation and native
instructions satisfying the stated lane effects. The source check locks the
load forwarding and the vector width and alignment. [NEON proof](../proof/archive_neon.rs)
· [Instruction contracts](https://documentation-service.arm.com/static/6193910683e60c5c768e2789)

For SSE2 and AVX2, the two instantiations use the same proof after the
extractor checks that the pinned wrappers agree under instruction renaming.
The traversal gives aligned loads the required address alignment. The leaf
proof carries the needle through the signed broadcast and the comparison
mask through the signed instruction result. It checks that the high bits
beyond the 16 SSE2 lanes are zero, mask union preserves the selected lanes
and the trailing-zero count yields their first match. These claims hold
for arbitrary slice bytes, needles and starting offsets. The proof assumes
the x86 load, broadcast, comparison, bitwise OR and movemask instruction
contracts, native pointer validity and truthful feature availability.
[Dense vector proof](../proof/archive_x86.rs) · [SSE2 movemask](https://doc.rust-lang.org/core/arch/x86_64/fn._mm_movemask_epi8.html) · [AVX2 movemask](https://doc.rust-lang.org/core/arch/x86_64/fn._mm256_movemask_epi8.html)

Native builds of the pinned
crate exercised default aarch64 NEON, experimental aarch64 portable, x86_64
AVX2 runtime dispatch and an x86_64 no-std SSE2 configuration.
Swapping the second and third vector probes fails the first-match proof.
Requiring both words to match before scalar confirmation fails the portable
clear-prefix invariant. Verus also rejects an inverted AVX2 selection,
a 31-byte AVX2 load, and skipping the second needle on short aarch64 inputs.
With refreshed source hashes, Verus rejects narrowing by five bits, dividing
the trailing-zero count by eight and inverting the NEON early nonzero test.
The extraction also rejects advancing the aligned-load pointer before forwarding
it. A native aarch64 run checked all 65,536 comparison-lane patterns among
135,168 direct masks and exercised the compiled narrowing and early test.
With refreshed source hashes, Verus rejects broadcasting the bitwise
complement of the needle, counting leading zeros for the first offset, and
toggling the high bit in both x86 masks.
It rejects using the portable routine as the initial dispatch cache value
and republishing the detector instead of the selected routine. With refreshed
Rust source hashes, the feature proof rejects admitting AVX2 with only XMM
state enabled, omitting the cache initialization flag, and testing the wrong
feature bit on a warm lookup.
The flake checks each dependency source hash before extraction.
[Dependency harnesses](../proof/archive_fields.rs) · [Wire-name proof](../proof/archive_names.rs)
· [Locked search proof](../proof/archive_search.rs)

The common-archive proof compiles the pinned header-read cursor update,
member-storage decision, format selection, table read and member-offset dispatch.
It also compiles the exact typed `ReadRef::read::<Header>` request and the
pinned POD size and alignment guards. The returning cursor and bytes follow
from the same retained physical window. The shipping compile-time checks
establish a 60-byte, align-one header and the wire field offsets. The final
typed reborrow uses Rust's POD and lifetime contract. The maintained inline
name harness checks the returned address against the original header.
Increasing the pinned typed request by one byte, with its source hash refreshed
in a disposable dependency, fails the exact range or member outcome law.
[Typed request](../proof/archive_admission.rs) · [Native fields](../proof/archive_fields.rs)
A failed 60-byte header read preserves its starting cursor. Errors during name
or size decoding leave the cursor after the header. The three stored names in
thin archives are `/`, `//` and `/SYM64/`, including when a name-table
reference resolves to one of them. External members leave the cursor after
the header. Stored members skip the original declared size, including any
BSD name prefix. Size addition can fail, and odd-byte padding saturates at
`u64::MAX`. These decisions determine the selected format, first ordinary-member
offset, table origin, read coordinates, errors and four-probe budget.
The public `Archive::visit_thin_paths` refinement applies those decisions to
the production collector, sparse reader and callback traversal. A regular
archive leaves the reader and visitor untouched. For a thin archive, the
public observer records the actual positioned header and table calls in order.
The captured magic is fixed at open. Successful positioned callbacks establish
the retained bytes from offset eight onward in one stable image. Each header
request starts at the cursor left by the previous physical extent. A nonempty
table read follows the complete scan and follows its reservation. The header
and table callback destinations start with zero bytes. A refusal before the
table call preserves the earlier read prefix. All reader calls
precede path callbacks. Each successful reservation
establishes space for the following resize, insertion or push. A valid empty
selection requires no table read and no parser call. The pinned parser
consumes the original magic and the retained ranges from their file offsets.
Every return preserves size and archive kind, so an error cannot turn off
later visits. Once the parser accepts the snapshot, successful reads and
allocations require delivery through the last good name before the first
unusable one. Without that resource premise an empty prefix may reflect an
earlier failure. [Verus](../src/archive/thin.rs) rejects a prevalidation pass
that suppresses earlier calls on a later bad name. The [public refinement](../proof/archive_thin_api.rs)
also rejects clearing the thin flag on return. Both mutations passed the
earlier proof. The [two-member proof](../proof/thin_archive.rs) checks both
possible outcomes for the second name. The [nested member fixture](../src/archive.rs)
repeats success, late name failure and early syntax failure on one archive.
A reader error retains its original payload and occurs before path delivery.
The table request lies inside the physical archive by the checked member
extent. With returning successful reads and allocations and an addressable
image, any visit failure reports the shipping `InvalidData` diagnostic. A
failure after the first path callback reports the same diagnostic without
that resource premise. The proof extracts the actual thin fallback and pins
its delegated diagnostic constructor. Changing only the thin fallback to
`InvalidInput` is rejected by the source binding.
The proof uses the caller's stable returning-reader relation and the vector
reservation and resize contracts. Key admission checks the pinned Rust
`HashSet` and vendored hashbrown reservation chain. A request already covered
by the table's raw growth count returns unchanged. Otherwise the checked
item count and bucket mask determine the target for rehash or resize. The
returning reservation retains the same keys and carries the original
standard capacity or allocation cause on error. Available resources include
a representable collection layout and successful allocation. The following
insertion's own reserve request is covered by the same table's spare count.
On allocated growth, the pinned occupied iterator starts at the first aligned
control group and advances only while an occupied key remains. Its item
count tracks the remaining occupied coordinates. The resize loop copies each
original full key once into a vacant coordinate in the separate allocation.
It installs the new owner after assigning the old item count and deducting
that count from the new table's capacity. Failure to allocate leaves the old
set unchanged. The pinned vacancy search reads the group at each wrapped
probe coordinate. A constructive triangle-number witness bounds how many
groups can precede a vacant bucket. In a short table, a padding lane can
mask onto a full bucket. The pinned repair searches the aligned first group
and returns an actual vacancy. The selected bucket is visible from this
key's starting group, with all earlier groups full. Each copy preserves
this property for every previous key because it only fills one bucket.
The published table retains this reachability on its actual bucket map.
[Occupied iterator](../proof/archive_hash_cursor.rs) · [Resize proof](../proof/archive_hash_transfer.rs) · [Vacant probe](../proof/archive_hash_lookup.rs)

The pinned duplicate search examines every matching-tag lane in the current
group before using an EMPTY lane to end the search. A matching tag still
requires equality of all sixteen bytes. If the sought key is present and
reachable, the search checks its actual bucket before it can return a
vacancy. This proof starts from the initialized control projection of the
same table, with no deleted slots and at least one vacancy.

The pinned `match_tag` code observes the bytes starting at the actual probe
coordinate. For little-endian AArch64 with NEON the iterator keeps bit seven
of each byte. For x86-64 with SSE2 it keeps the sixteen packed comparison
bits. The extracted iterator returns the lowest matching lane and clears
exactly that lane. Mirrored lanes map to their physical buckets, and EMPTY
padding cannot match a full tag. Changing either architecture's iteration
mask, or changing the pinned lowest-bit removal to set bits, fails the
corresponding proof. Native loads, comparison and packing instructions,
typed key equality and transfer, allocation and ownership exchange retain
primitive contracts.

A group with a vacant lane ends the insert-only probe. Its first vacancy
is the lowest lane with the top bit set, including a padding lane that
requires repair. The duplicate search can stop exactly when a byte equals
EMPTY. The aligned growth cursor visits precisely the initialized keys,
skipping padding and never visiting the mirrored copy. All three decisions
derive from the same initialized controls as tag matching. On NEON the raw
comparison fills each matching byte. Counting trailing zeros before
normalization selects the same lane as counting after normalization.
SSE2 has one bit per lane from the outset. Reversing the NEON vacancy
comparison, omitting SSE2's occupied-mask complement, inverting the
EMPTY stopping test or reversing the scalar repair test each fails the
corresponding proof. The allocator supplies the aligned control base.
[Matching and mask iterator](../proof/archive_hash_lanes.rs) · [Duplicate probe](../proof/archive_hash_duplicate.rs)

The public collector starts with the pinned Rust raw singleton. Its
physical key map has no keys or deleted controls, its raw counters are
zero, and its control group is the static EMPTY group. Reservation
preserves that invariant through the exact allocated-copy publication.
The live map key count and spare count add up to the native load limit.
When a single additional slot requires growing this insert-only table,
the requested count exceeds that limit, ruling out the pinned branch
that rehashes in place to reclaim deleted slots.

`Archive::remember` first reserves one slot and preserves its error,
including for a duplicate key. Its insertion follows the pinned
standard set, hashbrown set and map, and raw table. The raw search sees
the same bucket map and owner that insertion uses. A duplicate only
replaces the map's unit value and leaves the physical table unchanged.
A vacant reply reads the selected EMPTY byte, debits one growth credit,
marks that bucket full, increments the item count, and writes the same
sixteen-byte key at the selected coordinate. This restores the
published table invariant and preserves all older keys' reachability.
The pinned Rust 1.100.0 and hashbrown 0.17.1 paths use the seed stored
in the same map for insertion and every occupied bucket during growth.
The raw-table swap preserves that field. The specialized Rust array,
slice and numeric hash adapters send the native 64-bit little-endian
length prefix followed by all 16 physical bytes in order to SipHasher13.
This gives equal byte fields the same probe start and tag, even if
different fields can collide. The duplicate decision still compares all
16 bytes. The primitive hash contract is a deterministic digest of a
seed and its written byte stream. Seed generation and SipHash state
transitions are external.

Live insertion and growth share one proof of the pinned
`RawTableInner::set_ctrl` body. Both store into an exclusive reborrow of
the same initialized allocation that owns the selected bucket. The
proof derives the second address from the actual wrapping expression.
For a short table the copy starts after one group width and the padding
stays EMPTY. For a longer table the first group's tags are copied after
the primary region, and later primary stores repeat the same address.
The two native byte stores refine one change to the control projection
of the typed bucket map. The live debit reads the original primary byte
from that same projection and derives EMPTY for the selected vacant slot.
Replacing the mirrored write with a second primary write fails the
byte-sequence postcondition. Flipping a hash bit in the tag window during growth fails
the same-key control tag law. Raw memory borrows, allocation, single-byte
loads and stores, typed key operations, and SIMD instructions retain
primitive contracts.
[Control projection and stores](../proof/archive_hash_control.rs)
[Hash input](../proof/archive_hash_provider.rs) · [Pinned source](../nix/archive-hash.sh)
[Live insertion](../proof/archive_hash_live.rs) · [Public collector](../proof/archive_thin_api.rs)
Allocating the boxed I/O error payload can abort. [Key contract and
refinement](../proof/archive_hash.rs) · [Pinned source](../nix/archive-hash.sh) [Public refinement](../proof/archive_thin_api.rs) ·
[Source binding](../nix/archive-api.nix) ·
[Pinned admission and lookup](../proof/archive_admission.rs)

The production candidate mutation replacing `if member.is_thin()` with
`if !member.is_thin()` in `external_name!` fails Verus at
`ArchiveFile::candidate`'s independent candidate law. Shifting the production
table callback from `start` to `start + 1` fails the required range and byte
correspondence. Repeating the same production table callback fails the exact
read history obligation even if both reads return identical bytes. Setting the
production table fill byte to one fails the callback's zero-initialization
requirement. Reserving zero keys in `Archive::remember` fails the insertion
capacity requirement. With the pinned hash refreshed, making hashbrown skip a
required grow fails the reservation postcondition. Raising the lookup's
reserve from one slot to two fails its no-growth postcondition. Replacing the
standard allocation error with capacity overflow fails preservation of the
error cause. Reading bucket zero for every source coordinate fails the exact
typed transfer and retained-key laws. Skipping the occupied iterator's
count decrement fails its remaining-coordinate law. Replacing the probe's
wrap mask with half that mask fails its coordinate law. Changing the hash
used to place a copied key fails the reachability obligation. Skipping a
matching key in bucket zero fails the matching-lane invariant. Inverting
the EMPTY test fails the full-prefix invariant. Starting the singleton
with one item, writing a different bucket than the selected vacancy,
and omitting the growth debit each fail the corresponding live-state
law. Reversing the in-place rehash admission fails the insert-only
capacity proof. Apply each mutation separately in a disposable checkout and run
`.#checks.<system>.verus` using the command above.
Verus also rejected dropping a GNU offset digit, accepting a bare LF,
keeping the BSD data size after consuming its name prefix, dropping the header
advance, classifying `/SYM64/` as external, and dropping odd-byte padding.
[Production candidate](../src/archive/thin.rs) · [Table and reservation adapters](../src/archive.rs)

The complete parsers have different acceptance rules. A size field beginning
`0<TAB>` passes the wrapper's layout check and fails the pinned parser.
With `0 X` the outcomes reverse. A first member named `__.SYMDEF` can pass
layout decoding while the dependency treats it as a symbol table. The public
visitor reports an error for each example. A separate Kani harness executes the
full pinned SysV name decoder with the portable byte search for every 24-byte
suffix at alignment +1. It checks the first newline or NUL and the exact
borrowed address, including a malformed earlier newline before a later NUL.
Concrete header decoding, native pointer provenance and realization of
the CPU instruction contracts retain separate obligations. [Name search](../proof/archive_fields.rs)
[Public wire cases](../src/archive/object_cases.rs)
[Archive dependency harnesses](../proof/kani_object.rs) [Wrapper validation](../src/archive/index.rs)

The Linux harness checks the pinned `rustix::io::retry_on_intr` with three
arbitrary successes or Linux error numbers followed by a guaranteed success.
It checks the number of calls, the first non-interrupted result and the
original errno after conversion to `std::io::Error`. Kani also runs the
signal receipt adapter's actual rustix named-signal conversion for every
`i32`. In temporary dependency copies, reading the extended string-table
index from `sh_info` and retrying `EAGAIN` in place of `EINTR` each failed
its corresponding assertion. [Retry and errno harness](../proof/rustix_retry.rs)
[Signal receipt adapter](../src/process.rs)

## Index and arithmetic safety

| Operation | Guarantee and boundary |
| --- | --- |
| File offsets and slices | An absolute range fits exactly when its mathematical end is at most the logical file size. Translating to a borrowed region checks subtraction from the region's origin and the end against the actual slice before narrowing to `usize`. A successful memory write changes exactly the requested bytes. Stable file contents and truthful positioned reads connect this to a disk image. [Byte ranges](../src/file_bytes.rs) [I/O assumptions](./io-model.md#artifact-source-offsets) |
| Sparse archive lookup | Binary search maintains `lo <= hi <= headers.len()`. The midpoint `lo + (hi - lo) / 2` is a valid index while the interval is nonempty. Each iteration either returns a range contained in the current header or excludes half of the remaining headers. Physical collection establishes the sorted offsets. A returned slice has the requested file coordinates, and any request within a single retained region is served. [Search and slice proof](../src/archive/index.rs) [Collection](../src/archive/thin.rs) |
| ELF tables and archive members | The pinned `object` reader supplies ELF table coordinates and section ranges. The wrapper checks their extents and isolates each edit. Archive decimal fields use checked multiply and add. Each accepted member advances by a header and its physically stored, even-padded extent. The wrapper proofs use mathematical integers to specify range arithmetic. A correctly bounded field can still have the wrong role in its file format. [ELF planner](../src/artifact/elf.rs) [Member traversal](../src/archive/layout.rs) [Decimal conversion](../src/decimal.rs) |
| Arguments and edits | A zero, overflowing or overlong group fails before the affected visitor call. On a successful split of N input bytes, at most ⌈N/2⌉ words and at most N payload bytes are produced. GNU line encoding uses the payload plus one byte per escaped quote or backslash and three bytes per word. Each ordered byte edit yields its mathematical splice of the preceding value at adjusted original coordinates. This determines every byte and the exact size, including multiple insertions at one position. [Group bounds](../src/response/replay.rs) [Quoting](../src/quoting.rs) [Byte edits](../src/byte_edits.rs) |
| Scans, budgets and status | Store scanning advances through blocks bounded by the remaining file size. A successful response read charges exactly its measured length. Wait-status narrowing is intentional and Kani compares all 32-bit wait words to Unix `ExitStatus`. [Positioned scanner](../src/nix_store/positioned.rs) [Read budget](../src/files/read_budget.rs) [Wait decoder](../src/process/child.rs) |

For a returning conversion satisfying its `Into` contract, Verus checks
[`replace_checked`](../src/byte_edits.rs) on all converted ranges. Success
means an ordered splice. A range starting before the previous end, running
backwards or exceeding the original length returns false with the builder
unchanged. The public `ByteEdits::replace` return proof assumes an ordered
range. Its [source check](../nix/public-values.nix)
requires the entire body to assert the checked decision unconditionally.
Removing, negating or making the assertion debug-only fails that check.
Rust supplies panic delivery, unwinding or abort. The native fixture catches
a panic for each rejection category and finishes the unchanged builder.

The walker groups only nonempty suffixes. A direct call to
`option_group` on an empty slice returns `OptionError::Empty`. The size theorems
describe successful results. Vec capacity, allocation, stack, arbitrary
callbacks and bytes produced by a custom grammar have no application-wide
resource guarantee. A native aarch64 debug probe completed 255 nested GNU
files on a 2 MiB thread stack and exhausted a 256 KiB stack at that depth.
The default depth is 15. These observations do not establish a portable
minimum stack size.
[Option grouping](../src/response/option.rs) [Limits](../src/response.rs)

## Properties verified in Rust

### Response files

1. **Group progress and replacement position.** A group must consume a positive
   number of remaining arguments. The next cursor is exactly the end of the
   group and the replacement position is its last argument. An empty,
   overflowing, or out-of-bounds group is rejected. [Group step](../src/response/replay.rs)
2. **Depth.** Opening one nested response file requires one level of remaining
   depth. At zero, traversal rejects the include before opening it. Each
   sibling starts with the same parent depth budget. Verus checks the depth step and the recursive calls that use it. A native
   test exercises siblings at the exact limit. [Include traversal](../src/response/include.rs)
3. **Read accounting.** A seekable length above the available bytes is
   rejected. The read is capped at the reported length plus one, saturating
   at the largest file offset. A matching byte count consumes exactly that
   length from the budget. Repeated reads share the same budget. Verus also
   checks seek, rewind and capped read ordering. [Read failures](../src/files/read_budget.rs)
   preserve the operation, any supplied error and the unspent allowance.
   A refused measurement exposes the remaining budget. A mismatch exposes
   the actual count observed through the cap. Linux tests exercise the
   budget in nested traversal and the behavior of a length/EOF mismatch.
   The production include loader checks regular-file metadata before and
   after open, closes the handle before decoding, and passes the observed
   bytes and resolved path to the grammar. A decoding or preparation error
   retains the completed read's budget charge. The loader returns the exact
   filename and original cause as one error value. An absolute-resolution
   failure carries the supplied spelling and all later failures carry the
   opened or attempted path. Verus rejects substituting another cause. The
   public diagnostic wraps the same error value. A native check confirms the
   non-UTF-8 filename in that diagnostic and the original errno in the
   standard error source chain. [Read budget](../src/files/read_budget.rs)
   The successful load records the opened path, read bytes, decoded words,
   and prepared words once. Its primitive trace links the same descriptor to
   the budget and the bytes passed to the decoder. Verus rejects passing the
   path spelling as the bytes to decode. [Include loader](../src/response/load.rs)
   Kani runs the public visitor through two nested files, using observations
   of successful one-byte regular reads. The child is relative to a parent
   directory with non-UTF-8 bytes. The check fixes the exact opened spellings,
   shared remaining budget, decode and preparation inputs, and source paths
   delivered to grouping. For every observed child byte, the visitor receives
   the prepared byte and returns its break before another field is requested.
   The bounded model supplies read completion and the grammar's replies.
   The GNU replay fixture injects failures into the real nested file read.
   `EINTR` retries on the same descriptor and reproduces the direct vendor
   result. `EIO` and premature EOF close the descriptor, return the child
   filename and cause, and prevent staging or vendor execution.
   [Public visit](../proof/response_loader.rs) · [Linux trace](../nix/tests/response.py)
4. **Group commit and rollback.** An accepted replacement appends its staged
   handles in order and retains earlier handles. A rejected replacement
   leaves the previously retained handles intact and releases the callback's
   collection. Verus checks the shared Rust body that calls the callback with
   the exact word and an empty InputFiles collection. The result preserves
   the callback's replacement, break, or error. The owner sequence has the
   callback's proposed owners in order exactly when it selected a replacement.
   The [typed session](../proof/response_walker.rs) instantiates the same
   [commit law](../src/response/replay.rs) with its supplied editor,
   input and storage. Redirecting the callback to a discarded collection
   or turning an error into a requested stop fails the proof. The prior
   owners remain an ordered prefix through recursive visits.
   The [step relation](../proof/response_walker.rs) also checks the state
   handed from one reply to the next. The first step takes the supplied
   editor and byte budget. A read charges its actual incoming balance.
   A word consumes the current editor state, records the returned state
   and releases uncommitted owners before any later reply. A stage takes
   the current file collection and actor. Custom grouping, field operations,
   decoding and preparation, validation, and admission and encoding supply
   the descriptor observations for subsequent library work. Validation
   follows transfer. Admission records exactly the checked prefix on refusal
   and all words before encoding.
   The built-in GNU grammar leaves the descriptor table unchanged. Every
   returning path consumes syntax and then editor before transferring or
   releasing the accumulated collection.
   The public convenience functions use the shared session law. The
   concrete GNU rewrite theorem instantiates it with the native steps.
   A native regression exercises descriptor reuse when a later callback
   replaces that collection. Kani runs the production response storage entry
   with one symbolic label byte, one argument, one prior owner, and a two-byte
   encoded image on a standard descriptor slot. It checks the exact tail and
   byte offset after one short write. On success, the procfs path names the
   relocated descriptor held by the new owner. On failure, the unpublished
   slot reaches its destructor and the original errno and prior owner are
   retained. The model supplies rustix creation and duplication, individual
   positioned writes and the final descriptor destructor effect. The full
   walker call supplies a constant grammar label, which Kani 0.68 does not
   support. The storage proof supplies its own runtime C string through the
   same entry. [Staged handles](../src/files/staged.rs)
   · [Native storage check](../proof/response_storage.rs)
   · [Kani issue](https://github.com/model-checking/kani/issues/2549)
5. **Byte preservation.** Ordered replacements use original byte positions.
   Each edit appends the untouched gap and the exact replacement. Finishing
   appends the untouched suffix and yields `None` exactly when there were no
   edits. This covers the edits used to retain separators and untouched paths
   in response-file lists. [Byte edits](../src/byte_edits.rs)
6. **Recursive traversal and rewrite.** A reference model expands nonempty
   file-list fields depth first, from left to right. Each include occurrence
   has its own observed source, even when a path occurs twice. The production
   walker is mutually recursive across the frame, list, and include drivers.
   On success its callback trace equals the reference expansion. The same
   expansion establishes whether a callback selected a change or a relative
   rebase could not be encoded. The driver returns an edited frame only
   when the necessary rebases can be encoded. Each frame's
   output covers its original groups in order. One composition law computes
   the effects, emitted splices or words, required owner occurrences and
   conditions for success. Only the last word of a group can change. Its
   bytes follow the callback replacement or rendering of the original field
   spans. The driver proves that the written prefix followed by the denoted
   remainder equals the complete argv. Each successful frame retains the
   owners its output requires, and newly registered images satisfy the same
   law recursively. For each staging occurrence required by the resulting
   argv, Verus finds an owning reference in the returned collection with the same descriptor
   slot, open file description and bytes recorded at staging. Later callback
   appends preserve those references. This uses the actual owner sequence
   and the existing occurrence set as specification views. The descriptor
   and byte facts rely on the native storage effect contracts. The production root session derives returned argv and
   the transferred owner collection from that walk. On break or error it
   releases the collection, preserves the exact terminal result and retains
   only the reached trace prefix as evidence. The public visit returns a break
   and the public rewrite projects it to no replacement. These results depend
   on the traversal effect and owner projection contracts.
   [Session and public outcomes](../src/response/replay.rs)
   [GNU replay](../proof/response_walker.rs) fixes one traversal before
   quantifying over later file reads. A public prepared result determines
   the exact words and owners. Both an unchanged traversal and a callback
   stop return no preparation. Only a completed traversal gives the full
   expansion. For a direct vendor transfer the [installed-child proof](../proof/gnu_expansion.rs)
   derives expansion over the child's reads, assuming unchanged includes
   reopen with the observed bytes and the staged slots reopen their retained
   files. Substituting an unrelated read function or retaining only the
   presence of a preparation fails this join.
   A child is staged exactly
   when a callback in its subtree selected an edit and the operation succeeds. Each rewritten
   include field identifies its own retained registration, including nested
   children and distinct visits to the same spelling. An early stop
   or error returns the first failing effect's result and the callback prefix
   reached there, including the stopping callback. The common entry driver
   preserves the break until the public API projects it to a visitor stop
   or discards pending output for a rewrite. Verus rejects reporting a
   completed walk for a break. A staged response
   records its frame's rewritten words, encoded bytes and retained descriptor
   slot. The GNU encoder and decoder recover the frame's NUL-free words.
   Custom grammars supply their classification, preparation and codec.
   [`encoded_stage`](../src/files/staged.rs) and the
   [native entry](../proof/response_stage.rs) require a callable predicate
   for each word. A refusal has an accepted prefix. Both storage outcomes
   require full acceptance and a matching encoder reply. Verus rejects
   encoding before those checks because the encoder may require acceptance.
   Exact call counts rely on Rust's forward short-circuit `position` and the
   [pinned call sites](../nix/native-arc.nix). Callback contracts alone allow
   repeated calls and leave private adapter state unconstrained.
   A native differential test checks both public APIs at every
   break position over 25 pairs of ordinary, empty, nested and malformed
   inputs, reopening staged files to compare their contents. Verus rejects
   relocation after a failed rebase, a splice starting one byte late,
   keeping an unchanged relative spelling during replay, replacing the wrong
   argv word and recording an include at the end of its filename.
   [Model](../src/response/model.rs) [Frame](../src/response/replay.rs)
   [List](../src/response/paths.rs) [Include](../src/response/include.rs)
   [Public API tests](../src/response/tests.rs)

### Publication and process supervision

7. **Producer completion.** The completion callback runs only after a
   zero producer status, successful signal restoration and release of the wrapper's scratch lease.
   On a non-success status, the lease and the callback are released before
   the status is propagated. Supervision and callback errors propagate
   unchanged. [The actual closure](../proof/native_completion.rs) must be callable.
   Its postcondition holds for the returned value. The observer records
   effects after the call. The two public output helpers and `run_then` share a driver that passes the
   prepared command and original scratch owner to supervision and selects the
   original target and callback only for a zero raw wait status with successful restoration. A failed target or command constructor
   stops before supervision. Kani checks the native runner at the verified launch boundary, including raw status,
   the command retained for diagnostics, the scratch lease and the original error object.
   Linux supplies the actual fork, exec and wait results. [Runner](../proof/producer_runner.rs) · [Producer](../src/process/producer.rs) [Completion](../src/process/completion.rs)
8. **Publication ordering and identity.** Open, edit, sync, and validation
   must succeed in order on the same staged handle before rename can be
   attempted. The first error propagates unchanged, with earlier failures
   distinct from an attempted rename. Verus also checks the Rust predicates
   against the observed type, link count and inode from the staged pathname
   and the missing/regular/error result from the destination lookup. The
   production driver supplies the original staged path, the exact parent and
   relative basename bytes, and the create-only setting to the Unix adapter.
   Verus checks that the lookup, rename and final sync use the same opened
   directory handle. The Linux trace checks the syscall flags and descriptor
   identity. A directory sync error follows a visible rename. Native tests replace the staged entry
   during editing and make two publishers compete for an absent destination.
   [Publication](../src/output/publication.rs) [Identity](../src/file_identity.rs)
9. **Signal setup and restore.** Signal setup blocks the watched mask before
   changing `SIGCHLD` disposition. Failed disposition setup attempts to
   restore the original mask. The public report preserves the setup error
   and rollback result. After setup it records disposition and mask
   restoration independently of the primary outcome. The CLI projection
   admits a zero wait word only when both restorations succeeded. On any
   earlier failure it retains the original status or error.
   For job-control suspension, successful installation of the default
   disposition obliges the wrapper to attempt reblocking and restoring the
   saved disposition, even if raising or unblocking failed. Unblocking
   requires a successful raise. A disposition failure and any earlier error
   remain distinguishable so a caller can determine whether continuing would
   preserve that signal's original disposition.
   Verus verifies the native singleton masks and their operation flags, the
   saved action passed back to libc, and the report's independent restore
   errno and first operation errno. The selected bit in the actual Linux mask
   follows the returning suspension law, including a failed reblock and
   musl's incidental unblock of its reserved signals. Replacing the unblock
   with a block violates the mask law even when the expected raw request
   reflects the change. Mutating the reblock to unblock or dropping the earlier
   errno violates the existing call and report laws. Actual delivery, stopping,
   continuation, and libc normalization of opaque action fields remain
   environmental obligations.
   [Returning suspension law](io-model.md#wait-and-delivery-effects)
   [Production stop refinement](../proof/native_stop.rs)
   Given a successful mask restore, Verus identifies newly eligible
   signals from the pending set sampled at that call and the old and saved
   masks. Native tests check the caller and child state on Linux.
   [Signal setup](../src/process/signals.rs)
10. **Stop and continue.** A suspension requires an initialized raw stop
   word for the admitted child's handle and an actual receipt of that
   stop signal after a poll of the same handle. All three observations
   must occur after this run's signal setup. An earlier log with the
   same PID, handle and signal cannot fill the new child's slots. The
   stop observation and the receipt can arrive in either order. The
   suspension uses the latest stop word and stop request still valid
   across subsequent wait and receipt events. [A match](../proof/job.rs)
   requires a suspension attempt. A mismatch consumes the request too. A continued wait clears both remembered
   values, and a received continue clears the request. Shared-group `SIGCONT` requires
   a fresh wait before deciding whether to forward. Substituting a different
   catchable stop in either source update fails the native receipt proof.
   In the report's supervision prefix every action, mask change and stop
   syscall belongs to an ordered stop protocol between an owned nonterminal
   poll and the next receive, or to the failed suspension immediately before
   cleanup. A successful unblock records a return to the wrapper. Whether
   the process stopped, who continued it and when it ran are external.
   Reusing a request across a continued wait or an attempted disposition
   change violates the witness law. A send to a different signal violates
   the native queue law. [Supervision](../src/process/supervision.rs) ·
   [Owned receipts](../proof/native_child.rs) · [Queue](../proof/native_stop.rs)
11. **Forwarding and exit.** The loop attempts to forward only a received
   signal and attempts it at most once. Before the next iteration, it must
   dispatch the signal except for the shared-group cases. There, kernel-origin
   `INT`, `QUIT`, `TSTP`, `TTIN` and `TTOU` rely on terminal group delivery.
   A userspace `CONT` can be skipped after a repoll finds no outstanding stop.
   A kernel-origin `HUP` or `CONT` is forwarded even if the child is running. Once a poll reaps the
   child, the loop returns that exact status without further supervision
   effects. A failed poll (including the continue repoll), suspension, or
   receive ends the loop with that exact error. Forwarding is best effort.
   The [caller theorem](../proof/routing.rs) accounts for each send on
   either side of the cleanup boundary. Its receipt index determines both
   its order among the other forwards and the only send it can justify.
   The [supervision loop](../src/process/supervision.rs) establishes the
   relation by composing the native history of one delivery at a time.
12. **Conditional progress.** Each completed nonterminal iteration
    decreases a rank toward waitability. The production loop proves that a
    sleeping receive has a finite point of continuous signal availability.
    Weak fairness gives that receiver service without prescribing which signal
    is chosen. Such service is guaranteed exactly while a notification is
    pending or the scheduled notification is still ahead. A successful
    sample at waitability requires and admits a terminal wait word.
    An older notification received before the target's notification
    leaves the later wake available. After coalescing, the next successful
    poll can reap the target even when the bit has cleared. The
    [wait adapter](../proof/native_wait.rs) needs a finite interruption
    rank only for retrying waits at or beyond waitability. A cleanup
    probe never retries. Both reaps keep the actual sample on the
    [child schedule](../proof/native_child.rs). Putting waitability
    between that sample and return fails verification. Placing a failed
    cleanup wait's errno sample at return also fails.
    [Wake proof](../src/process/wake.rs)
    · [Verified caller](../src/process/supervision.rs) · [Effect assumptions](./io-model.md#process-effects)

### Artifact bounds

13. **Exact range end.** Positioned artifact I/O and ELF section validation
    share one range calculation. For all `u64` offsets, counts, and sizes,
    it returns the exact end when the range fits and rejects it otherwise,
    including when the sum exceeds `u64`. [Artifact bounds](../src/file_bytes.rs)

### Caller-visible termination

14. **Exit code and terminating signal.** A normal code returns unchanged.
    Given a Linux terminating signal, the wrapper attempts to reset its
    disposition, unblock it, and raise the same signal, in order. If all
    three calls return, the fallback code is 128 plus the signal. A status
    with neither a code nor a signal yields 1. A Linux test distinguishes
    ordinary exit 143 from death by SIGTERM with TERM initially ignored
    and blocked in the wrapper. [Exit protocol](../src/process/completion.rs)

### Arguments, launch, and leases

15. **GNU quoting.** Decoding the double-quoted output recovers every input
    word in order, including an empty word and arbitrary non-UTF-8 bytes.
    The domain excludes embedded NUL, as Unix argv does. Verus checks both
    executable functions against the same byte-level parser and composes their
    contracts in the proof root. The GNU include classifier recognizes precisely
    a leading `@` followed by a nonempty suffix. Replacement validation uses
    the same classifier. The Linux fixture runs the nested replay through the flake's GNU
    `ar` and compares the archive byte for byte with a direct invocation on
    the original member names. [Classifier](../src/response/bounds.rs)
    [Codec](../src/quoting.rs) [Composition](../proof/lib.rs)
    [GNU ar fixture](../nix/tests/response.py)
16. **Path lists.** The proof traces requests for the next field, response reads
    and ordinary word callbacks together. Each read carries its occurrence
    address and the resolved, decoded filename. A successful walk produces the
    whole depth-first trace. An error or early stop produces a prefix, including
    any read that failed. This distinguishes empty files and separate reads of
    the same name. A malformed interval stops before its file is opened.
    Rewriting splices each encodable replacement into its original byte span,
    preserving delimiters, padding and untouched siblings. A staged name must
    be encodable. An unrepresentable rebase matters only if an enclosing file
    moves. For the default grammar, every accepted replacement parses as exactly
    that filename. A custom grammar supplies this spelling law in its vendor
    context. Verus rejected opening the raw spelling in place of the decoded
    name and requesting the next field before visiting the current child.
    [Field parser](../src/response/bounds.rs) · [Traversal](../src/response/paths.rs)
    · [Trace denotation](../src/response/model.rs) · [Native checks](../src/response/tests.rs)
17. **Caller state and launcher arguments.** Packing and unpacking preserve
    the three closed-descriptor bits and the ignored-SIGPIPE bit. Restoration
    marks selected slots close-on-exec in order. Success and `EBADF` confirm
    that the slot will be absent after ordinary exec. The flag changes preserve
    live descriptor bindings, including any spawn-error channel.
    Any other errno stops the hook without retry or a later disposition change.
    Earlier successful marks survive. Successful launcher splitting
    partitions the original byte strings into leading
    private options, the launcher word, and an untouched vendor suffix.
    Pre-main capture probes descriptors 0, 1 and 2, then the SIGPIPE action,
    retries an interrupted query and stores the four observed bits. A terminal
    descriptor query error is recorded as closed. A failed SIGPIPE query
    leaves its ignored bit clear. The native proof checks the exact descriptor
    and signal operands, the copied handler, the shared startup atomic and
    which restoration failures read and return the thread's errno.
    [Static entry](../proof/exec_runtime.rs) retains the constructor's
    precise query interval and packed byte even on Rust startup failure.
    Replacing `EPERM` with `EIO` after a query preserved the fallback bits
    and passed the old proof. Verus now rejects the changed errno and
    a changed packed byte at the constructor handoff.
    [Native caller proof](../proof/native_invocation.rs)
    The launcher requires an absolute path with a final name.
    The [Unix projection](../proof/path_coordinates.rs) derives the name
    and directory from the original spelling. The standalone shim
    constructs the adjacent hidden vendor path and preserves the caller's
    argv[0], including an empty argv[0]. A missing argv[0] defaults to the
    tool name. [Caller state](../src/process/caller.rs) [Command words](../src/process/command_words.rs)
18. **Command-scoped descriptors.** Registration retains the open file
    description above stderr and renders the retained slot in canonical
    decimal. Preparing a command clones each owning handle in order. Its
    hook arms cleanup before clearing any flag and stops at the first error.
    On success each staged path names its owner's open file description in
    the Linux exec model. Staged slots and lease duplicates are above stderr,
    so enabling them preserves the selected standard slots' absence after
    exec. Unlisted slots keep their flags. Dropping an armed
    hook attempts to set close-on-exec on every captured handle, including
    after a partial pass. Dropping an unused hook releases its owners without
    touching descriptor flags. A failed `Tool::exec` releases the attempted
    command before reporting the exec error, even if another tool prepared it.
    Reserving an input returns a writer and retains a distinct close-on-exec
    slot for the same open file description. Both start at offset zero.
    Public anonymous creation, registration, rewrite, pathname rendering and
    regular open have source-checked dispatch into the same native descriptor
    and regular-input laws. The writer and the retained owner describe the
    same open file description and have distinct slot numbers. A failed
    duplicate drops the new writer. A regular-open success transfers its
    original descriptor and metadata sampled on it. A rewrite propagates
    the original read or editor error, leaves the owner sequence unchanged
    on decline, and stages the exact replacement with the direct-stage law.
    A failed read drops the unused editor. A complete read calls it once.
    The proof rejects an incremented raw slot, an editor called with
    different bytes and a call on failed input. [Public file proof](../proof/public_files.rs)
    [Input helpers](../src/files/inputs.rs)
    [Registration](../src/files/staged.rs) [Inheritance](../src/files/inheritance.rs)
    [Command hook](../src/files/hook.rs) [Linux fixture](../nix/tests/contracts.rs)
19. **Scratch leases.** Preparation requires an opened, caller-owned directory
    with mode 0700, a successful exclusive lock, and matching path identity
    after locking. The first status check rejects an already-unsafe directory without waiting. A second status sample from the same descriptor after the lock checks its current owner and permissions before clearing entries. The first failing status or lock report retains its original error. Omitting the second check fails Verus and a native permission-handoff fixture. Under stable enumeration, marker preparation preserves
    unmarked nonempty directories, rejects invalid markers and, on success,
    leaves just the valid marker. Acquisition progress assumes finitely many binding races
    and returning calls. Recovery uses entry names from the locked directory
    and selects unlink or recursive removal using the observed entry type.
    An error may leave part of the last recursively removed entry. Cleanup
    reopens the directory through the lease before releasing it. If the
    independent lock succeeds and the opened and pathname identities agree,
    cleanup must attempt removal. An explicit release reports removal, contention, a detached
    binding, a failed observation or a failed removal. A failed recursive removal can already
    have removed descendants. This relies on lock exclusion, disjoint
    subtrees and a stable binding throughout removal. For launch, the command captures a duplicate above stderr with the
    original lease's open file description before child stdio setup. A Linux
    regression holds an exclusive flock in slot 2 and reacquires it on the
    inherited descriptor after exec. [Lease capture](../src/files/inheritance.rs)
    [Linux fixture](../nix/tests/contracts.rs) [Acquisition](../src/scratch/acquire.rs) [Marker](../src/scratch/prepare.rs) [Cleanup](../src/scratch/cleanup.rs)

### Artifact layout and byte transforms

20. **ELF section selection and edit isolation.** The pinned `object` reader
    resolves metadata for little-endian ELF64, including extended numbering
    and shared name suffixes. The adapter supplies the file header and table
    regions, the typed row slice and the string table. The native row accessor
    supplies each row's name, file range and compression status. Verus checks
    traversal in slice order and matching against the requested byte name.
    The wrapper checks ranges against the logical file length, rejects
    matching compressed file-backed sections, and checks every selected nonempty range
    for overlap with header storage and other file-backed sections. Validation
    finishes before the first callback. Each callback receives the bytes
    at its section offset in the original image, including every completed
    callback before an error. Returning true requests a write of that fixed-size
    buffer at the same offset. A failed payload read records the offset and length of the next planned section. A payload error returns the failing read or
    write error. A failed write preserves the length and the bytes outside
    the attempted range, including earlier disjoint edits, under the
    positioned-I/O contract. The dependency checks and native fixtures exercise the adapter's
    interpretation of concrete ELF bytes. [Object adapter](../src/artifact/object_elf.rs)
    [Edit policy](../src/artifact/elf.rs) [Callback proof](../src/artifact/sections.rs)
    [Dependency harnesses](../proof/object_elf.rs) [Native fixtures](../src/tests.rs)
    For one invocation, two budgets give the number of successful
    reservations for the overlap workspace and the callback plan. Each
    successful reservation is followed by one append. The typed row
    observations and these budgets determine the exact first preflight error.
    Such an error leaves the modeled edits, callbacks and writes untouched.
    After preflight succeeds, an error must
    match a recorded payload I/O failure. The allocator and the underlying
    reader determine the observations for a real invocation.
    [Reservation model](../src/artifact/elf.rs) · [Earlier allocation experiment](./simplification.md#measured-alternatives)

    Both public file entry points start from one admitted descriptor. The
    first status check precedes the metadata cache, and each miss preserves
    the open description, seek position and image as it advances the
    allocation and read state. The same state enters payload editing. The
    version predicate receives fields derived from the original header
    bytes before any structural table request. The default declines
    alternate versions. The first metadata error reaches the caller before
    payload processing. The planner validates every selected interval
    against the occupied intervals before reading payloads. The returning
    callback receives the bytes read, and approval invokes the checked
    Artifact write at the same offset. A later failure preserves the
    completed disjoint writes. The proof assumes LP64 Linux I/O, live Rust
    allocations and typed reborrows, stable outside file contents and
    status flags, and returning callbacks.
    [Public file composition](../proof/elf_wire_admission.rs) · [Source binding](../nix/elf-editor.nix)

    Shifting any metadata, payload-read or payload-write offset, replacing
    the header's machine field, accepting alternate versions by default,
    skipping the initial status check, or suppressing a planning error each
    fails a Verus obligation.

    The borrowed-buffer entry uses the same public planner and payload
    driver with exact slice windows. Verus checks the shipped Rust range
    index from its checked subtraction and bound through the raw offset
    and length used for reborrowing. The typed metadata view retains
    that address and provenance, including empty windows ending at EOF.
    The raw operations require the Rust live-slice cast, in-allocation
    pointer offset, and initialized raw reborrow contracts. Validated
    writes copy into the same mutable slice at the checked offset
    without descriptor calls. An allocation failure preserves prior
    disjoint approved writes. Shifting a metadata or payload slice,
    shifting the write, or skipping overlap validation fails Verus.
    [Borrowed-buffer proof](../proof/elf_wire_admission.rs) · [Pinned range source](../nix/elf-editor.nix) · [Slice write](../src/file_bytes.rs)

21. **Archive bounds and names.** One physical trajectory determines the
    admitted members in order and the offset where traversal stops. The public
    opener consumes a stateful reader and asks it once for eight bytes at offset
    zero when the declared length is at least eight. The destination starts
    zero-filled. A recognized magic retains that reader after the call and the
    original size. The caller's read error returns unchanged. The public
    header visitor uses that reader, the retained size and the detected format
    with a cursor starting at eight. Verus rejects a shifted magic read,
    a thin magic classified as regular and altered header-visitor arguments.
    Verus checks the shipping date accessor through Rust's pinned ASCII trim.
    The independent span law identifies the first and last nonwhitespace bytes
    in the original date field. An all-whitespace field returns an empty
    slice at the end of the field. Shifting the original field by one byte
    fails the coordinate law. The exhaustive Kani harness checks the native
    returned address and bytes for every 12-byte field.
    [Public opener and visitor proof](../proof/archive_api.rs)
    [Date harness](../proof/kani_object.rs)

    Each step decodes a 60-byte header at its file offset. A regular member advances past
    even-padded data. An ordinary external thin member advances past the header
    alone. Verus checks decimal conversion, padding and file-offset arithmetic.
    The layout is complete exactly when the trajectory reaches the archive
    limit. A regular member or a physically stored thin table with odd data
    length needs one byte of physical padding. The wrapper preserves that byte
    as opaque storage. The pinned object reader can list a final member whose
    payload fits and whose padding is missing. Its payload read still checks
    the payload extent. In a native comparison, GNU ar also listed the archive
    missing the final pad. The wrapper rejects the missing pad before visiting
    that member, and normalization leaves the whole image unchanged.
    [Physical layout](../src/archive/layout.rs)
    [Archive format](https://man.freebsd.org/cgi/man.cgi?apropos=0&manpath=FreeBSD+7.4-RELEASE+and+Ports&query=ar&sektion=5)
    For the public positioned walk, the trace determines the cursor's
    next request and uses each call's actual reply. The walker supplies the
    exact bytes read for each visited member. A read or visitor error is
    returned unchanged. A short tail requires no read. Every terminal outcome
    ends the trace. Thin-name lookup serves the object reader from the
    captured headers and the GNU table read at its payload offset. An inline
    name ends at the first slash, or the first space if there is no slash. The
    returned slice borrows those header bytes after checking the object
    reader's candidate. A long name starts at the table offset plus the
    header's decimal index and must
    occupy an entire delimited entry. For every in-bounds request, the object
    reader serves empty reads and every range contained in one captured
    region (magic, name table, or retained header). The collection loop proves the
    physical offset ordering required by its binary search. The thin-path driver keeps the four
    leading physical headers when present for the pinned object reader. It
    visits the first ordinary member for each distinct 16-byte name field
    in physical order. A structural failure prevents all callbacks. An invalid
    later name preserves the earlier visitor prefix. Given successful reads
    and reservations, a supported thin layout completes if the pinned object
    reader accepts the retained data and supplies valid ordinary name candidates.
    For a GNU nested reference, the driver resolves the complete containing-archive
    name at the declared table index. The [callback proof](../proof/archive_api.rs)
    preserves the source allocation's provenance and exact displacement
    relative to the live header or table. It does not open the container or validate
    its member offset against that separate file. For archive normalization the walker
    validates the entire input layout before the first mutation. It compares
    date, UID and GID fields, skips already normalized fields and the
    all-space fields of a name-table header, and records each selected field's
    absolute file offset during the scan. Writes use those offsets in order.
    A write failure preserves all
    earlier successful writes and permits changes only inside the attempted
    field. All bytes outside the selected fields survive. On success, parsing the actual output
    with the same normalization value yields an empty edit plan for regular and thin archives.
    With a stable file, a second pass issues no writes. The public normalizer
    checks edit mode before inspecting the image, including unrecognized inputs.
    For a file, this is an `F_GETFL` on the artifact's open file description.
    An append or flag-read error ends the operation without inspecting the
    image, reserving storage or writing. Starting with the artifact's recorded
    size, the proof composes the actual magic and header reads, retained-offset
    reservation and positioned writes with the native Artifact dispatcher.
    Each retained offset requires one successful one-slot reservation before
    insertion. A reservation failure keeps its original cause under
    `io::ErrorKind::Other` and ends the scan before any image edit, provided
    Rust can allocate the boxed reservation error. Allocation abort is another
    terminal prefix, before any image edit. On Linux
    the header reads retain native errno and unexpected EOF because their
    possible errors have no `InvalidData` kind. Every outcome preserves the
    descriptor slot, open file description, seek position and close-on-exec
    flag. Each attempted file write checks flags on that same description.
    The proof links the descriptor and allocator states at consecutive calls.
    The magic selects the physical walk. Each admitted header determines
    the next offset and whether to reserve one slot. EOF and a short tail
    require no read. A native failure requires a file, a reservation error
    identifies the final allocation reply and a malformed report requires an
    invalid plan. A valid plan bounds the number of allocation attempts even
    on failure. An empty plan in borrowed memory always succeeds. The next
    read uses the resulting image and retains the earlier rewrite history,
    including after a partial write. Duplicating a magic or header read,
    substituting a native error and restoring an earlier read or rewrite
    history all fail Verus.
    The proof depends on the Rust `Vec` reservation and spare-capacity push
    guarantees and the native Artifact assumptions for stable storage and syscall
    outcomes. Removing the initial check, shifting reads or writes, changing
    the normalization bytes, relabeling a header I/O error or requesting zero
    extra slots fails Verus on the extracted bodies.
    [Public normalization proof](../proof/archive_metadata.rs)
    [Native Artifact operations](../proof/native_artifact.rs)
    [Rust Vec capacity contract](https://doc.rust-lang.org/std/vec/struct.Vec.html#guarantees)
    [Fixed-point proof](../proof/archive_normal_form.rs)
    [Header fields](../src/archive/header.rs) [Traversal](../src/archive/layout.rs)
    [Thin-path driver](../src/archive/thin.rs) [Slices and file coordinates](../src/archive/index.rs) [Metadata writes](../src/artifact/metadata.rs)
    Verus rejects a walker that continues after a visitor break, a writer that
    shifts a planned field by one byte, and inline name resolution that always
    chooses the first space. The positioned trace law rejects rounding a
    read offset up to an odd byte and relabeling a visitor error as malformed
    input. Verus obtains each event at the actual Rust closure call and chains
    the reader's and visitor's states across the whole walk. Each read begins
    with 60 zero bytes, and a successful read supplies the header delivered to
    the visitor. Each primitive invocation consumes its closure reborrow once.
    Adding a second invocation in the traversal, even when its result is
    discarded, or changing the initial read buffer fails verification. The public reuse fixture supplies a changing partial
    fill on successive walks. The terminal fixture checks the
    attempted offsets and original errno for a read failure after one
    callback and the absence of a later read after a visitor break or error.
    [Closure bridge and fixtures](../src/archive.rs)
22. **Store hashes and path maps.** The scan accepts exactly when some whole 32-byte window
    uses the Nix base32 alphabet. Its state composes across arbitrary block splits. Both hash editors implement the greedy specification on the
    original bytes, replace exactly 32 bytes per match, and preserve all gaps
    and length. The general blanker changes the bytes exactly when scanning the original image
    finds a candidate. It leaves no candidate, so a second call preserves every byte and returns
    false. [Client proof](../proof/lib.rs)
    For the [known-hash editor](../proof/public_values.rs) both constructors
    establish the Nix alphabet invariant. The same normalization proof
    excludes the chosen hash from the edited output and relates the return
    value to both a previous match and an actual byte change. Other hashes
    may remain. A second call for that hash must return false.
    Positioned scanning reads consecutive blocks of at most 64 KiB,
    stops at the first block containing a completed match, and propagates
    the first read error. Given successful reads of a stable image it returns
    exactly whether that image contains a candidate. The public entry takes
    its limit from the artifact's recorded size and sends each block to the
    original borrowed descriptor. The pinned Unix exact-read loop connects
    every block to its contiguous segment of pread calls and distinguishes
    retry, short progress, EOF and the terminal errno. The borrowed buffer
    branch uses the same window predicate and requests no reads. Decrementing
    the native offset or the recorded scan length fails the composition.
    The public scan uses the [same artifact](../proof/native_artifact.rs)
    as reads, writes and rewrites. The [block schedule](../src/nix_store/positioned.rs)
    starts at byte zero even after an earlier read or failed edit. Its exact
    read attempts extend the incoming history. Verus rejects a repeated
    block read, a restored stale file state, lost rewrite records on error,
    or substituting EOF for every failed block.
    The proof assumes the kernel's positioned-read and errno observations,
    stable bytes for positive reads, sufficient scratch allocation, and
    returning calls. [Native scanner](../proof/store_scan.rs)
    Lexical extraction checks
    the observed store components and the 32 bytes of the hash. The prefix-map
    parser decodes every escape, separator and rule in order or rejects the
    input. Remapping selects the last component-boundary prefix match and
    appends its exact suffix. Joining two encoded maps with a colon parses exactly when both
    parse. A lookup in the joined map uses the second map’s result wherever it matches and
    otherwise uses the first map’s result. A mapped working directory must be absolute
    and both metadata lookups must identify the same device and inode.
    Verus checks the public cwd failure, alias and nonregular-file branches.
    The remap uses the original cwd bytes and makes no stat request after a
    failed cwd read or a nonabsolute nomination. It samples `.` first and
    samples the nominated alias only when that lookup succeeds. The same
    native metadata fields supply scratch identity, response-file mode and
    the public comparisons. Verus follows the pinned GNU and musl
    `getcwd` branches to the original capacity and x86_64 or aarch64 syscall.
    It checks the initialized byte count, exact errno, the GNU fallback
    trigger and its final suffix move, and exclusion of the NUL from the
    returned path. Each libc reply in the Rust range-error loop retains its
    native syscall and optional walk observations. Omitting GNU's fallback
    on `ENAMETOOLONG` or accepting a nonabsolute raw reply in musl fails the
    refinement. A source-bound GNU parent step verifies the actual openat
    and parent status, previous stream release, transfer of the new
    descriptor, ordered entry selection, rewind, exact suffix prepend, and
    error cleanup. Omitting the rewind fails the ordered selection law.
    Omitting release of the previous stream fails the descriptor frame law.
    Verus composes the complete GNU fallback from its original dot and
    slash samples, through each selected parent step, to close of the final
    stream and the caller-buffer move. It verifies the observed device and
    inode stop rule, slash for an empty component list, the exact names in
    ancestor-first order, the descriptor frame, and the original terminal
    errno through cleanup. Comparing only the inode fails the root law.
    Rust retries at strictly increasing returning
    allocation capacities bounded by `isize::MAX`. The model assumes
    returning Linux and libc leaf calls, finite parent opens and directory
    reads, initialized buffer writes, and stable directory, mount and
    descriptor bindings for interpreting a path. Its openat uses the pinned
    libc's read-only flags. GNU fdopendir sets close-on-exec later, so a
    concurrent exec can observe that interval.
    [GNU walk](../proof/public_files_ancestors.rs) · [Native cwd](../proof/public_files_cwd.rs) · [Public file helpers](../proof/public_files.rs)
    [Scanner](../src/nix_store/scan.rs)
    [Positioned reads](../src/nix_store/positioned.rs) [Store paths](../src/nix_store/lexical.rs)
    [Editors](../src/nix_store/blank.rs) [Parser](../src/path_prefix_map/parse.rs)
    [Path map](../src/path_prefix_map/remap.rs)

    The public map reads `BUILD_PATH_PREFIX_MAP` once. The [read guard](../proof/public_values_environment.rs)
    provides the rows at that acquisition. An extra lookup fails the
    [entry contract](../proof/public_values.rs) even if both values agree.
    An unset variable supplies empty bytes. A present value supplies its exact
    Unix bytes. An invalid encoding yields the stated `Other` error and
    diagnostic. The public parse, emptiness and lookup methods refine the
    same rule sequence. The public store path wrapper selects the first
    normal component after a whole-component prefix and rejects any
    following parent component. The production wrapper compares both
    standard-library component cursors directly. The pinned Unix forward
    cursor yields the initial root or relative dot, skips repeated
    separators and interior dots, and retains parent and ordinary
    components with their exact bytes. The proof checks the prefix and
    remainder for arbitrary byte spellings. Accepting a component without
    comparing its bytes fails verification. This relies on the standard
    Unix byte view and scalar byte equality. A native differential covers
    roots, dots, parents, boundary lookalikes, NUL and non-UTF-8 names.
    [Public values](../proof/public_values.rs) · [Pinned cursor](../proof/path_coordinates.rs)

### Post-spawn errors

23. **Direct-child cleanup.** Rejected output pipes and fatal supervision
    errors use the same post-spawn driver. Linux reports the presence of each
    output pipe. The verified admission rule rejects either implicit output
    pipe before entering the supervision loop. A successful wait returns the exact
    child status. After an error the driver preserves the original error.
    `ECHILD` ends cleanup immediately. Other failures trigger a nonblocking
    ownership probe. Only an outstanding child is sent `SIGKILL`, and
    a successful kill or `ESRCH` triggers a wait attempt. The report preserves
    the terminal status recovered by the probe or wait, or the stage and errno
    of the failed cleanup. Loss of ownership leaves the direct child unaccounted
    for. Verus rejects reporting zero for an arbitrary recovered status and
    treating a failed final wait as permission to retry. A Linux fixture denies
    each cleanup syscall independently and checks the public report. This
    accounts for the direct child only. Vendor descendants can remain active.
    [Driver](../src/process/reap.rs) · [Linux adapter](../src/process.rs) ·
    [Public fixture](../nix/tests/process_lifecycle.py) · [Status regression](../src/process/tests.rs)

### Wrapper entry and exec

24. **Startup, callback, and exit byte.** The public entry for both standalone
    and launcher modes resolves the invocation and constructs the tool before
    invoking the supplied adapter exactly once. An error at any of these
    steps triggers one diagnostic attempt with that exact error and returns
    status 1. A returning adapter's integer status supplies the low eight
    bits of the process exit code. The shipped shim and `Tool::exec` share the overlay driver.
    If exec returns, the driver attempts descriptor flag restoration, attempts
    to ignore `SIGPIPE`, and reports the original exec error only when that
    signal setup succeeds. All returning paths from this driver yield 127.
    Successful exec and signal death transfer control to the kernel.
    Native launcher tests exercise invalid startup, callback errors, the
    diagnostic label, non-UTF-8 argv, and a negative callback status.
    [Entry and exec](../src/process/entry.rs) [Invocation](../src/process/invocation.rs)
    The diagnostic proof follows pinned `StderrLock` writes to fd 2, including
    exact suffix progress, retry after `EINTR`, and the original write errno.
    It checks the captured startup or exec error in the source-linked message
    and retains the difference between a stopping error and Rust's per-fragment
    `EBADF` suppression. The packaged shim and `Tool::exec` retain the raw
    `signal(SIGPIPE, SIG_IGN)` request and reply across errno reads and stderr
    writes. A returned exec failure requires one guard call, one report on
    success and none on `SIG_ERR`. Both cases yield 127. Startup reports
    with the initial ignored disposition and returns 1. Replacing the native
    guard with `false` or skipping the call and returning 127 fails Verus.
    The [static fixture](../nix/tests/startup_hooks.py) observes the guard
    before the first write and injects `EACCES` to check silence and status.
    [Signal primitive](../proof/native_invocation.rs) · [Public overlay](../proof/public_exec.rs)
    The remaining assumptions cover stable ownership of the descriptor table
    and disposition, Linux write and pipe results, formatter spelling and
    fragmentation, and progress of the stderr lock and writes.
    [Native checks](../nix/tests/supervision.py) · [Diagnostic refinement](../proof/native_diagnostic.rs) · [Diagnostic exit proof](../proof/diagnostic_exit.rs) · [Diagnostic effects](./io-model.md#process-effects)

25. **Command passed to exec.** The shipped binary calls a verified
    standalone driver. It reads argv, resolves the executable name, builds
    its adjacent vendor command and passes it to the overlay operation.
    A startup failure reports status 1 before attempting exec. The
    [prepared invocation proof](../proof/exec_runtime.rs) separately
    checks that an executable lookup error and an absent basename
    satisfy its input condition. Reinstating the nested pattern guard
    excludes the lookup error and fails this check. A returning
    exec failure releases that command, attempts to protect the diagnostic
    and returns 127. The proof relates the attempted program, caller argv[0],
    argument bytes and saved caller state to the initial observations.
    The public command builder shares these steps. Prepared arguments can
    replace its words and append their owners. The native adapter supplies the standard-library setters,
    hook installation and the exec operation. [Command construction](../src/process/command_words.rs)
    [Native bindings](../src/process.rs) [Failed exec](../src/process/entry.rs)

    The public overlay theorem preserves the same command identity across
    the returning `CommandExt::exec` boundary, takes a byte snapshot from its
    getter before consuming it, and composes the original whole Rust error
    with the SIGPIPE guard and fd 2 diagnostic. Both launch paths consume
    the same [materialized command](../proof/command_materialization.rs).
    [`prepared_forward`](../proof/public_exec.rs) joins the prepared
    words, prior and appended owners and sampled caller byte to the actual
    in-place attempt. On transfer it identifies the caller PID, vendor
    request, installed arguments including GNU shell fallback, and the
    installed open file description at every retained slot. On failure it
    preserves the 127 report and ordered release and diagnostic. A NUL
    anywhere in the requested words, including the vendor, yields the
    embedded-NUL error with no stream setup or hook. Verus rejected using
    the vendor for argv[0], passing an empty owner list, and claiming the
    final lease's slots were absent after successful transfer.
    The actual staged attachment and destructor bodies derive their capture
    and restoration rules. Cargo's native checks exercise command destruction
    and Kani checks two retained owners and all bounded flag failures.
    The public adapter now uses the extracted Rust `CommandExt::exec` prelude.
    Its returning diagnostic requires a receipt from the original command's
    native configuration and environment. Invalid input stops before stream
    setup. After a successful setup, the environment read guard stays in
    scope through the in-place call. The scope releases it before dropping
    the retained parent ends on a return or unwind. Transfer and abort have
    no Rust cleanup within that scope. The returned diagnostic preserves the
    whole Rust error, including a caller hook's custom error. The
    [public projection](../proof/public_exec.rs) now cases on the actual
    outcome of the [native attempt](../proof/supervised_command.rs).
    Replacing an OS number with zero, constructing an OS error for an
    arbitrary caller closure, relabeling a native error as invalid input
    or resuming a terminal outcome all fail verification. The source
    sequence after admission uses the same pinned libc lookup and modeled
    Linux replacement as supervised execution. Its returning prefixes
    separate failures in native setup, the particular callback, and the
    final attempt. The caller hook contract determines whether its stop
    returns a Rust error, unwinds, aborts, or replaces the process. The
    pinned stream preparation and remap use the same descriptor law for
    both launch modes. In-place preparation accepts vacant standard slots.
    [Direct setup](../proof/native_pipes.rs) calls the pinned setup with
    the same task as the exec tail. Its handoff retains the native history,
    table and decisive error through [public exec](../proof/public_exec.rs).
    The history splits into one native interval per reached stream and
    reverse cleanup of earlier pairs on failure. Replacing every error
    with EINVAL or probing null stderr before stdin fails the law, even
    when the extra temporary is closed. The [diagnostic view](../proof/public_exec.rs)
    shares the caller's PID, descriptor table and linked descriptor ABI
    with the returning attempt and command release.
    The production in-place prefix records the prepared slots and the exact
    ordered dup2 results before credentials or cwd can act. The returning
    or unwinding cleanup consumes the actual child owners before releasing
    the read guard, then consumes the actual parent owners. Each owner
    refers to a numeric slot, including any binding installed earlier by
    remap. In-place credentials use the same exact group ID, implicit
    supplementary group clearing and user ID effects as fork-child setup.
    After cwd, the exact signed optional process-group request precedes
    the default SIGPIPE reset. A failure of either operation prevents hooks
    and replacement. The signal reset preserves the blocked set and
    descriptor table. The stable scope excludes nightly-only explicit
    supplementary groups, chroot, setsid and the compiler's broken-pipe
    override. Linux supplies the signed process-group call and the
    process's successful signal-disposition change or the returning error.
    The exact pinned environment constructor reuses the command argument
    array's owning slots and trailing null proof. Removing the initial
    null slot fails the constructor proof. Direct and supervised execution
    borrow the array's address at the pinned post-hook environment store.
    The replacement receipt carries those exact rows when an override is
    present. A returning failure restores the cell from immediately before
    the store. The external storage contract is a live, nonzero address of
    the same vector allocation whose slots own the C strings during lookup.
    The direct adapter reads the same native command fields as the forked
    child. Both use the checked Rust stream preparation. The direct trace
    records the resulting descriptor table with the returned stream owners
    or the original table with the preparation error. The runtime projection
    supplies the same current process table on both sides of preparation.
    The [parent session](../proof/native_parent.rs) carries the original
    command's choices through the guarded [spawn](../proof/native_pipes.rs).
    Reservation failure, invalid input, ordered preparation failure and
    channel rejection retain distinct native evidence. When a child is
    born, its fork table retains the prepared bindings. Admission records
    that process's peers after dropping any captured stdin writer. Swapping
    stdout and stderr just around the native spawn, then swapping them back,
    fails the [launch handoff](../src/process/launch.rs).
    The pinned in-place and fork paths share the mutable callback visitor.
    The exact attempted ordinals determine which retained leases become
    armed even when the first flag request fails. Unvisited callbacks keep
    their original state and the returned command retains the updated
    captures for destruction. The pinned flag operation preserves cwd
    and the environment cell. The direct callback prefix check rejects
    omitting its last configured callback. The closure drop proof
    establishes the armed lease's restoration pass. The normal public
    release checks the pinned boxed callback traversal and last-owner
    close before the diagnostic. Rust's owning scopes, caller hook and destructor
    termination, Display spelling and termination, descriptor and signal
    stability during reporting, and Linux progress remain premises.
    A pinned runtime probe observed fd 1 close on replacement when it
    started closed and the command chose `Stdio::null()`.
    [Public overlay](../proof/public_exec.rs) ·
    [Pinned excerpt](../nix/supervised-command.sh) ·
    [Process group](../proof/native_group.rs) ·
    [Signal reset](../proof/native_invocation.rs) ·
    [Pointer array storage](../proof/command_runtime.rs) ·
    [Descriptor laws](../proof/native_pipes.rs) ·
    [Mutable callback visitor](../proof/native_parent.rs) ·
    [In-place obligations](./io-model.md#in-place-command-admission) ·
    [Staged owner check](../proof/kani.rs)

The returning library entry and public Tool methods share the logical name,
installed path, argv[0], vendor, launcher options, arguments and input owners.
Setting the vendor or selecting the installed argv[0] preserves every other
field. A prepared replacement retains the old owners before the supplied
owners, including repeated references. A command loads the caller byte before
the supplied argument conversion. For any returning conversion yielding an
iterator that satisfies the finite iterator laws, the proof relates the
result to that actual iterator's words, including empty words and duplicates.
Private launcher options enter the command only if a caller explicitly
supplies them. Changing the atomic load order, substituting argv[0] for the
executable, overwriting launcher options during preparation, and updating the
vendor during argv[0] selection each failed Verus. The Linux fixture checks
the changed atomic word, the earlier restoration hook and literal arguments.
Pinned Rust materialization stores one native C string per supplied word.
The program getter and argument iterator expose the converted bytes. The
iterator skips argv[0] and the terminal null pointer, preserving empty
arguments and repetitions. An embedded NUL in the program, argv[0] or an
argument substitutes the literal `<string-with-nul>` and sets a remembered
error. With inherited environment and default command options, exec and
spawn report InvalidInput before stream setup, hooks or transfer; later
installing a valid argv[0] preserves the earlier error. An actual empty
argument and the literal marker are valid words. The source-bound native
adapter retains the selected caller restoration and staged owners.
Corrupting the fallback word, forgetting the flag, including argv[0] in
the iterator, and admitting a bad spawn each failed verification. Rust's
CString ownership and allocation, terminating caller iteration and native
primitive effects remain premises. [Pinned command](../proof/command_runtime.rs) ·
[Native public image](../proof/command_materialization.rs)
[Public command methods](../proof/tool_values.rs) · [Source binding](../nix/public-exec.nix) · [Linux fixture](../src/process/invocation.rs)

### Direct output, whole-file rewrites and byte grammars

The extracted public `run_command` body passes its original command and
borrowed lease to the native supervisor with diagnostics disabled. The
report keeps the exact owned child's terminal word even when restoration
fails. The source-linked retirement runs before the report is returned, and
the public proof retains the physical history through retirement. The raw
entry and the completion entry both take their ABI and libc selection from
the target of the supplied signal adapter.
[Public source](../nix/native-delivery.nix) · [Run report refinement](../proof/native_parent.rs)

The source-linked native `run_then` projection uses the actual runner's
selected tool name and borrowed scratch lease, the same owned command at
launch and retirement, and the existing completion law. On any returning
launch failure the diagnostic uses the original error and the program from
the live command, before command cleanup. The same report determines whether
to discard or call the original callback and how to project the final status.
An exited result retains the exact terminal word from the owned child's
wait. The nonzero exited arm moves the actual restored caller thread into
status propagation after the source-ordered scratch release and callback
discard. A returning cut carries the same process, thread and target with
an extension of the earlier native chronology. It permits intervening
destructor and cleanup effects on the live mask, dispositions and pending
set. Reset, unmask and raise derive the selected signal state from that
thread's current state. Numeric fallback uses the same word without
issuing a replay operation. Every other branch skips the propagation arm.
Moving propagation ahead of resource retirement fails the source-linked
discard check. Skipping the live-state observation loses the required
exit cut. Erasing the low byte of the wait word fails the result and
signal-path postconditions.
The scratch lease selected by the actual runner
is a borrowed view of the file in the public scratch owner. A successful
lease capture is derived from that same file’s slot and open description,
which also identify the original descriptor consumed by native scratch
release. Omitting the borrow in the production runner fails the inherited
lease postcondition. Native scratch destruction now returns its release
observation and projects the same consumed-lease law over the final physical
descriptor table. The public runner passes the physical actor from command
retirement into the shared completion gate. A returning callback or
destructor preserves the earlier descriptor history. An early destructor
passes its resulting namespace to cleanup. A later destructor or successful
callback starts from the actor returned by cleanup. The returning theorem
requires the original owner to remain live through command retirement and
the namespace sampled at the cleanup cut to satisfy the stable cleanup scope.
A native fixture distinguishes the two destructor orders by rebinding the
scratch path and observing which directories survive. Reversing the early
discard and release loses the moved directory and fails the gate's
independent order law. On removal failure the same cleanup actor supplies
the current stderr slot and original report before either a later callback
or status propagation. Kani executes the production runner with a
hook-owned drop observer.
Changing the diagnostic to act on setup failure fails both its omission and
forbidden-emission assertions. The actual pre-retirement actor supplies the
same current descriptor 2 to the pinned native writer. The program bytes,
logical name and whole original error determine the formatter's
fragments under the platform display contracts. Returning writes record
that descriptor's description and accepted lengths. They satisfy the
existing prefix and suppressed-`EBADF` laws. The same write receipt
describes the last kernel effect on a fatal broken-pipe prefix. It admits
a partial accepted count as well as zero accepted bytes with `EPIPE`.
The kernel delivery premise excludes an ordinary return, and Verus
excludes appending that last effect to a returning writer trace. The
pinned launch body and compiled control flow put the launch diagnostic
before destruction of the command, scratch owner and callback. Source
assertions identify the callback state at both scratch calls. The scratch
proof identifies the original and reopened descriptors as retired before
the removal-failure warning. This allows an earlier callback discard on
the error arm without allowing callback invocation or status propagation
after a fatal write. The existing live fixture induced a fatal launch
diagnostic and distinguished returning ignored, blocked and
state-preserving handled signals. Rebinding the write to slot 1 and
admitting a default broken-pipe return fail Verus.
[Observable prefix](./io-model.md#process-effects) ·
[Terminal write law](../proof/diagnostic_exit.rs) · [Compiler cut](../nix/tests/editor-unwind.py)

The theorem relies on the native primitive receipts, the platform's
`Display` and lossy path conversion contracts, stable descriptors and
signal state during returning writes, and the completion port. Caller
callback and destructor behavior, ambient interference and asynchronous
nonreturn remain external. The handoff assumes that intervening effects
returning to propagation reach its cut on the same thread. The standalone forwarding path retains
its stronger guarded write precondition.
[Producer composition](../proof/public_producer.rs) · [Pinned source](../nix/public-producer.nix) · [Native retirement](../proof/native_parent.rs) · [Native diagnostics](../proof/native_diagnostic.rs) · [Native exit signals](../proof/native_exit_signal.rs) · [Native scratch fixture](../nix/tests/process_lifecycle.py) · [Kani observer](../proof/producer_runner.rs)

`edit_output` observes the pinned Rust command's configured cwd and preserves
the exact joined bytes at preflight and error projection. A failed preflight
prevents launch. The adapter relies on stability of cwd and path bindings.
Ignoring the configured cwd fails the public postcondition.
[Producer composition](../proof/public_producer.rs)

The extracted `Tool::supervise` body passes the tool's stored arguments to
the pinned command builder and moves its native command line and staged
hook owners into native supervision. The command retains its argument
order, embedded-NUL indication and captured caller state at the call to
`run_then`. Substituting an empty argument slice in the public method
fails the image postcondition. Supervision uses no scratch owner. A
separate lemma admits that case for any descriptor table. It rejected
the earlier ownership predicate, which excluded the absent owner.
The extracted empty completion and its discard
leave the actor at the command-retirement cut. Returning status projection
keeps the original supervision error, uses 127 for launch failure, or
projects the exact terminal wait word while retaining the descriptor and
signal observations.

For every admitted child, the pinned fork fields preserve the original
program, argv, credentials, cwd and supplied hooks in order, including the
caller state. The shared `HookTarget` law appends the captured owner of
the actual duplicate on a borrowed-lease launch. Removing the final
supervisor registration from the observed fork fields must recover
exactly that image. The native `run_command` proof retains this evidence
through child release and any returned diagnostic. Changing cwd in the
group-configuration adapter fails the image-preservation postcondition.
Inserting an extra caller hook before lease registration preserves the
lease-capture list and fails the exact hook-append law.

The built-in restoration capture is the actual `CallerState`, distinct
from arbitrary callback identities. At each visited index, the pinned
child visitor records both descriptor and SIGPIPE images on the same
child actor. The direct and supervised loops retain the chain from
entry to return and stop on the first error. The native restoration
adapter proves the selected close-on-exec prefix, the conditional SIGPIPE
change and the returned errno. Dropping this value leaves the descriptor
table unchanged. Clearing the ignored bit in the native call fails the
restoration effect law.

The pinned Rust SIGPIPE reset uses the child actor that runs the hooks.
The empty hook list carries the default disposition directly into exec.
For the built-in sequence, `tool_registration` derives the hook premise
from the exact captures and their above-stderr bindings. `builtin_prefix`
carries the selected closures and SIGPIPE setting across every subsequent
lease. On successful replacement, `fork_child` proves that each selected
standard slot is absent and SIGPIPE is ignored exactly when requested.
Changing the raw reset action to ignore fails the native reset law.

The proof assumes that child views agree at callback boundaries. The
descriptor-flag and environment writes preserve SIGPIPE. The supervisor's
parent-death, mask and SIGCHLD operations leave standard descriptors and
SIGPIPE alone. These frame conditions, the Linux descriptor, signal, errno
and exec contracts, and the correspondence between parent and child fork
observations remain external. Arbitrary callbacks may change either
resource. The child failure packet carries the errno when sent successfully.
Intermediate images remain local to the child.
[Pinned reset and hook order](../nix/child-setup.sh) ·
[Capture order](../proof/native_pipes.rs) ·
[Child visitor](../proof/native_parent.rs) ·
[Native restoration](../proof/native_invocation.rs) ·
[Restoration law](../src/process/caller.rs) ·
[Capture drop](../proof/command_drop.rs) ·
[Exec handoff](../proof/launch_channel.rs)

[Public entry](../proof/public_producer.rs) ·
[Owned command](../proof/command_materialization.rs) ·
[Fork image](../proof/native_parent.rs) · [Launch contract](../src/process/launch.rs) ·
[Lease registration](../src/files/inheritance.rs) ·
[Source binding](../nix/public-producer.nix)

For both output producers, every new fork carries the caller’s program,
argument words, credentials, working directory and hook captures before
the supervisor hook. This includes a child that sends a setup error.
Clearing only the working directory at either producer’s launch handoff
fails the [shared session proof](../proof/native_parent.rs).

The native direct producer links the source of `Tool::edit_output`,
`edit_after` and `direct::produce` to one returning parent history. The
nofollow preflight preserves the parent descriptor table. Its resulting actor
starts supervision of the same command with no scratch and no diagnostic.
The complete report and retirement cut authorize the shared direct edit only
after clean zero. Every decline preserves the original report and skips the
second lookup. The actual command-retired history anchors the admitted edit,
including checked artifact admission with the same file and size. Using the
pre-launch actor as that anchor fails the native composition. The pinned
Rust MIR checks that a returning preflight error drops the original editor
before the untouched command under both panic strategies. Reversing those
normal drop operands fails the order check.

Each returning edit step corresponds to consecutive cuts of that parent's
native history. Repeated opens preserve the request until the first
non-interruption. Successful inspection passes the allocated descriptor
to the version check. A failed inspection retires it and preserves the
inspection error. The checked editor borrows the descriptor. Unlink
submits the original pathname while preserving the descriptor table.
Explicit close consumes the owner once. A raw interruption becomes success
on musl and an interrupted release on GNU. Both permit a successful edit
report. Swallowing another close error or changing only the pathname
sent to unlink fails verification.

The direct producer law implies a single owner for every accepted open.
The slot carries the same open description through the editor and cleanup,
including the unlink reply. On return, a remaining owner is dropped once
without changing the primary failure. Explicit close leaves no owner.
The pinned MIR check follows both open variants through the returning
branches under both panic strategies. Inserting a drop before unlink
fails this check. Caller effects, including unused editor destruction
on edit branches, Rust drop glue, Linux slot and namespace behavior,
and pathname stability between lookup and unlink remain assumptions.
[Native output operations](../proof/native_direct_output.rs) · [Source extraction](../nix/native-commit.nix) ·
[Native direct composition](../proof/public_producer_direct.rs) · [Public source binding](../nix/public-producer.nix) · [MIR order check](../nix/tests/editor-unwind.py)

26. **Direct-output failure and cleanup.** The expected path uses the command's
    cwd for a nonempty relative name. Preflight records the original version.
    After producer success, editing requires a changed, singly linked regular
    entry and an opened handle with the same version. Lookup, open and
    validation failures leave cleanup untouched. Failure to construct the
    checked artifact after opening also preserves the path and skips the callback.
    An editor error starts a fresh lookup while the edited descriptor is alive.
    A singly linked regular entry with the opened identity authorizes one unlink.
    The public error preserves the editor error and the exact cleanup observation.
    Injected EIO from writing and EPERM from unlink both reach the caller. The
    Linux trace puts lookup and unlink before close. A close failure ends the
    protocol with its original error and leaves the edited path in place.
    Kani runs the native close adapter for every nonnegative descriptor
    number, successful or failed close, and symbolic errno in the Linux
    error range. The linked ABI model requires one close of that descriptor
    and one errno read only on failure. An interrupted close completes the
    step. Every other close error retains the original errno. Linux provides
    the release semantics. [Path construction](../src/unix_path.rs)
    [Direct-edit protocol](../src/files/direct.rs) [Public adapter](../src/files.rs)
    [Close proof](../proof/direct_close.rs) [Linux fixture](../nix/tests/producer_effects.py)

27. **Whole-artifact rewrite.** A failed editor or a decision to keep the
    original bytes stops before mutation. A borrowed slice accepts only
    same-length replacements. For an ordinary stable file, the callback sees the bytes up to the length
    obtained from its descriptor. A length change resizes the file before the positioned
    write at offset zero. A successful resize updates the logical length
    even if the write fails. The contract records the bytes that may survive
    each outcome. The generic proof also handles a shorter logical prefix.
    The public constructor takes its length from the same descriptor it reads.
    Each operation must have a [native witness](../proof/native_artifact.rs).
    The previous proof accepted three changes together in the extracted
    adapters. The snapshot reported EOF without reading, resize reported
    EIO after the flag check without attempting truncation, and write
    replaced every failure with `WriteZero`. Verus now rejects all three.
    [Rewrite driver](../src/artifact/rewrite.rs) [Backing adapters](../src/artifact.rs)

    Public range reads and the ELF magic probe also have checked native
    dispatch. Range rejection precedes allocation and file access. A valid
    owned read returns the exact interval of the borrowed image or uses the
    admitted descriptor, retaining the exact reservation and positioned-read
    result. The stack-backed probe returns false without file access below
    four bytes. Otherwise it compares exactly the first four bytes to the
    pinned `object` magic and propagates a terminal read error.
    The production bodies compose with the checked cursor, with stable
    descriptor bytes and the Rust allocation and copy contracts as premises.
    [Public adapter proof](../proof/artifact_read.rs) · [Source extraction](../nix/artifact-read.nix) · [Artifact law](./design.md#public-positioned-reads)

    [Admission and mutation](../proof/native_artifact.rs), public reads and
    the [ELF editor](../proof/elf_wire_admission.rs) share the same artifact.
    The next call sees the resulting image, descriptor and buffered mode.
    Each step extends or preserves earlier control and transfer histories.
    Reads and ELF edits preserve prior rewrite records. A rejected edit-mode
    check preserves the allocator. Verus rejects an extra pread during
    admission, discarding rewrite records during metadata loading, reserving
    on a rejected edit and restoring a stale reader after a transfer.
    This relies on the documented stable descriptor, flags and contents
    outside the artifact's own edits.

28. **Grammar and identifier helpers.** Named options use the first equals
    sign and the actual classifier response to determine consumed words,
    inline or separate operand, replacement prefix and file separator.
    The generic word splitter uses the supplied separator and quote sets
    and preserves the handler state at exhaustion or first rejection.
    The [shared call](../src/invoke.rs) consumes the receiver reborrow by
    value. The outer call uses both endpoints of the same borrow. Changing
    the quote or adding a call after the splitter returns fails verification. The GNU grammar uses
    byte 32 and bytes 9 through 13 as its unquoted separators.
    Scratch IDs apply wrapping 64-bit FNV-1a to each field followed by NUL
    and produce exactly 16 lowercase hex digits. Distinct inputs can collide.
    [Option groups](../src/response/option.rs) [Splitter](../src/quoting/words.rs)
    [Identifier](../src/scratch/stable_id.rs)

Both public Unix status conversions preserve the entire wait word. The
proof follows the extracted wrapper bodies through both pinned standard
library newtypes and the Linux `c_int` field. Formatting a cleanup report
makes one attempt with the original status or error and selects the text
for the correct cleanup observation. Rust supplies the semantics and
returning behavior of the actual formatter. Truncating the wait word and
displaying a kill failure as a wait failure each fail a Verus postcondition.
[Projection proof](../proof/report_cli.rs) · [Source binding](../nix/report-cli.nix) · [Report law](./design.md#deriving-process-completion)

The public wait-status replay follows the production default disposition,
singleton admission, mask application and raise. The pinned GNU and musl
admission code distinguishes a Linux signal from a forged or libc-reserved
number. Admission rejection leaves the mask and raise untouched. A failed
mask application after admission can still be followed by raise. Native
strace distinguishes default-ignored delivery, invalid or reserved fallback,
and default termination at unblocking versus at the subsequent raise.
The extracted GNU and musl disposition wrappers share a checked reset path.
For `SIGABRT`, both temporarily block signals, acquire the libc abort lock,
install the disposition, release the lock and request the original mask.
The source-linked raise retains the raw Linux send, its actual syscall
number, operands and signed reply. GNU calls `tgkill` with the process,
thread and selected signal. Musl calls `tkill` with the thread and signal
between its private mask changes. Substituting the all-signal mask for
the application mask in the pinned musl raise fails the raw history law.
The returning send checks errno
conversion and distinguishes failed requests from successful delivery.
Replacing the selected musl signal with zero in the extracted call fails
the operand check.
The `fatal_fallback` law applies to the retained native exit history,
including the public producer receipt. For a libc-admitted signal with
fatal default action, returning requires a negative raw reply in this
attempt. A reset failure can explain the return only with a prior
nondefault disposition, and an unblock failure only with a prior block.
That prior block can come from a failed private restore during reset.
Otherwise the self-send or musl's final mask restore must have failed.
After a returning successful musl send, pending membership equals the
final blocked bit. Neither failure during raise suffices if the signal
was already blocked and pending on entry. With exclusive
receipt and no competing cancellation, an existing blocked occurrence
reaches the disposition sample. If still fatal, it prevents a successful
unblock from returning even before a send can be tried. Omitting the
pre-change retention premise breaks the reset proof.
The universal part of `fatal_fallback` excludes every successful mask
event in the propagation suffix that would expose a pending fatal signal.
Even a failed musl self-send must account for a separate arrival before
restoration. Omitting delivery at that restore fails this clause alone.
The [public status proof](../proof/native_exit_signal.rs) also follows
the [source of the propagation driver](../nix/native-delivery.nix) to a
terminating delivery. Its `observed_status` receipt contains the history
through that mask effect or thread send and no returned byte. It preserves
the same raw reply and pending sample used by the returning law. Continuing
to raise after a fatal unblock, returning a byte after a fatal send and
ignoring a fatal final musl restore each fail verification. The
`pending_usr1` witness admits the successful unblock and excludes resumption
under the default action. The [native probe](../nix/tests/process_lifecycle.py)
distinguishes that cut from a later send.
Both [report projection](../proof/report_cli.rs) and
[producer completion](../proof/public_producer.rs) carry the original
child's wait word through delivery. The `propagated` law relates the
restored thread to its live state after intervening effects. The proof
retains an original error or records a returned byte as `Ok(Some(code))`.
A returned byte resumes the thread in its original phase. A fatal delivery
yields `Ok(None)` in the proof and ends the history with neither a byte nor
a live thread. Both caller proofs reject converting that delivery into 143.
Linux supplies actual delivery, scheduling and handler execution.
Removing the return restriction
on fatal sends fails `surviving_send`. The same delivery contract applies
at the public unblock and at each private mask effect. Musl uses the
pending set sampled at entry to its temporary block, so an intervening
arrival can matter even if the send fails.
The identity queries and live thread record must identify the caller.
The returning completion path retains the exact transition
relation from the live selected-signal state at propagation. Linux provides the
effects of the selected signal and job-control eligibility on each reached
syscall. The native check observes the extra `SIGABRT` block and restore on
both libcs. The process gate builds the same public probe against GNU and
static musl. Signal 34 terminates the GNU probe and returns 162 without a
send on musl. With only the final musl mask restore refused, the probe
observes a successful self-send, a pending SIGUSR1, both USR1 and USR2
blocked, and exit byte 138. These traces distinguish outcomes on the
pinned builds. They cannot guarantee delivery in other environments.
Arbitrary signal handlers,
concurrent disposition changes and a final TLS errno remain outside the
returning wrapper contract. [Native signal model](../proof/native_exit_signal.rs) ·
[Boundary law](./io-model.md#process-effects) · [Linux observations](../nix/tests/process_lifecycle.py)

## Remaining proof obligations

The public APIs compose verified Rust drivers with native adapters. The
supervised-process theorem connects the same fork handle, the consuming
wait's full status word, completion and a returning adapter's exit byte.
One retained child history covers targeted waits, raw signal receive
attempts and errno reads, disposition and mask changes, job-control queue
attempts, and forwarding or cleanup signals. A report
with a terminal status derives it from that history. The native fork
cut uses the same blocked set observed during the parent's setup.
The calling thread's signal state carries the post-fork mask through
supervision and job control. The restoration receipt starts with that
same post-supervision mask and records the cut between its two libc
calls, including any incidental musl unmask operation. GNU and musl `sigwaitinfo` derive
their returning results from the same ordered raw Linux attempts.
The direct-forward proof
describes the command handed to exec. Success transfers control to the vendor. A returning exec error goes through
the wrapper's reporting path. The number of verified
items counts functions and lemmas. It does not measure whole-program
coverage. [Proof root](../proof/lib.rs) [Pass-through binary](../src/bin/tool-wrapper.rs)

| Boundary | Current evidence | What a stronger claim requires |
| --- | --- | --- |
| Binary startup, Linux process and fd APIs | The CRT proof gives startup coordinates and the constructor trace. The release image check binds the exact aarch64 and relocated x86-64 capture slots and checks the concrete entry, handoff and loop operands. The checked musl source and linked operands derive the ordinary frame from the environment, auxiliary vector, built-in TLS geometry, ordered thread effects and preceding initializers. Both static entry theorems retain the libc setup state from the original stack. A negative x86-64 FS reply ends the prefix there. Ignoring that failure, reading the UID for the page size or writing the unadjusted aarch64 thread pointer fails verification. The shared builder and pinned command materialization give the adjacent vendor path, null-terminated argument array and captured hooks. The native exec-tail proof checks ordered dispatch, first error, partial hook effects and transfer operands on the same descriptor table. The fixture exercises all 16 startup states and same-PID byte-preserving transfer. [CRT proof](../proof/musl_startup.rs) · [Libc setup](../proof/musl_libc_setup.rs) · [Rust startup](../proof/rust_startup.rs) · [Environment](../proof/rust_environment.rs) · [Linked image](../nix/tests/linked-startup.rs) · [Command representation](../proof/command_runtime.rs) · [Exec tail](../proof/exec_runtime.rs) · [Native fixture](../nix/tests/startup_hooks.py) | For the packaged ordinary entry, load-time mapping, pinned CRT primitive effects, valid process storage and cleanup progress remain premises. Linux supplies the main task identity, writable stack words and the registration effect for each raw reply. AArch64 masks the original pairs after setting the thread pointer and before registration. Stopping early, reordering the walk or trapping on a negative registration result fails the [startup proof](../proof/musl_libc_setup.rs). The thread primitives preserve the process and descriptor projection. The setup receipt ends before later uses of the stored ID. General caller-supplied settings in supervised commands need their own scope. The linked-image check is specific to each released artifact. The proofs assume the Linux loader, LP64 ABI, compiler conformance outside the checked instructions, separate stack and TLS storage, live C strings, and the kernel's image replacement and signal behavior. [Startup law](./io-model.md#process-effects) · [Lifecycle boundary](#lifecycle-proof-boundary) |
| Output and filesystem effects | The producer, direct-edit, rewrite, publication and scratch drivers check ordering, permitted mutations and error priority. Linux fixtures rebind entries, use real locks and induce file errors. | The producer now composes with the file protocols and the public Linux trace checks the resulting operands. The kernel implementation of each operation and identity stability between lookups and removal or rename remain assumptions. [I/O model](./io-model.md) [Adapters](../src/process.rs) |
| Structured files | The public ELF editor uses one verified planner and payload driver for positioned file I/O and checked slice windows. The public thin-archive visitor composes the chronological caller reads, captured magic, retained regions, pinned parser and first-occurrence callback order. | ELF file composition assumes stable descriptor bytes and status flags, live allocations and typed reborrows, and the specified Linux syscall effects. The memory path checks the pinned Rust range index and assumes the live-slice cast, in-allocation byte offset, and initialized raw reborrow. Thin-archive search relies on valid native byte loads and instructions, truthful stable CPU and OS reporting, and same-cell atomic provenance. GNU, BSD and COFF dispatch and common-member lookup are checked on pinned source. [Wire admission](../proof/elf_wire_admission.rs) · [ELF planner](../src/artifact/elf.rs) · [Thin archive](../proof/archive_thin_api.rs) |
| Response files and adapters | The source-linked GNU adapter derives prepared words from the actual bytes returned by each regular-file read. Successful decode yields the pinned C-locale tokens and preparation leaves them unchanged. Successful staging writes an image that decodes to the completed child words in order. The recursive result follows the observed occurrence history, including contextual filesystem errors, absent replacements, and callback stops. GNU ar and Clang exercise supported replay examples, including file-relative config paths. | Verus derives chronological alignment and proves the callback word prefix on error or stop and exact equality on completion for a defined matching C-locale expansion. For both resolution modes the [path law](../src/response/paths.rs) derives the requested spelling of each reached read, including failures, from the actual parent and field. The comparison assumes GNU classification for reached groups, fields and words, and matching bytes for successful loads at their exact occurrences. The vendor can preserve an unreadable include as a literal. Skipping a reached child and reversing the reference expansion order both fail verification. Successful rewrite stages every child subtree with a callback replacement and gives the field encoder that stage’s exact procfs spelling. The retained owner’s bytes decode to the edited child argv under the pinned C lexer. Replaying the actual completed rewrite through unchanged bytes and retained staged images yields the accepted replacements and preserved words in callback order. The concrete GNU session proves that its reached groups, words, fields and decoded reads satisfy the replay profile. Successful rewrites also establish that every replacement passed native validation. The installed-child proof joins captured owners, the exec-ready descriptor table, the installed argv and successful procfs read observations. It derives the expansion over those reads from the same chronological registrations. The regular loader preserves the opened slot through stat, read and close. The join assumes unchanged includes reopen observed bytes, later hooks preserve staged slots, and procfs reopens the same stable file object. The zero-side fork projection connects the inherited descriptor table to the actual child adapter and its installed-table projection. Returning the original field, reading the old image, skipping replacement validation or interpreting a staged path as a neighboring live slot fails verification. The same walk records the replies to custom classification, preparation, validation and encoding. The typed result distinguishes load phases and the first refused word position. Its [diagnostic](../proof/response_diagnostic.rs) delegates to an original I/O cause only after a successful filename prefix. Caller effects may change unrelated descriptor slots. The syntax and resolution contracts determine the meaning of the replies. Independent agreement with a vendor requires a separate grammar proof. [Native and GNU refinement](../proof/response_walker.rs) · [Chronological law](../src/response/chronology.rs) · [Expansion theorem](../proof/gnu_expansion.rs) · [Syntax interface](../src/response.rs) · [Native Clang comparison](../nix/tests/clang_config.py) |
| Adjacent installation | The maintained checker derives the control graph from the shipping shell source and checks every prefix in the finite quotient of path identities, command acknowledgements, actual namespace effects and sync facts. The pinned Coreutils `ln` projection checks exact source, destination, flags and the returning status. Its `sync` companion verifies the open fallback, descriptor flag change, fsync and close. Discarding a late close error fails CBMC. Linux checks the two names share an inode during a committed reservation and checks private unlink before directory sync. Enabling forced replacement fails CBMC, and allowing a claim to consume a competing binding fails the protocol law. The private alias release requires one successful libc unlink. After metadata and overwrite admission, the pinned GNU exchange path makes one ordered Linux `RENAME_EXCHANGE` request and returns success exactly on its acknowledgment. Reversing the operands, accepting unsupported exchange or ignoring an unlink error fails CBMC. Patched Bash checks the ordered stat, effective-access and no-follow probes against arbitrary returned observations. Two hidden lookup errors leave occupancy unknown. GNU `rm -f` consumes the one root entry, checks `EROFS` and preserves read/close failures. Bash projects every cleanup report to the installation failure. Swapping lstat with stat or ignoring the FTS close error fails CBMC. GNU staging checks exclusive open, every collision retry class, pathname output and private cleanup. Bash rejects a partial success report before copy. Staging checks the clone or mover’s report, both closes and chmod. A returning GNU install can acknowledge the wrong bytes after a sparse seek error. The hook compares the actual private entry before sync. Verus checks the pinned GNU cmp decisions against equality of arbitrary stable file contents, including short reads, first mismatch, length, metadata shortcuts and close error. The native fixture reproduces a successful empty copy, same-length damage and helper read/close trouble. [Comparison proof](../proof/installer_compare.rs) · [Pinned comparison decisions](../nix/tests/installer-compare.py). Changing the eight-character guard, dropping exclusive open or ignoring source close fails CBMC. [Staging](../nix/tests/installer-stage.sh) · [Preflight](../nix/tests/installer-admission.sh) · [Cleanup](../nix/tests/installer-cleanup.sh) · [Release and exchange](../nix/tests/installer-exchange.sh) · [Linux unlink](../proof/native_unlink.rs) · [Coreutils link](../nix/tests/installer-link.sh) · [Coreutils sync](../nix/tests/installer-sync.sh) · [Source proof](../nix/tests/installer-proof.py) · [Native fixture](../nix/tests/install-adjacent-wrapper.sh) | The checked protocol assumes Bash tokenization and quoted-variable expansion, ordinary nonempty preflight paths, normal function-return transfer, utility option decoding/finalization, single-root FTS path attribution, allocation/pipe prefix and quote/dequote contracts, stable regular-file bindings/contents shorter than INT64_MAX, honest file identity/length, Linux read/seek and initialized aligned buffer and memory-comparison contracts, Coreutils move admission and the other stated utility contracts, atomic Linux exchange, stable bindings in the build directory, and storage honoring successful syncs. Recovery after a machine failure before final sync is filesystem-specific. [Installation law](./design.md#adjacent-installation) |

### Boundary investigation, December 2026

The following experiments describe their original revisions. The
[status table](#work-status-and-next-steps) tracks later refinements.
The current checks report results for the source and architecture built.

- **Process progress.** After setup, the wake proof covers the interval
  from a nonterminal poll through the target's exit notification. Fair
  scheduling, eventual child termination and resumption after a stop remain
  necessary for progress. A Linux regression exercises an earlier interval:
  even a launch rejected before fork can clear a pending sibling notification.
  Another child exiting during supervision remained waitable under each of two
  inherited automatic-reaping policies. The application must own sibling
  reaping as well as signal consumption. Tujob's pipe reader runs in a
  separate process. After the supervised child exits it drains immediately
  available output. A descendant that keeps writing can prolong that drain.
  [Signal model](./io-model.md#process-effects) · [Public native probe](../nix/tests/contracts.rs)
  · [Tujob pipe reader](https://github.com/ConnorBaker/nix-tujob/blob/b0a898b7b3ed9311379e12ad2ec3193140ee0dee/rust/tujob/src/lib.rs#L132-L179)
  Parent-only fault injection exercises independent disposition and mask
  failures and verifies that a callback cannot run after either failure.
  Both errors and the primary outcome remain available in the detailed
  report. Job control separately preserves a failed stop disposition and
  any earlier suspension error. `RunReport::restoration_error` covers the
  original mask, SIGCHLD disposition and job-control dispositions.
  [Restoration fixture](../nix/tests/process_lifecycle.py) · [Result projection](../src/process/launch.rs)
- **Filesystem publication.** The initial lookup chooses create-only or
  last-rename-wins semantics. Two live publishers distinguish them. An
  open parent descriptor fixes the directory. An existing name can still
  change before rename. Direct edit keeps the edited descriptor alive during
  cleanup. Its lookup-to-unlink interval still requires a stable name. Neither
  consumer enables staged publication. CUDA uses direct
  output editing and requires a stable output binding. A private FUSE
  writeback failure also showed exactly when a new descriptor can miss a
  producer's earlier `EIO`. The storage guarantee depends on producer error
  reporting, a durably linked parent, and the filesystem honoring both syncs.
  Six ext4 guest crashes recovered the old file in all three trials cut
  before directory sync and the new file in all three cut afterward.
  [Publication experiments and assumptions](./io-model.md#publication)
  · [CUDA nvlink adapter](https://github.com/ConnorBaker/nixpkgs/blob/f51336f73168be4d67da7b7d0ad8f49fd3a8a6f9/pkgs/development/cuda-modules/wrapper/rust/src/adapters/nvlink.rs)
- **ELF editing.** Verus proves that every callback receives the original bytes
  at its selected offset, even when a later I/O operation fails. Removing the
  disjointness premise admits a one-byte overlap where a later callback
  sees the earlier edit. Selection and callback input are
  relative to the original image. Editing the name table itself can change
  what a second call selects or make it reject the file. The file-backed
  admission theorem follows the pinned reader's observations of the initial
  descriptor image and the supplied version policy. Success locates the
  admitted tables in that image. A returning metadata error reaches the
  caller unchanged, before any payload callback or write. The theorem
  assumes stable descriptor bytes and flags, valid typed reborrows, and
  the specified returning allocation and Linux syscall effects. Kani
  checks the pinned reader's direct and extended numbering
  across all wire field values and logical file offsets. The name lookup
  delegates its exact window to a verified first-NUL reader. The verified
  editor operates on the resulting decoded observations.
  [Admission theorem](../proof/elf_wire_admission.rs) · [ELF checks](../proof/object_elf.rs)
  · [Callback proof](../proof/elf_callbacks.rs)
  · [Editor contract](../src/artifact/sections.rs)

  The pinned reader checks the ELF identification version. The editor accepts
  the current object-file version and lets callers recognize compatible nonzero
  versions using the decoded machine, object type and ABI fields. A declined
  version yields `Unsupported` before section callbacks or writes. Version zero
  is malformed. Every admitted version follows the same table decoding, bounds
  and disjointness checks. The caller supplies the assumption that its alternate
  format gives the decoded section coordinates and names their usual meanings.
  [Generic ELF header](https://gabi.xinuos.com/elf/02-eheader.html)
  · [Header admission](../src/artifact/object_elf.rs)
- **Thin archives.** Eleven native fixtures exercised an ordinary member
  between two valid members. For example, an indexed name decoding to
  `/SYM64/` made `object` classify the member as non-thin. An interior
  offset could yield a reader candidate that the wrapper rejected. In both
  cases the public visitor observed only the preceding member and returned
  `InvalidData`. Tujob routes that failure to its stock compiler path. A
  wire-to-delivery theorem now covers the dependency’s name decoding over
  arbitrary lengths, conditional on first-occurrence search semantics. The
  production path validator checks the origin of every delivered name.
  Correct wire bytes can still name the wrong dependency for a particular
  linker. GNU ar 2.42 and 2.46 created a thin archive from the literal
  filename `a\b.o` and recorded that spelling. With a distinct `a/b.o`
  present, both versions of GNU ld linked the symbol from `a/b.o`.
  LLVM's ar and lld used the literal backslash-named object. On the same
  archive tujob's scan settled successfully and its shipping list included
  the literal path alone. Substituting each legal byte between `x` and
  `y.o` in a Linux filename produced agreement on 252 of 254 cases in
  each GNU version. Besides backslash, LF could truncate BFD's filename.
  The wrapper already rejected that case. A GNU nested thin reference also selected the
  slash-named containing archive in BFD. The published GCC planner currently
  falls back for link steps. Tujob now declines archive dependency collection
  before resolving any member when a member name or containing-archive name
  contains a backslash. This lets the stock linker choose its own path.
  [Tujob fix and regressions](https://github.com/ConnorBaker/nix-tujob/commit/7c88530fe2eca73d1212ec45abf0c258552072d8)
  [Candidate adapter](../src/archive.rs) · [Name validation](../src/archive/index.rs)
  · [Tujob archive scan](https://github.com/ConnorBaker/nix-tujob/blob/b0a898b7b3ed9311379e12ad2ec3193140ee0dee/rust/core/src/entries.rs)
- **CUDA response files.** At `f51336f7`, the CUDA adapter and vendor
  disagreed on an accepted output operand. To reproduce in a fresh directory, write
  `b'-ghls lcs-abs -o A\\  \n'` to `r` (Python bytes literal, one backslash
  followed by two spaces), then run `nvlink -optf r`. On aarch64 with CUDA
  13.5.37, vendor nvlink exited zero and wrote 9,072 bytes to `A`. The
  installed wrapper ran the vendor, looked for `A ` and returned status 1,
  leaving `A` behind. Native aarch64 and x86_64 tests of the exact published
  CUDA 13.5.37 packages repeated the comparison with a relocatable object.
  Both produced a 3,112-byte file named `41` in hex, with vendor status 0
  and wrapper status 1. With the output operand quoted as `"A "`, both
  returned 0 and produced the filename `41 20`. Trimming the decoded word
  would lose that distinction. A separate aarch64 ptxas 13.4.92 probe
  decoded operand bytes `41 5c 5c 5c 22 42` as `41 5c 22 42`, where the
  adapter produced `41 5c 42`. Rewriting a PTX input also exposed an
  encoder error. The wrapper could exit zero but append a literal quote to
  an output filename ending in a backslash.

  The published CUDA fix trims edge blanks before stripping quote bytes and
  emits terminal backslashes outside the quoted prefix. Twelve packaged
  checks passed on each of aarch64 and x86_64 for CUDA 13.5.37. Both affected
  package checks also passed on each architecture for CUDA 13.4.92.
  The vendor fixtures inspect normalized ELF notes or remapped PTX debug
  paths at the exact expected filename. A native audit compared 26,432
  accepted spellings against ptxas 13.5.37 and round-tripped all 16,452,344
  encoder-admitted words of length zero through three through the Rust
  implementation. A separate two-byte Kani experiment stopped during model
  conversion at three minutes and supplies no proof of the CUDA grammar.
  The comma-separated `--options-file` operand has another grammar. The vendor can trim each
  element and accept a comma protected by literal quote bytes in argv.
  The old walker split each operand on one separator. The new walker opens
  one decoded filename at a time and edits only its original field span.
  This preserves padding, empty fields and the spelling of other includes.
  It also lets a missing first file take precedence over a later unmatched
  quote, as in nvlink. A native comparison matched 3,169 in-domain spellings
  against nvlink 13.5.37. Packaged tests compare entire nvlink outputs and
  ptxas debug paths on CUDA 13.5.37 for both architectures and 12.6.85 on
  x86_64. The regular-file guard rejects a directory that nvlink 13.5.37
  treated as an empty options file on the tested host.
  [Published fix](https://github.com/ConnorBaker/nixpkgs/commit/8581a34c6c86482519153941e73c930b3f801f9a)
  · [CUDA adapter semantics](https://github.com/ConnorBaker/nixpkgs/blob/8581a34c6c86482519153941e73c930b3f801f9a/pkgs/development/cuda-modules/wrapper/README.adapters.md)
- **Tujob response files.** The published scanner calls the library's GNU
  decoder, but owns the traversal stack, byte budget, cache and stock-command
  fallback. It preserves missing includes as literal arguments. The token
  theorem applies to the shared decoder. The library's recursive traversal
  theorem does not cover that separate stack or its cache of reads and
  failures. In a controlled run of `gcc -c s.c @r @r`, replacing
  `-march=native` with the equally long `-fplugin=oops` in the same inode
  between argument scanning and GCC's dry run changed the fresh scan's
  stock reason to `plugin`. The cached scan reported `native`. A cached
  missing include also stayed missing after creation. The Rust launcher
  discards the scan result before stock execution. The standalone Python
  implementation can prepare a reusable response step. In a controlled
  run GCC's dry run and actual preprocessing saw the changed value after
  the scanner recorded the original value, even with identical inode,
  size and modification time. Reuse requires one immutable name-resolution
  view and a content hash of the same owned bytes used for replay.
  [Snapshot evidence and design](https://github.com/ConnorBaker/nix-tujob/blob/072c5a9598eef084584866d266aace43bc95856e/docs/design/rust-port.md?plain=1#L191-L214)
  · [Tujob launcher](https://github.com/ConnorBaker/nix-tujob/blob/b0a898b7b3ed9311379e12ad2ec3193140ee0dee/rust/tujob/src/lib.rs#L613-L639)
  · [Tujob traversal](https://github.com/ConnorBaker/nix-tujob/blob/b0a898b7b3ed9311379e12ad2ec3193140ee0dee/rust/tools/src/shared.rs#L22-L55)
  · [Read cache](https://github.com/ConnorBaker/nix-tujob/blob/b0a898b7b3ed9311379e12ad2ec3193140ee0dee/rust/core/src/scan.rs#L421-L452)

### Which code owns each dependency boundary?

| Component | What executes and what the proof can establish |
| --- | --- |
| ELF section editing and `object` | The production editor uses the pinned `object` ELF reader for typed headers, section names and file ranges. Verus checks pinned identification and table logic against the byte-coordinate law and verifies the wrapper’s validation and writes over decoded observations. Kani exercises the actual reader on the documented symbolic families. [Object adapter](../src/artifact/object_elf.rs) [Edit policy](../src/artifact/elf.rs) [Dependency harnesses](../proof/object_elf.rs) |
| GNU archives and `object` | The library still calls `ArchiveFile::parse` and `member` for ordinary thin names. Verus checks that the snapshot serves the right file bytes and that every returned name matches its declared location. A source-extracted Verus proof now identifies the format, selected table and ordinary-member range from common-archive probe observations. It verifies the four-header budget and offset lookups, including the pinned stored/external decision and physical cursor calculation. The wire-name proof covers arbitrary table lengths using first-occurrence semantics. The generic vector and 64-bit little-endian portable one- and two-needle traversals are verified for arbitrary lengths under their load models. The aarch64 and x86_64 wrappers satisfy the same first-match law. The SIMD leaves rely on per-instruction contracts, and the x86_64 dispatch cache relies on atomic load provenance and typed function-pointer round trips. [Admission proof](../proof/archive_admission.rs) Inspecting a containing-archive dependency uses the local GNU nested-name decoder. [Production adapter](../src/archive.rs) [Name validation](../src/archive/index.rs) |
| Rust standard library | Verus uses library contracts, for example that sorting produces an ordered permutation. Kani can run specific Rust implementations on symbolic inputs: the original wait harness compares every raw wait word to Unix `ExitStatus`, and the command-hook harness executes real `Arc` drops with two owners. This leaves allocation failure, Rust's process-launch implementation and kernel effects as separate obligations. [Sort contract](../src/artifact/elf.rs) [Kani harnesses](../proof/kani.rs) |
| `libc`, `rustix` and Linux | Kani checks the native receipt through a linked C ABI model, including the watched mask, preservation of errno on failure and the origin of a received signal. It also checks the native setup, restoration and exit-status adapters, named-signal conversion and interrupted retries. Verus checks the pinned raw signal receive, shared classification and supervision policy. Signal delivery, reaping, fork isolation and descriptor lifetime across exec depend on the kernel. The signal and process fixtures observe these effects on Linux. [Linux model](./io-model.md#process-effects) [Process fixtures](../nix/tests/process_lifecycle.py) |
| `tempfile` and the filesystem | The constructor proves that the staging directory basename differs from the destination for every generated suffix. It follows destination preflight, the requested parent and mode, the original staged basename and the returned owner. `Builder::tempdir_in` creates the private directory. Returning publication closes that `TempDir` explicitly and reports the result. Implicit destruction attempts cleanup without a result. The publication proof checks opened-file identity, both syncs, both entry checks, rename mode, and the identity of the destination parent handle. Creation, filesystem namespace changes, and the effects of recursive removal need filesystem contracts. [Staging adapter](../src/output.rs) [Publication protocol](../src/output/publication.rs) |

The ELF name boundary illustrates the tool split. The `object` accessor's
byte-window request is a compact machine-level claim Kani can check on the
real dependency. First-delimiter selection is an arbitrary-length sequence
property Verus can prove on the shared byte reader. Kani's pointer harness
allows every in-bounds length at that seam, a superset of the verified
reader's results. This keeps each proof about its actual component and
avoids simulating the dependency's optimized string search in the wrapper.
[Pinned StringTable API](https://docs.rs/object/0.41.0/object/read/struct.StringTable.html) · [Kani stubbing rules](https://model-checking.github.io/kani/reference/experimental/stubbing.html)

### Regression checks on the specifications

A retired local ELF decoder once verified even when it rejected every
request for `.text`. Production now delegates decoding to `object`.
The editor's tests exercise successful edits as well as rejection before a
callback. For GNU thin archives, a concrete two-header Verus witness checks
that successful reads, allocations and the specified parser observations
require both callbacks in order. Verus rejected recording a header at its
payload offset or querying a member at the name-table offset. Kani rejected
returning the first of two equal names for a reference to the second.
[Two-header witness](../proof/thin_archive.rs)
[Borrowed-address assertions](../src/archive/object_cases.rs)

The current edit policy and callback proofs reject mutations that
change the requested name, invert the compression check, skip edit isolation,
or swap a section offset and length. Other deliberate mutations tested include sorting regions with the
wrong key, dropping a unique archive member, skipping a callback, losing
a command argument or staged owner, skipping scratch cleanup, reversing
publication rename operands, and unlinking a rebound output after an editor
fails. The native tests exercise the real bindings independently.
[ELF edit policy](../src/artifact/elf.rs) [Thin-path contract](../src/archive/thin.rs)
[Direct-output contract](../src/files/direct.rs) [Command contract](../src/process/command_words.rs)

In the earlier ELF draft the native adapter returned a finished layout.
Reversing its rows passed verification and failed the public empty-name
test. The current adapter returns the typed row slice and row observations.
The verified traversal derives its selection from the original slice order.
Metadata and name checks precede edit planning and the first callback.
[Reader](../src/artifact/object_elf.rs) [Traversal](../src/artifact/elf.rs)

The earlier draft also verified after a payload write error was replaced
with a malformed-file diagnostic. With the shared positioned-write contract,
substituting that diagnostic for either a payload read or write error fails
verification. Removing the condition that protects bytes outside a write
fails both the ELF disjoint-edit theorem and the archive metadata proof.
Payload-read counts remain outside the public guarantee.
[ELF edit](../src/artifact/sections.rs) [Positioned write](../src/file_bytes.rs)

Changing the archive member-end check from `<=` to `<` in a temporary
copy made the widened-arithmetic harness fail. A header at offset 8 with
zero stored bytes ends at offset 68 and must fit a 68-byte file. On this
harness Kani 0.68.0's experimental `--concrete-playback=print` produced
an empty input vector despite the five symbolic inputs. Use the failing
assertion and a native regression when a printed test lacks its inputs.
[Member-end harness](../proof/kani.rs)
[Kani concrete playback](https://model-checking.github.io/kani/reference/experimental/concrete-playback.html)

### Assumptions an application must supply

- Linux and the Rust runtime supply fork isolation, exec, signal delivery,
  PID reservation, open-file-description identity and hook execution.
  The process proof requires exclusive reaping and consumption of blocked
  `SIGCHLD`. Kani models the descriptor owners sequentially. [Process boundary](#lifecycle-proof-boundary)
  [Descriptor model](./io-model.md#file-descriptors-and-ownership)
- File-image proofs require truthful positioned reads, a stable backing file
  and append mode disabled for positioned writes. Path checks and a later
  unlink or rename are separate operations. The filesystem contracts specify
  where callers must keep directory bindings stable. Metadata equality is
  the direct editor's change detector. It cannot establish which process
  wrote a file. Publication syncs the staged file before rename and the
  destination directory after rename. Durability requires a filesystem and
  storage that honor both syncs. Returning calls report their staging removal
  attempt. Implicit destruction provides best-effort cleanup. [Artifact model](./io-model.md#artifact-source-offsets)
  [Publication model](./io-model.md#publication)
- Arbitrary callbacks can fail, panic, mutate other state or never return.
  Custom response grammars must agree with the vendor, and relative
  spellings must resolve as assumed in the vendor's cwd or include
  directory. The response byte budget counts inspected file bytes. Overall
  memory, stack use, descriptor use and wall time have no library-wide
  bound. A stronger resource or unwind guarantee would need its own
  specification. [Syntax and limits](../src/response.rs)
