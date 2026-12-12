# Which I/O observations does the wrapper need?

A child can stop, resume and ultimately exit zero. A shell still needs to observe the stop. Likewise, a failed write can leave different bytes on disk even when it returns the same errno. These are reasons to specify a sequence of effects. The sequence belongs in ghost state only where a smaller state cannot establish the same property. The public API contract and the environmental assumptions are documented separately. [Public semantics](./wrappers.md#invocation-semantics) · [I/O assumptions](./io-model.md) · [Property index](./verification.md)

For this audit we compared executions that agree on a proposed summary. Can the same next operation distinguish the two, or did one already violate the public contract? For a proposed simplification we used a comparison proof or an independent property of the old behavior. For an apparent gap we deliberately changed the implementation and checked whether the verifier distinguished it. The examples below identify the checks actually run. A mutation surviving a proof identifies a limitation of that proof. It does not establish that the shipped implementation had the mutation. [Abadi and Lamport on refinement](https://lamport.azurewebsites.net/pubs/abadi-existence.pdf) · [Abstract I/O Specification](https://arxiv.org/abs/1901.10541)

## Process and descriptor lifetime

**Can the parent silently ignore a matching stop?** One earlier
contract allowed a live poll, a kernel `SIGTSTP` receipt in a shared
group, a matching stopped status, another receipt and a normal exit.
It justified every suspension that occurred. This example had none.
[Job control](../proof/job.rs) now decides from the raw prefix whether
an attempt is required. [The caller](../proof/primary.rs) also rejects
inserting two ordinary live polls with no intervening receipt or retry.

**Which failures defeat the primary wait?** After spawn, suppressing
an output pipe or a disposition error breaks the [exit criterion](../proof/primary.rs).
So does counting an interrupted poll, a failed forward or musl's
internal unmask as fatal. A match requires attempting the stop even
when Linux will reject that attempt.

**Does the callback really supply its result?** A caller requiring an
arbitrary specific error could not recover it from the earlier completion
contract. [The new adapter](../proof/native_completion.rs) calls the
closure and observes its effects separately. That caller proof now passes.
Substituting success or skipping the call fails. A second use of the
consumed closure fails Rust ownership checking.

**Could another wait have consumed the child?** An earlier return
contract admitted inserting an arbitrary observation before the final
terminal poll, even an earlier successful reap. The [caller proof](../proof/primary.rs)
now excludes that history across ordinary supervision and recovery.
Changing the admitted PID, flags or reported word also fails. The
[one-shot probe](../src/process/reap.rs) retains Linux’s raw PID and
status initialization facts even on its nonterminal path.

**Can a cleanup zero run the callback?** A child can exit successfully
between a failed receive and the recovery probe. The [producer proof](../proof/public_producer.rs)
uses the actual poll flags to distinguish this zero from a primary zero.
Treating either zero as permission to invoke the callback, losing its
error or ignoring a failed restoration breaks the proof.

**Could a failed receive disappear?** A receipt that caused no send
also needs an explanation. [The receiver](../proof/native_delivery.rs)
accounts for the request, the negative raw reply and either its retry
or the errno read on this thread. Swapping the selected libc, changing
the set on retry, returning a musl interruption, absorbing a GNU
interruption internally or attaching the error to recovery fails.

**Which observation authorized this send?** A successful report once
allowed inserting an arbitrary send immediately before an otherwise
valid terminal wait. The loop already checked forwarding locally.
The [return law](../proof/routing.rs) now rejects that history. Its
[Linux projection](../proof/native_delivery.rs) includes every retry and
the signal selected by the final request. Removing the send, ignoring
kernel `SIGCONT`, forwarding every user `SIGCONT` or omitting the repoll
fails. Replacing the stop queue’s self-send with a child poll, synchronous
receipt or child send also fails. The direct-child cleanup attempt is
identified by its own nonterminal probe.

**Setup must meet restoration at the child's actual history.** Emptying
the sampled pending sets, replacing errno by 5 and dropping the history
across fork once passed. [The mask and action proofs](../proof/native_signals.rs)
now use each raw sample. The [parent](../proof/native_parent.rs) retains
the setup prefix through rejection or supervision. The same controls fail,
as do dropping the supervised suffix and moving the restoration boundary.

**The startup category needs a witness.** A runtime error labeled as a stack
failure regardless of the failed operation once passed. The [last runtime
check](../proof/rust_startup.rs) distinguishes poll, descriptor repair,
signal and stack failures. The [packaged entry](../proof/exec_runtime.rs)
also rejects skipping the observed self lookup or repeating the default
SIGPIPE request.

**A constructor error can change the installed streams.** A conditional
restoration claim once left the vendor's inputs unspecified after a
terminal query error. The [entry law](../proof/exec_runtime.rs) now uses
the individual replies. Always preserving an inherited descriptor or
ignored SIGPIPE, and substituting stdin for another slot, fail verification.

**A fresh descriptor depends on the current table.** With 0 through 2
busy, starting both a stage and a read from the same original table once
permitted each to allocate 3. The [session](../proof/response_walker.rs)
now lends its current table to the [reader](../proof/response_open.rs).
Using a disconnected reader, losing its final state or relaxing the fresh
slot or release requirement fails verification. This covers the walk up to
the point where the caller keeps or drops its owners.

**An admissible error can still be the wrong report.** With a missed
rebase and a change in a frame, a conditional client proof could replace
a failed load with a deferred path error while preserving the entire earlier
history. This exposed a weakness in the contract. The [session](../proof/response_walker.rs)
now requires the actual failed action's cause. The substitution fails.
The [walk](../src/response/replay.rs) requires the changed frame to finish
before a missed rebase matters. Refusal of a new staged path is immediate.

**A callback can change the next available descriptor.** The grammar
observation must follow its own reply. Moving the image observation before
the encoder used to pass. The [adapter](../proof/response_walker.rs) now
requires the actual image or refusal and the number of checks. Sampling
early, always reporting the whole list and assuming an unchanged table
fail. [Kani](../proof/response_storage.rs) also detected an extra call
on equal empty words by comparing addresses. The [unbounded proof](../proof/response_position.rs)
distinguishes occurrences by the suffix of the slice iterator.

**An initial witness can describe the wrong call.** The former GNU
postcondition allowed a caller to pass a different editor or a zero
budget and substitute just the promised field in its initial witness.
Both variants passed. The [native history](../proof/response_walker.rs)
now begins with the supplied values. Each step consumes the preceding
editor, owner collection, budget and actor. A custom classifier can
run a tool. The next step uses the table observed on its return while
keeping private registrations intact. A missing release, stale end state or missing
editor destruction fails. Changing [the actual drop](../src/response.rs)
to forget the collection also fails the [source check](../nix/response-walker.nix).

**Capturing a borrow changes the order of destruction.** On a later
error, `rewrite` once discarded an earlier replacement's files before
destroying the supplied editor. A [weak reference in the editor](../src/response/tests.rs)
observed the missing owner. The lifting closures now take ownership.
The [compiler output check](../nix/tests/editor-unwind.py) follows their
captures, the move of the retained vector and the two field drops on
return. The [scope law](../proof/response_walker.rs) keeps the table
between syntax and editor destruction as well as the final table.

**A returned value can conceal a changed receiver.** With a direct
`FnMut` call the pinned verifier accepted an assertion that the receiver
never changed, even for a stateful callback. Each [invocation](../src/invoke.rs)
now consumes one reborrow through `FnOnce`. The response and quoting
proofs reject substituting the incoming receiver for its final state.
The [MIR check](../nix/tests/editor-unwind.py) also detects direct
`call_mut` calls in the library. This check depends on the pinned compiler.

**The caller must keep the observed end of cleanup.** An existential
statement about possible counts could always invent a sibling for every
file. The [session](../src/response/replay.rs) now binds its postcondition
to the actual pre-disposal walk, the table after the editor destructor,
the decrement results and the final table. Substituting an empty batch,
discarding the counts or moving the observation past the releases fails
the [adapter proof](../proof/response_walker.rs). Dropping the wrong
occurrence or closing twice fails [ordered release](../proof/command_drop.rs).

**Equal tables can hide different releases.** An earlier receipt allowed
the same table and a vector of twos to stand for any collection. The
[atomic samples](../proof/command_drop.rs) now distinguish skipping a
decrement and substituting three for two, even without a close.

**The selected group can hide a different query.** An adapter that
shortened lookahead, changed the source, invoked the classifier twice or
lost its error passed the earlier projection. The [single classifier
call](../proof/response_walker.rs) now fixes all four. The [frame
law](../src/response/replay.rs) supplies the unedited suffix. The
[encoder](../src/files/staged.rs) likewise needs full acceptance before
it is callable. A duplicate predicate call with the same answer remains
invisible to a pure predicate contract.

**One local owner does not determine the atomic prior.** The [registration
proof](../proof/response_walker.rs) counts retained occurrences for the
actual staged slot. A hidden clone outside the vector survived this check
in a disposable copy. The [reviewed move check](../nix/native-arc.nix)
rejects that edit. A prior of one gives a close attempt even if close
reports an error. A larger prior leaves the same binding live.

**A valid launcher cannot lose its name.** An unconstrained path
decomposition used to admit a proof rejecting `/bin/tool`. A shared
[Unix component law](../proof/path_coordinates.rs) now ties the answer
to the bytes. Rejecting that operand, using the executable as its own
directory, losing a leading dot or returning a different diagnostic label
fails the [entry refinement](../proof/library_entry.rs). The [static proof](../proof/startup_path.rs)
also rejects a vendor prefix with the parent omitted.

**The callback route constrains the walk.** The [GNU proof](../proof/response_walker.rs)
rejects a visitor that skips the supplied callback, proposes a
replacement, invents a break or ignores a requested stop. A visit
cannot justify even a failed staging request.

**Descriptor numbers can recur.** Adding an unreported status read at
[scratch admission](../proof/scratch_acquire.rs) or [release](../proof/scratch_lease.rs)
once passed. The exact per-operation observations now reject both changes.
Discarding earlier checks at retry or losing the successful descriptor
sample at lookup fails the downstream proof.

**Wait attempts have distinct positions.** Two waits on the same PID
can report an interruption followed by the terminal word. Giving both
the same instant used to preserve the earlier completion and reaping
predicates. The [interval law](../proof/native_wait.rs) rejects that pair.
Allowing the first wait to sample at its return boundary, resetting
the admission clock, or losing the entry bound of the cleanup probe
fails [the child invariant](../proof/native_child.rs).

**A waitable sample ends signal service.** A child can already be
waitable with no notification pending. A primary interruption, an I/O
error and one interrupted probe still satisfy the [caller law](../proof/primary.rs).
Permitting a live poll at waitability breaks it. Allowing a retry rank
to stay unchanged breaks the [finite interruption proof](../proof/native_wait.rs)
and both adapter loops.

**The editor decides its own reply.** An abstract editor could contain
a closure that always returned a particular error, ignore it and report
success. The [actual closure projection](../nix/public-values.nix) and
[callback contract](../proof/public_producer_direct.rs) now rule out both
success and close failure for that caller. Skipping the callback,
substituting size zero or replacing its error fails. So does treating a
failed file sync as an editor error or erasing a successful edit on
cleanup failure in the [publication report](../proof/public_publication.rs).

**Waitability is checked at the consuming sample.** Moving waitability
past a positive sample but before return, or moving a failed cleanup sample
to the return position, used to pass. Both now fail. So do reporting
a stale wait, resetting the schedule at release and attributing a failed
suspension to the wrong request. [Wait](../proof/native_wait.rs) ·
[Supervision](../src/process/supervision.rs) · [Release](../proof/native_parent.rs)

**Observation time matters.** Caching stderr before the user callback
once passed. The [returning library proof](../proof/library_entry.rs)
rejects that change and a second acquisition. The callback can close
or replace fd 2. For the [static executable](../proof/exec_runtime.rs)
the distinguishing controls alter the initial hook word, install an
extra handler or start shutdown before the application returns. The
signal and shutdown observations now extend the original entry state.
A caller of the loaded-image theorem also recovers the same PID and
application histories after cleanup. Previously these facts stopped at
the snapshot before cleanup. A second shutdown fails the final law.

**Admission depends on the record, even for an exit of 1.** Focused
[paired-channel](../proof/launch_channel.rs) witnesses admitted an explicit
exit with no packet, acknowledged and failed sends, hard read errors and
failed waits. The witness fixed one newborn PID and varied the errno and
outcomes. It checks consistency of these channel traces only. Losing the
successful receive's byte equality, forgetting the native trace at
admission, substituting a fixed errno or misclassifying a silent exit
of 1 each failed its own obligation.

**Identical diagnostics can hide different failures.** The same file
and `EIO` can describe a failed decode or a failed preparation after a
successful decode. The [public result](../src/response/issue.rs) keeps the
phase and the [walk](../proof/response_walker.rs) derives failure from the
last operation or a structural rejection. Changing both the conversion
and its local specification to report a break still failed the independent
[traversal law](../src/response/replay.rs). The [formatter](../proof/response_diagnostic.rs)
also rejects a second call to user-supplied display code.

**A returned call is an occurrence.** Calling the editor and discarding
its result during validation could pass a check of the closure value
alone. The [editor and history](../proof/response_walker.rs) now travel
together. Inserting the extra call or omitting the real callback's Word
entry fails. [Source extraction](../nix/response-walker.nix) additionally
checks the editor borrow. These are separate checks on the proof adapter
and the source projection.

**Captures alone lose the parent’s callbacks.** Two commands can own the
same staged entries while differing in a caller closure or an armed
restoration. [Registration](../src/process/launch.rs) carries the complete
prefix through configuration and spawn. Dropping that guarantee failed
the session law. Requiring an armed fresh entry failed at attachment.
[Teardown](../proof/command_drop.rs) also rejects a prior count of two
with three references pending, and a last prior of one with a surviving
sibling. Removing the count lower bound failed the induction for an
arbitrary slice.

**An original and its duplicate share a description, but occupy two slots.**
In the [producer proof](../proof/public_producer.rs), generalizing the
cleanup observation to allow new descriptor events lost the original
owner at the next cut. Removing separation from command captures or
survival through a caller destructor also failed. Removing the original
stream choices from the launch result failed at parent retirement.
Substituting descriptor zero in the [owner projection](../proof/scratch_lease.rs)
failed its signed descriptor law.

**A raw close cannot imply a live owner.** The old drop primitive
guaranteed the supplied slot was already live. Two returning invocations
on the same slot, or a single invented out-of-range slot, then implied
a contradiction. Both arguments now fail. The [raw observation](../proof/command_drop.rs)
uses the actual table. The stronger owned close law additionally requires
the matching incoming binding.


**The channel cannot establish the cause of failure.** Changing both
the child's reported cause and its packet to errno 5 passed the earlier
channel proof. The [child prefix](../proof/launch_channel.rs) now rejects
the change at setup, SIGPIPE reset, hook failure and lookup separately.
The [group request](../proof/native_group.rs) records the reply even
when the process group does not change. The [hook visitor](../proof/native_parent.rs)
obtains the flag pass from this operation's native history. Substituting
a constant for a group, lease or restoration error fails. A second reset
after the first one succeeds fails at entry to the callback visitor.
These were changes to disposable projections of the pinned code.

**A stream choice can be lost and restored.** Exchanging stdout and
stderr around spawn, then undoing the exchange, preserved the command
returned to the parent. The [session](../src/process/launch.rs) now
relates the original choices to [ordered setup](../proof/native_pipes.rs).
It rejects that exchange and checks the order even on setup failure.

**The last lease need not contain the prepared files.** An optional
scratch duplicate follows them. Selecting that duplicate as the prepared
batch fails the [installed argument proof](../proof/response_walker.rs).
Claiming it is already inheritable at fork fails the
[command proof](../proof/launch_channel.rs). The [direct path](../proof/public_exec.rs)
also rejects using the vendor path for argv[0] or claiming that the
installed descriptors omit the retained files. These results concern
transfer. Vendor reads require a separate contract.

**Only a retryable wait can precede the last one.** The previous cleanup
law accepted a second blocking wait with the first result discarded.
The [native proof](../proof/native_wait.rs) and [public cleanup](../src/process/reap.rs)
now distinguish that trace. The [projection](../nix/native-wait.nix) also
retains a statement inserted before the loop's first result binding.
After the sole pending SIGCHLD has been consumed, a receiver can sleep
forever even under weak fairness. The [witness](../src/process/wake.rs)
excludes that state from the next blocking receive without a fresh poll.

**A fork can precede a rejected launch.** A child may already have
reported a setup error through the private channel. The parent and child
retain the actual trace at the fork, including the birth, selected stream
sources and registered supervisor. The [parent session](../proof/native_parent.rs)
and [child projection](../proof/launch_channel.rs) reject a zero parent
PID, erased saved mask or action, and erased credentials or working directory.
The [setup law](../proof/child_setup.rs) checks the fields from that same
command. The join requires authentic cloned state and faithful packet
transport. EOF alone cannot distinguish exec from early death.

**Two failures can leave different masks.** A failed internal restore
can widen the mask. If the wrapper's final restore also fails, the
immediately preceding mask survives. The [signal law](../src/process/signals.rs)
checks the entry mask, the union with watched signals, the saved libc view
and the attempt that determines the residual mask. Allowing arbitrary
changes on a failed mask syscall invalidates both setup and restoration.
The [direct](../proof/public_producer_direct.rs) and [scratch-backed](../proof/public_producer.rs)
paths reject replacing the entry with the blocked mask or losing the
original log prefix. Preflight rejection never entered signal setup.

**A saved disposition is more than a handler.** Two `SIGCHLD` actions can
allow the same wait and differ in their mask or restorer. Forgetting those
fields across a stop prevented the wait proof from carrying the installed
action forward. Changing the previous-action storage or dropping the
preservation guarantee on a failed `sigaction` failed the
[native return proof](../proof/native_signals.rs). It distinguishes the
caller-visible action at restoration from the result of the later mask call.

**The writer must be new.** The previous reservation proof accepted a claim
that the returned writer was already in the entry table. Creation took an
immutable view of the actor and duplication then needed its source to be
open. [Reservation](../src/files/inputs.rs) now uses the table produced by
[creation](../proof/response_stage.rs). The stale-writer claim fails, as
does an extra ignored creation before the real one. This was a gap in the
model. The production call already opened the file before duplicating it.

**A child has its own ID at birth.** A parent fork observation used to
admit PID 2 for both the newborn and the live caller. The
[parent token](../proof/launch_channel.rs) now carries the kernel's
distinctness guarantee through [admission](../proof/native_parent.rs),
including setup errors reported after a successful fork. Reusing either
the caller's PID or TID fails, while a distinct child with a failed mask
restore still verifies. This says nothing about PID reuse after reaping.

**Recording a hook is insufficient.** The old visitor could replace
the call by success and still record a plausible event. The
[visitor](../proof/native_parent.rs) now checks the calling actor’s actual
history, including closure key, index, image and result. Omitting a call,
doubling it, using key zero or using index zero fails at that check.

**A status and an error have separate origins.** Returning errno 123 from
the poll, receive, suspend, cleanup probe, termination and reap adapters used
to pass. Each substitution now fails at the
[supervision boundary](../src/process/supervision.rs). In a separate
consistency check a deterministic child, admitted after a failed outer fork
mask restoration, returned wait word `0x4900` through the same accounting
driver. Changing the expected word to zero failed. That construction starts
at child admission and does not establish reachability of a complete launch.

**A failed exec still has a particular request.** The old stage law accepted
two failed lookups with no intervening effects. The
[command law](../proof/supervised_command.rs) now checks the entire suffix
after the ordered hooks. The doubled lookup fails, as do swapping GNU and
musl search, erasing the raw calls and changing the errno of every failed
stream preparation to `EINVAL`. Requiring the x86-64 pipe opcode in an
AArch64 preparation also fails. The lookup proof reuses the
[pinned search](../proof/execvp.rs).

**One failed call and two can return the same errno.** In the static
[pass-through proof](../proof/exec_runtime.rs) we inserted a retry after a
returning error, first at the raw syscall and then at its caller. Both
changes passed the earlier projection. Its overlay log described just the
last reply. The kernel history now starts at executable entry and includes
each attempted execve. The raw adapter must append exactly one entry and
the outer attempt must match that same entry. Each retry fails its own
proof. Neither experiment changed the linked executable.

**A caller error can have no OS number.** The old in-place law accepted
replacing the native errno with zero. An independent hook classification
flag also let the observer treat an arbitrary closure as a lease and infer
that it must have returned an OS error. The [native attempt](../proof/supervised_command.rs)
now uses the selected entry of the supplied command. The
[public adapter](../proof/public_exec.rs) passes only a failure to the
returning command projection. Both substitutions fail. So do projecting
a native error to invalid input and resuming after replacement, unwind
or abort. The user closure supplies its actual outcome, and Rust supplies
the OS error constructor and its raw-number projection.

The static shim's transfer fixture observes the same PID, working directory,
raw environment value, and every original argv byte at the vendor, including
an empty argv[0]. The existing fixture observes all 16 combinations of absent
standard slots and inherited `SIGPIPE` at entry. Verus checks the runtime
prefix and the composed descriptor restoration under their call contracts.
[Runtime proof](../proof/exec_runtime.rs) · [Native fixture](../nix/tests/startup_hooks.py)

An extracted command append that overwrote the first word failed the
physical argument array law. Suppressing a hook error failed the dispatch
prefix law. The long-path fixture observes the shim's full first link
buffer and the exact second reply, including EIO on an injected lookup
failure. Retaining an extra basename byte in the extracted standard-library
parent cursor fails the independent last-separator law. The final vendor's
own lookup is outside the shim trace.
[Command arguments](../proof/command_runtime.rs) · [Dispatch](../proof/exec_runtime.rs)
· [Installed path](../proof/startup_path.rs) · [Lookup fixture](../nix/tests/startup_hooks.py)

| Observation | Consequence and evidence |
| --- | --- |
| Native command strings and remembered NUL | An argument containing a NUL and the valid literal `<string-with-nul>` have the same displayed bytes. The first command fails before setup; the second reaches executable lookup. Replacing an invalid argv[0] with a valid word also retains the failure. Verus rejected an empty fallback, clearing the failure flag, exposing argv[0] in get_args, and bypassing the spawn rejection. The Linux fixture checks public getters, spawn and returning exec. [Materialization](../proof/command_materialization.rs) · [Fixture](../src/process/invocation.rs) |
| Argument conversion and caller-state load | A caller-provided IntoIterator can alter the saved state during conversion. Moving that call before the atomic load failed the public command postcondition. A native fixture cleared the saved word during conversion, then observed that the resulting command still marked stdin close-on-exec and contained exactly the supplied raw arguments. [Public command refinement](../proof/tool_values.rs) · [Native fixture](../src/process/invocation.rs) |
| Resolved launch, prepared tool, invoked callback and reported error | Errors at any of the three stages must report the same error once and return byte 1. A callback may also return 1 normally without a diagnostic. One suffix rule now covers all three stages. A temporary Verus theorem proved that the old and new rules agree on every sequence, including malformed sequences. Removing the report still returned 1 but failed the revised proof. [Entry](../src/process/entry.rs) |
| Pre-main probes and command settings | A successful `F_GETFD` can return zero while errno still holds EBADF from an earlier call. Looking only at errno can classify an open descriptor as closed. Capture retries the same slot on EINTR before advancing. The constructed command separately observes argv[0], every argument byte string, the saved caller state and retained input owners. Their ordering controls what reaches the vendor. [Capture](../src/process/caller.rs) · [Command construction](../src/process/command_words.rs) |
| Command and scratch owner passed to supervision | A producer can run at most once. Its proof now retains an optional tuple of the command, lease and outcome. The call requires an empty slot. Verus rejected a second call in a disposable driver. When preparation fails, the runner, completion and exit adapters all retain their original values. On a successful raw wait word of zero the completion receives the original output and editor. [Producer](../src/process/producer.rs) |
| Saved mask and action, group choice, child hook and spawned PID | These identify what the parent must restore, what the child must inherit and whom a forwarded signal may reach. Swapping two masks of the same type can change delivery of a pending signal. Inferring the address from the final wait word loses the PID and whether forwarding addressed a group. [Launch](../src/process/launch.rs) · [PID lifetime](./io-model.md#process-effects) |
| Signal receipt, child stop, consuming wait and restoration | An actual Linux comparison with the stop request deliberately forgotten yielded exit zero for both binaries. Only the unmodified wrapper stopped for its shell. In separate Linux samples skipping mask restoration left a signal pending, and skipping the final wait left a waitable zombie. The revised loop binds suspension to the actual receipt and subsequent child stop. Verus rejects forgetting the request. The guard also checks at disarm that both restorations were attempted for the saved pair, including when both failed. [Supervisor](../src/process/supervision.rs) · [Reaping](../src/process/reap.rs) · [Signal restoration](../src/process/signals.rs) |
| Reports, resource release and signal propagation | A failed spawn and a child that exits 127 can produce the same byte with different diagnostics. The command, scratch and callback also run destructors that can observe each other. The scripted Kani lifecycle harness records their actual Rust drops against independent expected sequences. Wait decoding, delivery attempts and the final byte have distinct observers. [Lifecycle harness](../proof/kani.rs) · [Completion](../src/process/completion.rs) |
| Descriptor slots, open-file descriptions, per-call outcomes and order | We proved a collision with Verus for two distinct correctly owned slots that already have close-on-exec set. Two successful restoration calls in either order yield the original table. Only the original owner order satisfies the contract. With two failures, reversing their order can also change the first returned errno. The flag-pass proof retains operand order. A standard iterator now accumulates the first error with `Result::and`. A comparison proof established the old and new flag-pass contracts agree for arbitrary lengths, tables and outcomes. [Descriptor inheritance](../src/files/inheritance.rs) |

## Files and byte processing

**Can callers distinguish equal error kinds?** The [response adapter](../proof/response_diagnostic.rs)
tracks a string payload separately from fixed unboxed text. A caller
can use `get_ref`, inspect the message, check the raw errno or attempt a
typed downcast. Replacing a string by a structural read error, changing
a tag bit, reporting an errno for static text or changing one message
byte loses one of these observations.

**A discarded vector still has a history.** Five of six client obligations
failed against the earlier collector contract. For example, after a
one-byte transfer followed by Linux `ENOMEM`, a client could not recover
the byte and terminal cause together. The [collection law](../proof/response_input.rs)
keeps every bounded request and its reply, even on failure. The [buffer
reservation](../proof/response_take.rs) has a separate diagnosis without an
OS code. Keeping only the errno or changing a received byte breaks
the proof.

**Can callers still downcast the diagnostic?** Earlier constructor
contracts could establish the expected positive downcast in isolation.
They did not distinguish a model also exposing the other wrapper or
a raw OS code. The [conversion proof](../proof/response_diagnostic.rs)
now uses the [pinned custom representation](../nix/response-stream.nix).
Substituting a different kind or payload, changing the pointer tag or
boxing a read I/O cause again fails. Successful allocation, provenance
and Rust type identity remain assumptions.

**Which component chooses the error kind?** Changing the shared
reservation predicate to `Interrupted` once changed both the assumed
allocator result and what the collector had to prove. The [buffer](../proof/response_take.rs)
now reports an opaque failure. The [pinned standard conversion](../nix/response-stream.nix)
alone selects its I/O kind, and the independent public law requires
`OutOfMemory` without an OS code or response payload.

**One errno can describe different storage failures.** The [hook
trace](../nix/tests/descriptor_effects.py) injects `EMFILE` at creation
and at duplication. Only the second case has a new writer to release.
Swapping the tags or skipping either release on [stage](../src/files/staged.rs)
or [reserve](../src/files/inputs.rs) breaks verification. Requiring a low
writer on every failed duplication or a successful close reply also
fails. [Failure histories](../proof/response_stage.rs)

**The stream uses the opened file.** Removing the separate descriptor
promises on the input and stream adapters exposed six proof failures.
The [stream](../proof/response_input.rs) now projects the fd from the
[opened owner](../proof/response_open.rs). Sending a neighboring fd to
the descriptor check, seek, either read branch or close fails.
A caller can recover the exact bytes and the EOF probe below the cap,
or the terminal error, for that opening.

**An equal name can be the wrong borrow.** With a GNU name table
`abc/\nabc/\n`, substituting offset zero for five once passed the
value proof. A callback can compare the address with the table range.
The [borrow proof](../proof/archive_api.rs) rejects both that change and
using equal bytes from the date field in place of an inline name.
Copies just after reading the table, while retaining the result, or
before resolving a selected name originally passed all 45 focused
checks. All three now fail. A numeric address can be reused after a
copy. The [read observation](../proof/archive_thin_api.rs) therefore
keeps the actual vector and [dispatch](../src/archive/thin.rs)
checks its identity. The address law is conditional on the live
vector's mutable and shared views lending its initialized buffer.
It does not equate the access permissions of those borrows.

**A later read distinguishes failed writes.** A resize or a write prefix
can survive failure. [Public artifact operations](../proof/native_artifact.rs)
now keep the same admitted file and its history across calls. Reading
the old bytes or choosing a different file of equal size fails the caller
check. An extra read or reservation during admission and dropping prior
rewrite observations in a later read or ELF edit also fail verification.

**A completed attempt needs no retry budget.** Requiring a decrease
on successful creation could rule out success with no retries left.
In a separate model, creating a local entry updated only one of two
copies of the namespace. [Acquisition](../proof/scratch_acquire.rs)
now opens in the state left by mkdir. The progress assumption applies
only to two observed losses. Repeating mkdir, changing a creation error
and retrying a stable binding fail.

**A correct result can hide an extra request.** [GNU reads](../proof/response_walker.rs)
reject a repeated lookup, wrong descriptor, out-of-order seek or missing
release. [Positioned transfers](../proof/transfers.rs) reject a shorter
request and double errno observation. [Archive reads](../proof/archive_thin_api.rs)
reject an extra header read, including one after invalid syntax. The
reservation controls also change the key, header or table refusal to
malformed input or substitute capacity overflow for allocation failure.
These changes test the wrapper and its pinned projections. No such
dependency defect was observed.

**A discarded final state hid a callback.** Adding a call after parsing
passed the old splitter proof. It could choose the handler state before
the extra call. The [public borrow](../src/quoting.rs) now identifies
the actual final state, including on failure. Both a leading and a trailing
extra call fail verification. The [byte law](../src/quoting/words.rs)
also excludes padding the decisions after a rejected escape.

**An editor cannot run before the snapshot.** The [rewrite law](../src/artifact/rewrite.rs)
rejects an editor call after a failed mode check or snapshot, erasing
the prior operations and adding a reservation to a rejected write. The
editor need accept only the actual image.

**An error can change before the conversion.** At marker inspection,
child classification, marker creation, candidate binding and listing
open, a constant errno 5 passed an earlier refinement. Recording the
converted error caught a later change but still admitted a substitution
immediately before conversion. [The native checks](../proof/scratch_acquire.rs)
now use the corresponding status, marker lifecycle or stream opening.
All five earlier substitutions fail. Clearing the error at either
destructor also fails. [The public law](../src/scratch/acquire.rs)
uses the last status sample of the current call on a permission refusal.
A witness about some other handle would allow an unobserved handle to
supply a default mode. A second caller check requires zero removals for
an initially missing or invalid marker.

**A listing is a borrowed view of the same descriptor history.** A
separate listing table could contain a candidate absent from the actual
table. [Open and close](../proof/scratch_lease.rs) and [iteration](../proof/scratch_acquire.rs)
use the same Linux history. A wrong spelling, missing flag write, extra
metadata sample, omitted rollback and changed setup error all fail.
[Root selection](../proof/scratch_tree.rs) uses only the observed
binding and a live listing's direct child. An arbitrary coordinate or
a matching device and inode cannot establish the same mount view.

**A break has to come from the callback.** Switching a failed read or
stage to a break, changing its source error and substituting a different
request once passed. [The response session](../proof/response_walker.rs)
uses the terminal occurrence and [replay](../src/response/replay.rs)
carries its cause. These controls now fail.

**A possible status is different from the observed status.** Two valid
musl AArch64 descriptor schedules with the same slot and different inode
numbers could force equal identities through the earlier interface. The
[raw status contracts](../proof/native_directory_stat.rs) now constrain
the fields of the actual successful sample only. Scratch ownership has
no separate inode field. The descriptor's open description determines
that identity across the two samples and release.

**Available memory has a scope.** Asking the old archive allocation
interface for `usize::MAX` keys contradicted its own bucket bound whenever
the availability bit was set. With [typed capacity limits](../proof/archive_thin_api.rs),
that argument fails even if a positive key capacity is available. The
[raw bucket adapter](../proof/archive_hash_live.rs) additionally rejects
setting arbitrary growth on an empty table and updating counters away
from their actual insertion step.


**An error belongs to its operation.** A shared driver and trace accepted
the same wrong label for a failed staged file sync or stat. The independent
[publication law](../src/output/publication.rs) requires the operation's
own error and a stop at that point. The [direct law](../src/files/direct.rs)
rejects a preparation failure reported as a close failure, a failed cleanup
lookup reported as absence and an extra size test on the same singly linked
regular inode. Those substitutions passed before the two laws. An editor
can resize a file before failing. Cleanup still keys on identity, and an
open reader may still observe the edited bytes after unlink.

**A stop and an error can visit the same words.** Returning `Stopped`
from the I/O error conversion hid an error as an empty result in
[the inspection test](../src/response/tests.rs). The shared conversion
now preserves its cause. The [GNU adapter](../proof/response_walker.rs)
must preserve the callback's error, break or replacement as well as
its owners. Reclassifying a callback failure as a stop and directing
proposed owners into a discarded collection each passed the earlier
proof and fail the [commit law](../src/response/replay.rs).

A successful cwd lookup with a failed first metadata lookup returns the
same empty result as a failed cwd lookup. The first run samples `.` and
the second performs no metadata request. The alias law preserves the
request prefix and accepts only a nominee with both matching identity
fields. Verus rejects sampling the nominee in place of `.`, comparing a
metadata snapshot to itself, and classifying regular files as special.
[Public file helpers](../proof/public_files.rs) · [Alias law](../src/path_prefix_map/remap.rs)

| Observation | Consequence and evidence |
| --- | --- |
| Recursive cleanup preserves the table sample already taken at each descriptor observation. | Allowing DIR deallocation to change those earlier samples, while preserving the call sequence and the current slot table, fails the exact closedir postcondition. [Close proof](../proof/native_dirstream_close.rs) · [Named traversal](../proof/scratch_tree.rs) |
| Standalone generated output | Moving a file rewrite to offset one, swallowing its terminal write error, choosing a cleanup error as the error source, replacing the direct error cause, and reporting append mode as a nonregular file each failed a Verus postcondition on the changed production source. A Linux fixture rewrites an invalid UTF-8 snapshot with an invalid UTF-8 replacement. A second checks that the primary source is borrowed from the error while the message also reports a failed unlink. [Production refinement](../proof/generated_file.rs) · [Native fixtures](../src/files/direct.rs) |
| Producer output open/stat/edit/sync, pathname lookups and rename | We checked two histories with Verus. After an editor succeeds and sync returns EIO, returning EIO immediately satisfies the publication contract. Adding a destination lookup and returning the same EIO fails it. The direct-edit and reservation paths similarly depend on the identity of the opened file, the callback operand and which later operations remain permitted. [Publication](../src/output/publication.rs) · [Reservation](../src/output/reservation.rs) · [Direct edit](../src/files/direct.rs) |
| Open, measured length, bounded read and budget debit | A short stream and a successful read of the measured length may share their initial bytes. Only the latter debits the budget. The loader qualifies read, decode and preparation errors with the relevant path. A temporary Verus theorem proved the same results and errors for the old and new trace rules, including partial traces. Omitting preparation-error context failed verification and the native diagnostic check. The loader now returns the filename and cause directly. Replacing the preparation cause failed Verus. At the public diagnostic boundary, a separate mutation retained the error kind but replaced its source errno. The native source-chain check rejected it. A bounded Kani check follows two completed reads through the public visitor. Changing the relative base to the root violates the second read's filename, and ignoring the callback's break attempts another field request. [Read budget](../src/files/read_budget.rs) · [Loader](../src/response/load.rs) · [Public visit](../proof/response_loader.rs) |
| Response error identity | A failed positioned write can supply an errno or make zero progress. [Stage evidence](../proof/response_stage.rs) and the [public report](../proof/response_walker.rs) distinguish both from a callback returning an error of the same kind. An empty filename substituted for the failed stage or a missing source also fails. |
| Read to edit to stage | An editor can keep a descriptor whose number was free on entry, or release a descriptor the caller had opened. [The public rewrite proof](../proof/public_files.rs) rejects a store starting with the stale table. Even declining an edit cannot justify restoring the pre-call table. A failed read still drops a capture. |
| Empty paths and absent values | A field can consume a nonempty span and decode to zero bytes. [Resolution](../proof/response_walker.rs) distinguishes the empty-path error from a failed cwd sample. An empty word still counts as a present operand. [Option grouping](../src/response/option.rs) rejects losing either form of empty operand, classifying an empty list or returning an empty name for an arbitrary missing value. |
| Failure origin and read retirement | A path can name a regular file and the opened descriptor can supply different metadata. A failed descriptor check can also be followed by a failed close. [Admission](../proof/response_open.rs) rejects using the first version or substituting the close errno. [Caller evidence](../proof/response_walker.rs) recovers the failed read and the local allowance from the final action. An editor and a missing input can both report `ENOENT`. Only the former follows an editor call. [Rewrite protocol](../src/files/inputs.rs) |
| Response open and owner adoption | The shared Rustix request proof fixes the syscall, path and flags. The live retry keeps those operands and converts only the terminal errno. Toggling `O_CLOEXEC` at the raw call while recording the original flags fails the syscall-history contract. On a successful open, adopting slot zero in place of the returned slot fails the proof even when both slots would name files with equal bytes. The descriptor mode check and release use the original owned slot. [Response adapter](../proof/response_open.rs) · [Shared Linux open](../proof/native_commit.rs) |
| Response read progress | Replacing the pinned buffered collector's zero-byte return with a retry leaves the already initialized prefix and its budget unchanged. Verus rejects the mutation at the loop's decreasing `Take` allowance. Returning immediately after the first positive stack probe preserved byte accounting and passed the previous proof. That could admit a 32-byte prefix of a file that grew after measurement. The success law now rejects this change because the operation reached neither EOF nor the cap. Each interrupted open or read uses a separate finite rank supplied by the native reply contract. [Progress law](./io-model.md#file-reads) · [Open retry](../proof/response_open.rs) · [Collector](../proof/response_take.rs) |
| Staged descriptor creation, write and duplication | Equal bytes can belong to different open file descriptions. The live owner must identify the written file and its unchanged offset even when duplication moves it above stdio. The source-linked verification rejects a changed memfd flag, duplicate minimum or starting write offset, and omitted candidate close. The native GNU fixture distinguishes exact bytes on the first staged descriptor and injects allocation failure, terminal write failure and zero progress. On either failed write the candidate closes before any later stage or vendor invocation. Bounded Kani still checks the actual relocated `Arc<File>` and the partial-write failure path. [Native staging](../proof/response_stage.rs) · [Storage law](../src/files/staged.rs) · [GNU fixture](../nix/tests/response.py) · [Kani binding](../proof/response_storage.rs) |
| Scratch removal, partial failure and rebinding | Recursive removal can change descendants before returning an error. Lock ownership and the identity of the reopened path authorize a particular removal. Each removal event now needs only its parent, name, operation and result. The initial and final directory trees determine the intermediate trees on every valid history, including partial recursive failure. The two representations were proved mutually reconstructible. A native permission failure removed 15 of 16 children and preserved a sibling and the marker. Changing the extracted child unlink to use the current working directory instead of the open parent fails the live-operand theorem. [Native call precondition](../proof/scratch_remove.rs) [Prepare](../src/scratch/prepare.rs) · [Release](../src/scratch/cleanup.rs) |
| Scratch directory-entry metadata | The GNU status fallback and statx query both use the descriptor field of the live DIR allocation and the exact raw entry name. A mutation to the source-derived adapter used the current working directory for the same name. Verus rejected the receipt for the changed base. [Status proof](../proof/native_path_status.rs) · [Source extraction](../nix/native-path-status.nix) |
| Scratch descriptor metadata | Changing the pinned `File::metadata` route from `AT_EMPTY_PATH` to `AT_SYMLINK_NOFOLLOW` failed the exact GNU request proof. Reading the inode from `stx_size` failed the projection from one initialized status. [Descriptor proof](../proof/native_fd_status.rs) · [Source extraction](../nix/native-path-status.nix) |
| Public artifact admission, write and rewrite | Inverting the regular-file classification violates descriptor admission. Enlarging the recorded bound by one fails the positioned-write precondition. Shifting the write offset fails the exact image and cursor law. Omitting the first edit-mode probe or resizing to one byte more than the replacement fails verification on the shipping bodies. [Public artifact refinement](../proof/native_artifact.rs) · [Artifact mutation law](./design.md#artifact-file-mutation) |
| Public artifact read and ELF identification | A borrowed read at the previous offset can select equal bytes. The public byte-slice law still rejects it. Relaxing the recorded file bound by one fails both the exact-read precondition and rejection law. Starting the four-byte ELF prefix read at one changes its required coordinates and fails the identification law. These mutations changed the actual shipping methods before running Verus on their extracted bodies. [Artifact read refinement](../proof/artifact_read.rs) · [Public law](./design.md#public-positioned-reads) |
| Positioned reads and scan results | Reading the same bytes from two locations gives the same scan result on some images. In a trial, changing every block request to offset zero failed the Verus schedule invariant and the result postcondition. On success, a separate theorem relates the observed prefix to an entire stable image. Read failure and early match determine which suffix is observed. [File scanner](../src/nix_store/positioned.rs) |
| Response visits, encoded bytes and owners | The visitor can remember previous calls and distinguish repeated equal arguments. A retained procfs filename identifies a live descriptor, and the consumer observes the bytes stored there. An encoder that emitted spaces between records still round-tripped through the GNU word reader. That mutation passed the old proof and all 75 prior all-feature tests. The contract now specifies the exact bytes of each escaped record, including its terminating newline, and the staged owner carries those bytes. A separate native-only mutation leaked retained owners on break or error. The native ownership regressions caught it. When a trial forgot the walker’s files on break, the public result stayed the same and Kani rejected the surviving extra reference. Seven bounded public Kani cases now check the actual returned owners and reference counts, including break and error after an accepted group. Dropping the accepted owner on a successful return also failed. In the NUL-validation harness, substituting `@f` for an ordinary argument reached the include sentinel and failed the checked panic. The Verus replay proof covers arbitrary traversal lengths. Reporting a successful stage with the owner sequence unchanged breaks the include proof. A native mutation that stages into a temporary collection still returns the procfs name, and reopening that path fails after the temporary owner drops. It rejects appending the callback’s owners on break and discarding the rewritten argv after a successful changed traversal. [Ownership checks](../proof/response_owners.rs) [Replay](../src/response/replay.rs) · [Quoting](../src/quoting.rs) |
| ELF plan, callback, read and write | The same admitted open description supplies the mode gate, the metadata read prefix, and all later payload operations. A metadata or planning failure precedes every payload callback. The borrowed path issues no descriptor operation and its validated writes succeed as slice copies. The read before each callback supplies the actual bytes at that occurrence's planned offset. An earlier adapter could fabricate a visit, repeat it or invert the reply. It also accepted an extra read or misattributed payload errors. Each call now advances the actual editor state and the read and write histories extend the metadata endpoint. Approving identical or empty bytes still takes the checked write path. On a read-only file, an unchanged section returned success when its callback declined and EBADF when it approved a nonempty write. A later failure preserves earlier disjoint edits and permits a buffered write prefix or uncertainty within the attempted direct-I/O section. [File composition](../proof/elf_wire_admission.rs) · [Payload protocol](../src/artifact/sections.rs) · [Object adapter](../src/artifact/object_elf.rs) |
| Archive reader calls and file positions | A public positioned reader is a mutable callback. A trial that reread header offset 8 passed the former thin-archive proof yet changed a native callback's successful run to EIO. In another trial a replacement diagnostic discarded OS error 5 and also passed that proof. The revised Verus proof rejects both mutations and preserves table-read errors too. Each visit proves its physical header reads increase strictly and fit within the archive. A third mutation reduced the four headers exposed to the pinned parser to three. A native fixture with two symbol headers, a name table and another symbol header distinguished it. The pinned admission proof checks the ordered physical requests and the four-probe budget. [Pinned admission](../proof/archive_admission.rs) · [Thin driver](../src/archive/thin.rs) · [Positioned names](../src/archive/index.rs) |

The prefix-map parser shows where program structure matters more than individual annotations. The original 163-line byte automaton became a 132-line scanner that copies each run of ordinary bytes and decodes an escape as soon as it encounters it. A trial that first split each entry at its delimiters had the same grammar but could scan 32 KiB before noticing an invalid escape at the start. Two temporary Verus theorems related the original, split and final grammars for every byte sequence, including identical ordered rules and failures. [Prefix maps](../src/path_prefix_map/parse.rs) · [Measurements](./simplification.md#fifth-pass-on-io-histories)

## Tool choices

The [stderr manifest](../nix/native-diagnostic.nix) once had a 50-digit
digest for Rust's Unix error helper. On each Rust source tree the default
checker reported 16 valid files, warned about the malformed entry and
exited successfully. Strict checking rejected that same input. The
corrected manifest checks all 17 files. The [pipe adapter](../nix/native-pipes.nix)
also checked this file independently.

Verus can relate an unbounded sequence to a smaller state by proving its initial value and what each operation does. This worked for a single producer supervision and for the startup error rule. A direct chain of Rust `Result::and_then` calls for startup was also tried. The pinned verifier rejected the closures because they mutably captured the I/O adapter. The current Rust code keeps the sequencing explicit. The state-machine macros are an option when several transitions must preserve the same invariant. [Verus transition systems](https://verus-lang.github.io/verus/state_machines/components.html) · [Entry implementation](../src/process/entry.rs)

Kani complements those proofs where an actual dependency, destructor or ABI call can be executed on symbolic inputs. A Kani trial on the public exit-status adapter caught a change to the mask bytes between libc calls. The isolated C model supplies the observable ABI calls and their returns. It does not simulate delivery by Linux. The check now requires named reachability witnesses. Replacing the “wrong child” cover in a report with another satisfied “child stopped” cover passed the former count-based check and failed the named check. A Linux fixture can distinguish stopped and running processes even when both eventually return the same byte. Each method checks a different boundary. [Kani verification results](https://model-checking.github.io/kani/verification-results.html) · [Public exit-status harness](../proof/exit_status.rs) · [Linux process fixtures](../nix/tests/process_lifecycle.py)

## Native adapter checks and consumer behavior

- **Admission of failure and absence.** A nested pattern guard silently excluded lookup errors in the prepared invocation proof and absent scratch in the ownership proof. The admission lemmas now check lookup failure, missing basename and absent scratch directly. Restoring either earlier guard fails the corresponding lemma. [Invocation](../proof/exec_runtime.rs) · [Scratch](../proof/scratch_public.rs)
- **Raw exit observations.** Omitting the GNU handler mask singleton fails the default request check. Asking Linux to copy out the old mask when unblocking fails the public mask receipt. Continuing to raise after a fatal unblock or producing a byte after a fatal send fails the propagation prefix. Ignoring termination at musl’s final mask restore fails the raise refinement. [Exit effects](../proof/native_exit_signal.rs)
- **Completion on the calling thread.** Synthesizing 143 after a fatal delivery fails both the [report](../proof/report_cli.rs) and [producer](../proof/public_producer.rs) postconditions. Zeroing the reported wait word or launch byte fails the report proof. Changing a successful callback's byte or swallowing its error fails the producer proof. Skipping the live observation, always resuming the thread and withholding it on return each violate the [shared law](../proof/native_exit_signal.rs).
- **Launch errors and exit 127.** The CUDA operand probe previously inspected an empty diagnostic after launch failed. It now propagates the original OS error from `Tool::run_command`. A vendor that actually exits 127 still follows the diagnostic path. At the CLI boundary `run_then` prints one launch diagnostic and returns 127. Kani checks that real exit 127 has a separate reachable execution, and checks the order of command, scratch and callback destruction. [Completion](../src/process/completion.rs) · [Lifecycle harness](../proof/kani.rs)
- **Synchronous signal receipt.** Kani runs the real Rust receipt adapter against a single-call C model, including the watched mask and the errno read. Dropping `SIGUSR2`, inspecting a stale signal number after failure, or reading `si_errno` for the origin all failed the check. Seven required outcomes distinguish interrupts, child notifications, signal origins and propagated errors. [Native adapter](../src/process.rs) · [ABI assertions](../proof/sigwaitinfo.rs)
- **Native signal forwarding.** Removing the broadcast guard or addressing the child instead of its group violated the production forwarding law. Changing the extracted raw errno by one violated the pinned rustix decoder law. Native process tests exercise both group choices with real signals. [Forwarding refinement](../proof/native_forward.rs) · [Native process fixture](../nix/tests/process_lifecycle.py)
- **Child waits.** Verus also rejects dropping the flag or waiting for the current group in the production adapter, and rejects returning an early interruption in the extracted rustix retry loop. [Wait refinement](../proof/native_wait.rs) Injecting `EINTR` into the first `wait4` checks what the supervisor retries. The child reports its own PID and exits 43. Dropping `WCONTINUED`, waiting for any child or for a process-group member, and skipping the retry all failed on the actual Linux command path. [Wait trace](../nix/tests/process_lifecycle.py)
- **Supervision progress.** Replacing the exact terminal word with an arbitrary decoded terminal result failed both successful exit paths. Dropping notification arrival from the undrained schedule failed the receive readiness proof and the older-notification case. A loop edge that skipped polling failed the decrease check. Omitting weak fairness still allowed the signal to become pending but failed the claim that the receiver gets service. [Schedule proof](../src/process/wake.rs) · [Production loop](../src/process/supervision.rs)
- **Spawn admission and release.** Requiring both output pipes before rejecting violated the supervision precondition and report law. Reversing the group choice violated the admitted target precondition. Restoring the caller's signals before dropping the child violated the release precondition. The Linux matrix traces all four stdout and stderr combinations. Either pipe requires cleanup and preserves the exact diagnostic. With neither pipe the fixture observes normal waits and the exact exit word. A native aarch64 build that ignored the stdout observation issued a normal wait and failed the public rejection check. [Admission](../src/process/launch.rs) · [Linux trace](../nix/tests/process_lifecycle.py)
- **Artifact preparation and cleanup.** A file can shrink after the direct-output identity check and before the editor receives it. The preparation error now terminates without calling the editor or unlinking the output. Mapping this error to the editor-failure path deleted the reproduced file and failed the regression. [Direct protocol](../src/files/direct.rs) · [Linux file regression](../src/files.rs)
- **Staged publication reservation.** A directory-only spelling returns the original rejection without sampling cwd. Inserting a cwd request before that rejection fails the reservation refinement. Sending a different pathname to the native mkdir while retaining the original staged owner fails the creation-effect postcondition. The successful local creation binds the exact physical directory entry available at reservation return. [Public constructor](../proof/public_publication.rs) · [Native reservation](../proof/native_reservation.rs) · [Creation law](./io-model.md#publication)
- **Current staging binding.** The destructor fixture moves the original stage and leaves a symlink at its retained pathname. Cleanup removes the symlink and preserves both the moved stage and the link target. Changing the extracted status request to another pathname fails its observation law. Using the opening cache sample in place of the successful native lookup fails binding attribution. [Native fixture](../src/output/tests.rs) · [Lookup proof](../proof/native_named_entry.rs)
- **Directory enumeration.** An arbitrary end marker once sufficed to prove a nonempty directory empty. Separately, choosing the current namespace as a fresh initial snapshot made an absent buffered name impossible. The [iterator](../proof/scratch_acquire.rs) now consumes the [unread records](../proof/native_readdir.rs). The [recursive rank](../proof/scratch_tree.rs) uses the open parent. Premature end, reversed refill order, skipped records, wrong type, missing listing coverage, unconstrained end on `ENOENT` and dropping the extra lookup from the bound all fail verification.
- **Directory retirement.** Previously, a fabricated destructor report could contradict the observed return. A free followed by an unrelated raw close could also imply that close returned success or `EINTR`. The [stream identity](../proof/native_dirstream_close.rs) now accompanies the actual close. An unrestricted close still permits destructor panic after resource release.
- **Staged publication cleanup.** A command builder can leave a file in a staging directory that the wrapper cannot remove. The native fixture requires the original build error, the remaining file and a separate permission error from staging close. A compiler-check mutation that replaced the close result with success failed the result-flow assertion. [Builder fixture](../src/process/tests.rs) · [Compiler check](../nix/tests/editor-unwind.py) Replacing a denied producer's report with an invalid-path error fails both the source-linked native completion guarantee and the reservation result law. [Native completion](../proof/public_publication.rs)
- **Command descriptor ownership.** A Linux trace observes the requested duplication minimum and tests the errno and resulting descriptor flags after each injected failure. Returning a valid duplicate with a minimum of 1, creating a memfd without close-on-exec, skipping the rest of restoration, and replacing the original errno all failed. The Verus staging contract also ties a successfully registered path to the file actually created and filled, or its above-stdio duplicate. [Descriptor trace](../nix/tests/descriptor_effects.py) · [Registration](../src/files/staged.rs)
- **Strong command owners.** Aborting at the permitted clone boundary, missing the one-to-zero drop, and omitting its acquire each failed Verus. Skipping the response clone lost the staged descriptor when the originating tool dropped. Forgetting the lease duplicate left the lock held after command destruction. The native fixtures rejected both ownership changes. [Strong refinement](../proof/native_arc.rs) · [Native cases](../src/process/tests.rs)
- **Short positioned writes.** A buffered file-size limit forced two bytes of a four-byte request to commit. A trial that called `write_at` once and treated its short count as success produced exactly the expected file bytes and still failed the regression on the public result. The original implementation returned `EFBIG` and preserved the seek position. [Rust observer](../nix/tests/contracts.rs) · [Linux fixture](../nix/tests/supervision.py)

- **Interrupted adjacent installation.** The former two-move protocol left the public name absent if the installer died after hiding the vendor. Cleanup failure under Bash errexit could also prevent rollback. The installer now exchanges the two names atomically. Coreutils 9.12 can emulate a no-replace rename with a separate destination check and ordinary rename on filesystems lacking the operation. The hook now claims the hidden name with a physical hard link. A real syscall trace checks that claim, private unlink, both exchange operands, and file/directory sync order. A killed process before the exchange leaves an executable vendor at its public name. [Installer fixture](../nix/tests/install-adjacent-wrapper.sh) · [Installer semantics](./design.md#adjacent-installation)
- **Lost exchange acknowledgement.** An exchange subprocess can commit the real rename and die while the installer continues. The old failure branch then removed the vendor from the hidden name. The source proof rejects that branch. The native fixture kills the helper after each real rename and checks that losing the reservation reply leaves the original public, while losing the exchange reply retains the shim and its original vendor. [Source proof](../nix/tests/installer-proof.py) · [Native fixture](../nix/tests/install-adjacent-wrapper.sh)
- **Signal setup and restoration.** Verus checks native mask commands and disposition arguments against the existing setup and restoration phase, with arbitrary valid saved masks, disposition fields and pending-set samples. It rejects replacing `SIG_SETMASK` with `SIG_BLOCK`, installing `SIG_IGN` in place of `SIG_DFL` and reversing the errno check. [Native signal proof](../proof/native_signals.rs) Kani checks the target signal, dispositions, mask bytes, call order and the errno sampled after each returning failed libc call. Ten deliberate regressions failed, including the wrong saved mask, loss of a saved handler or restorer and returning the second error after both restorations fail. The ABI harness checks each retained result independently. The native parent-only fault fixture checks the public report and callback eligibility. [Linux fault injection](../nix/tests/process_lifecycle.py) [Harness](../proof/signal_restore.rs) · [ABI model](../proof/signal_restore.c)
- **Job-control suspension.** Kani rejected passing an empty mask to the reblock call and replacing an earlier suspension error with a disposition restoration error. The native adapter retains the unrestored signal and its errno alongside the first attempted error. [Stop harness](../proof/signal_stop.rs) · [C model](../proof/signal_restore.c)
- **Public signal propagation.** Returning admission after libc rejects the singleton fails the extracted admission and mask-prefix contracts. The ABI model checks that refusal ends before applying the mask or dispatching a raise. Linux traces distinguish a newly raised fatal signal from a pending fatal signal delivered during unblocking. GNU accepts signal 34 and sends it to the calling thread. The pinned musl build refuses 32–34 and sends none of them. Tracing `SIGABRT` on both libcs observes the temporary all-signal mask before setting the disposition, and the restore before the explicit unblock. The GNU fixture forces a failed private restore after resetting SIGABRT. A successful public unblock permits fatal delivery. Failing both mask operations instead returns 134 despite the same successful self-send. The static musl probe forces the restore after a successful SIGUSR1 send to fail. It observes the pending signal and an unrelated blocked SIGUSR2 before returning 138. Skipping the delivery check after a failed musl send violates the prohibition on returning past a pending fatal occurrence. Changing only the musl raise block to the all-signal mask violates the private mask history even when the selected bit is unchanged. Translating the retained mask restoration as `SIG_BLOCK` reaches Verus and fails the raw mask operation contract. [Effects proof](../proof/native_exit_signal.rs) · [ABI model](../proof/exit_status.rs) · [Linux fixture](../nix/tests/process_lifecycle.py)
- **Registered child hook.** Returning success in the captured closure after a parent mismatch violated the child outcome law. Clearing the parent-death signal violated the pinned adapter's arm precondition. Duplicating one byte of the extracted Rust errno packet violated its exact frame law. Dropping the errno only on an earlier callback error fails the child writer proof. Making both the projected parent decoder and its local outcome model always return EINVAL for a valid packet passes their local checks and fails only the [paired fork law](../proof/launch_channel.rs). [Hook refinement](../proof/pre_exec.rs) · [Native fault fixture](../nix/tests/process_lifecycle.py)
- **Native parent-death registration.** Reading the parent PID before registration and discarding the arm error each passed the existing parent-death fixtures. The child syscall trace rejects the reordered native operations and detects vendor execution after an injected `EPERM`. A zero parent PID leaves the public child status at 127 without restoration or exec. [Child law](../src/process/launch.rs) · [Syscall trace](../nix/tests/process_lifecycle.py)
- **Library entry.** An unused executable lookup before parsing the launcher operand breaks the empty lookup history. Replacing the original path fallback by an empty directory fails the location postcondition. Removing only the label from the formatter input breaks the line receipt even though the error and exit byte are unchanged. [Entry proof](../proof/library_entry.rs) · [Native lookup](../proof/exec_runtime.rs)
- **Returning launch diagnostics.** Replacing the pinned CLI prefix fails the writer precondition. Claiming a suppressed fragment without a failed descriptor write fails the shared history proof. Returning success immediately after a real EBADF passes that witness check but fails reconstruction of the remaining text. [Report](../proof/report_cli.rs) · [Write evidence](../proof/native_diagnostic.rs)
- **Entry adapter projection.** Inserting an extra argument before the expected argument and an extra stderr write before the startup diagnostic both survived the original line searches. The [command adapter](../nix/process-runtime.nix) and [startup reporter](../nix/native-diagnostic.nix) now reject those edited bodies.
- **Packaged startup and exec diagnostics.** Native tracing observed the original startup or exec errno, fd 2, the acknowledged prefix after injected `EIO`, a complete retry after `EINTR`, and a missing fragment after transient `EBADF`. A disconnected stderr returned `EPIPE` while the process retained exit 127. A native pipe check also observed that Linux can acknowledge a partial write when readers disappear and retain a blocked SIGPIPE even with the ignored disposition. The Verus refinement retains the pinned stderr write and formatting selections and checks the current descriptor identity, actual guard and returned status. Accepting a failed guard, returning 126 on exec failure or routing to descriptor 1 each failed its corresponding postcondition. [Diagnostic proof](../proof/native_diagnostic.rs) · [Diagnostic exit proof](../proof/diagnostic_exit.rs) · [Source connection](../nix/native-diagnostic.nix)
- **Caller restoration.** [Recording a duplicate set request](../proof/native_invocation.rs) or placing it after a later SIGPIPE assignment fails even with the same final descriptor table. Treating `EBADF` as a hook failure or accepting `EINTR` for progress fails verification. Sampling errno after the diagnostic guard for a failed SIGPIPE assignment breaks the [entry proof](../proof/exec_runtime.rs).
- **Packaged request and reply.** [Caller proof](../proof/exec_runtime.rs) distinguishes the argument array from the environment even when exec fails. Predicting byte 1 for a returned exec error or skipping shutdown on that branch fails verification. Dropping the failed stack, SIGPIPE or lookup checks admits observations that cannot guarantee an exec request. Ignoring an interrupted cleanup fails the [exit proof](../proof/static_exit.rs).
- **Packaged normal exit.** The linked release uses the returned Rust byte as the musl exit argument and sends it to the Linux group syscall after cleanup. The static fixture traces `exit_group(1)` for a failed executable lookup and `exit_group(127)` for a failed vendor exec. A fatal startup poll instead causes an observed SIGABRT before either exec or normal exit. [Proof](../proof/static_exit.rs) · [Linked operands](../nix/tests/linked-startup.rs) · [Static fixture](../nix/tests/startup_hooks.py)

- **Pre-exec signal restoration failures.** A filter installed in the child faults `SIGCHLD` and mask restoration independently. The trace catches skipping the mask after a disposition error and returning the mask errno when both fail. Both changes passed the earlier three-case child hook trace. The actual spawn channel preserves the first failing errno, and the parent separately restores its own state. [Child signal driver](../src/process/launch.rs) · [Restoration fault trace](../nix/tests/process_lifecycle.py)
- **Static initializer order, bounds and linked identity.** In the source-extracted musl CRT, calling Rust before `__libc_start_init` fails the ordered trace law and including the array end fails the call-slot obligation. The linked-image check rejects rebinding the retained slot to another valid constructor even when the same change is made to the release image and its symbol-bearing twin. [Startup proof](../proof/musl_startup.rs) · [Linked-image check](../nix/tests/linked-startup.rs) · [Native startup fixture](../nix/tests/startup_hooks.py)
- **Pre-capture initializer effects.** In paired release and symbol-bearing mutations, inserting a kernel entry instruction in the aarch64 `_init` prologue or giving x86-64's weak unwind registration slot a nonzero value failed the linked frame check. [Linked frame check](../nix/tests/linked-startup.rs) · [Startup law](./io-model.md#process-effects)
- **Ordinary libc setup.** Dropping the last in-range auxiliary tag violated the copied-slot law. Changing the x86-64 thread-pointer syscall operation from `ARCH_SET_FS` to `ARCH_SET_GS` in both linked images failed the operand check. [Libc setup proof](../proof/musl_libc_setup.rs) · [Linked operand check](../nix/tests/linked-startup.rs)
- **Native caller capture and restoration.** Querying a different valid standard slot, dropping the close-on-exec bit, testing the wrong signal failure sentinel, and toggling a bit from the shared startup load each failed Verus. [Adapter proof](../proof/native_invocation.rs) · [Native Kani harness](../proof/caller_state.rs)
- **Standard-descriptor restoration.** Closing a reused standard slot in the child could sever Rust's spawn-error channel. The hook now marks selected slots close-on-exec. The Linux startup fixture injects flag and signal errors. With two free standard slots, the supervised fixture observes an original hook errno, Rust's `EINVAL` for an error with no raw errno, and the same wait word for a hook exit 127 and a vendor exit 127. The executed vendor reads the staged descriptor. [Startup fixture](../nix/tests/startup_hooks.py) · [Supervised fixture](../nix/tests/process_lifecycle.py) · [Verified driver](../src/process/caller.rs)
- **Option-file separators.** A real CUDA assembler rejected unquoted vertical tab and form feed as argument boundaries. The old wrapper split on those bytes and could successfully write output for that invocation. The production scanner now uses caller-supplied separators. Reinstating its old hard-coded whitespace rule failed the Verus loop proof. A separate universal check preserves all six GNU separators. [Public splitter](../src/quoting.rs) · [Grammar proof](../src/quoting/words.rs)
- **Producer to filesystem.** The direct and staged drivers bind the terminal wait, builder, target and editor observations to the file protocol. The native oracle gets the vendor PID, device and inode independently. It requires the correct child reap before the positioned write, the same descriptor at sync, and the staged and destination names in the correct rename positions. Injected sync failure prohibits rename. Injected `EXDEV` after successful sync preserves the destination and reaches the caller unchanged. [Composition proof](../proof/lib.rs) · [Native fixture](../nix/tests/producer_effects.py)
- **Owned wait and delivery order.** The public report can only derive a terminal status from the same fork handle and the last consuming wait in its history. Verus rejects a same-PID receipt from another handle, a changed terminal status bit, a returning interrupted wait in the retry prefix, another probe after ownership loss, and substituting a constant for the failed signal receipt's TLS errno read. [Wait refinement](../proof/native_wait.rs) · [Native history](../src/process/wake.rs) · [Returning launch](../src/process/launch.rs)
- **Calling-thread restoration.** The launch makes the current signal state available to the child supervisor and recovers that state when retiring the child. Restoring before that retirement fails the setup receipt requirement. The checked report ties the first restoration attempt to the supervisor's final mask and carries the mask cut between the two restoration calls. [Signal state](../proof/native_signals.rs) · [Parent handoff](../proof/native_parent.rs) · [Restoration law](../src/process/signals.rs)
- **Job-control identity order.** Swapping the production `gettid` and `getpid` calls preserves the eventual `tgkill` operands when both succeed. Verus rejects the changed history at either early identity failure. [Native stop](../proof/native_stop.rs) · [Ordered history](../src/process/wake.rs)
- **One decision after supervision.** CLI completion, direct editing and staged publication use the same gate. Authorizing a callback after exact child success with failed restoration failed Verus. Two Kani harnesses run the same gate. One retains the symbolic wait and launch cases. The other checks the returned error and actual destructor order when restoration fails after a zero wait word. Verus proves the gate on arbitrary reports. For staged publication, replacing the returned restoration field with `Unchanged` fails the handoff from native command destruction to the initial publication view. [Native handoff](../proof/native_parent.rs) · [Gate](../src/process/producer.rs) · [Lifecycle checks](../proof/completion_kani.rs)
- **Cause and state at publication failure.** Attributing a failed staged-file sync to the editor or claiming durable installation before syncing the directory failed Verus. The native fault fixture distinguishes failed preparation, editing and sync even when each returns `EIO`. [Publication law](../src/output/publication.rs) · [Linux fixture](../nix/tests/producer_effects.py)
- **Editor panic.** The direct fixture observes the original panic payload and keeps the output name and its written prefix. The byte callback fixture receives the original bytes and preserves their backing. The staged fixture reads the edited prefix through a separate handle, with the destination left in its original state and the private stage removed. A `ManuallyDrop` around the stage owner left the private directory behind. Catching the direct editor panic and converting it to `Err` unlinked the output. The compiler gate and respective native fixtures rejected both changes. [Compiler gate](../nix/tests/editor-unwind.py) · [Direct fixture](../src/files.rs) · [Staging fixture](../src/output/tests.rs)
- **Parent signal guard panic.** Wrapping the native `LinuxLaunch` in `ManuallyDrop` leaves the same launch call and normal restoration but removes its cleanup edge. The compiled source mutation fails the required guard drop before command cleanup. Both panic strategies are checked in the maintained gate. [Compiler gate](../nix/tests/editor-unwind.py) · [Parent unwind law](./io-model.md#parent-signal-restoration-during-unwinding)
- **GNU response files.** Verus relates every successful production split to a seven-state description of the pinned Nixpkgs C lexer. A separate comparison with compiled C exercised 7,175 files and all 2,042 accepted files agreed. The tujob tests additionally vary recursive depth, cache reuse and a GNU thin archive with a nested member. [Correspondence theorem](../proof/tujob_gnu.rs)
- **Nested response read failures.** The GNU fixture observes the child descriptor's measured offset, rewind to zero and first read in order. An extra nonmoving seek preserves the archive and fails that trace. The fixture injects a seek-end `EIO` and rewind `EINTR`, each before any read of that descriptor, then injects `EINTR`, `EIO` and premature EOF into the actual child-file read. Only the stream `EINTR` retries and reproduces the unwrapped archive. The terminal cases close the descriptor and report the failing filename and cause without staging or invoking the vendor. Attributing the `EIO` to the outer file preserves the errno and fails the new trace. [Source-linked seek proof](../proof/response_input.rs) · [Loader](../src/response/load.rs) · [GNU fixture](../nix/tests/response.py)
- **Regular response admission.** The native fixture distinguishes the pathname check, the nonblocking close-on-exec open, and the descriptor status check. Injecting `EIO` at that last check leaves the original error and closes the opened descriptor before any seek, read, staging or vendor call. Changing the regular mode mask result, omitting `O_CLOEXEC`, or omitting release fails the source-linked proof. [Admission proof](../proof/response_open.rs) · [GNU fixture](../nix/tests/response.py)
- **Capped response stream.** A mutation to shorten the raw request or omit the borrowed-cursor advance fails verification. The source-linked cursor law accounts for every observed byte across the stack probe, buffered reads and interrupted retries. It proves that the bytes committed before a terminal error remain the ordered prefix in the private vector. Lowering the initial cap, omitting the buffered commit, or treating a failed buffered read with zero new bytes as EOF fails Verus. A longer nested input exercises a successful probe followed by buffered `EINTR` and `EIO` in separate runs. The first case retries. The second preserves the error and closes before staging or vendor invocation. [Capped collector](../proof/response_take.rs) · [GNU fixture](../nix/tests/response.py)
- **CUDA environment flags.** With `NVCC_APPEND_FLAGS='-o "old output.ptx"'`, the vendor wrote a filename containing literal quote bytes. The old adapter then failed its output lookup. A packaged-wrapper regression verifies that the new adapter finds and remaps the produced PTX. The CUDA option-file and environment grammars have separate tests in the Nixpkgs consumer.
- **Thin-archive candidate validation.** A forged candidate containing a bare newline inside a table entry previously passed the wrapper validator. The production rule now establishes the unique complete name at its declared offset. A native public regression also demonstrates the independent layout and dependency acceptance decisions on two size spellings and a first BSD symbol-table header. [Validator](../src/archive/index.rs) · [Wire cases](../src/archive/object_cases.rs) · [Pinned dependency checks](../proof/archive_fields.rs)
- **Thin-archive wire names and visiting.** Mutating the extracted SysV decoder to accept a bare LF, or the shared candidate filter to expose a stored member as an external dependency, fails the composed proof. The function models byte search by first occurrence, including an earlier terminator that makes a later one irrelevant. [Wire decoder](../proof/archive_names.rs) · [Composed visitor](../proof/archive_admission.rs)
- **Thin-archive physical selection.** Delivering every duplicate passed when the old recursive oracle was changed to make the same decision. The physical-order law rejects that change and also rejects a truncated raw key, dropping the fourth probe header, a reference before its table, or using the table header's offset for its payload. [Selection law](../src/archive/thin.rs) · [Refinement](../proof/thin_archive.rs)
- **Portable delimiter search.** Requiring both needles in the pinned word test violated the word membership law. Starting scalar confirmation at the end of the input violated its clear-prefix precondition. [First-match proof](../proof/archive_search.rs) · [Locked extraction](../nix/memchr-search.nix)
- **Delimiter dispatch and scalar branches.** Inverting AVX2 availability, entering the AVX2 branch with 31 bytes, or losing the second aarch64 needle fails verification. The extractor checks the scalar predicates before specialization. Ten source mutations with updated hashes failed the extraction gate. [Dispatch proof](../proof/archive_search.rs) · [Locked extraction](../nix/memchr-search.nix)
- **Overlapping ELF tables.** The pinned table methods read extended counts from section zero and borrow the requested rows from the same file window. Returning a program table one byte before its requested position still stayed within the retained allocation. Kani rejected the returned address. [Shared cache proof](../proof/object_elf.rs)
- **ELF positioned metadata.** Letting an empty request at EOF fall through to the file reader fails the all-coordinate bounds harness. The Linux fixture checks direct and extended counts and indices, absent program headers, shared windows, and tables and payloads beyond 4 GiB. Truncating native read offsets to 32 bits passed the smaller layouts and failed the sparse layout. At each of 63 reads, `EIO` and `ENOSPC` must stop at that request and reach the public editor unchanged. `EINTR` must retry the same interval and allow the edit to finish. [Read effects](../proof/object_elf.rs) · [Positioned trace](../nix/tests/producer_effects.py)
- **ELF reservation failure.** Returning `InvalidData` after a failed reservation fails both the Kani artifact read and the Linux editor fixture. The Linux trace checks that every injected reservation failure stops before the corresponding read and preserves the bytes and seek position. [Allocation check](../proof/elf_allocation.rs) · [Editor trace](../nix/tests/producer_effects.py)
- **Native ELF table extents.** Adding one program header to the native adapter's reported extent failed the symbolic image harness. [Native adapter](../src/artifact/object_elf.rs) · [Image harness](../proof/object_elf.rs)
- **ELF identification and version.** Changing the header request to byte one or inserting a duplicate request at zero failed Verus. Calling the version predicate twice failed the proof of its observation. Moving the section-table lookup before the version callback while preserving the returned error failed the Kani order assertion. [Admission proof](../proof/elf_wire_admission.rs) · [Public admission harness](../proof/object_elf.rs)
- **ELF typed reads and admission order.** Shifting the locked typed read by one byte or using a fixed 64-byte width for every typed slice failed Verus. So did prepending the name-index request, adding a count request for an absent program table, or continuing to the program count after a name-index failure. A claimed disk errno on a retained interval failed the cache correspondence theorem. [Typed reads](../proof/elf_typed_reads.rs) · [Driver](../src/artifact/table_driver.rs) · [Trace and cache projection](../proof/elf_wire_tables.rs)
- **Composed ELF table admission.** Disposable Verus comparisons establish equality with the previous result, logical requests and version-predicate observation for arbitrary modeled inputs. A duplicate program-count observation fails the driver contract. Shifting a table request fails the pinned methods' contracts and the permitted-interval proof. The all-feature Rust macro expansion is identical before and after the rewrite. [Admission law](../src/artifact/table_driver.rs) · [Pinned table methods](../proof/elf_wire_tables.rs)
- **ELF error categories.** The wire model erases private parser messages and retains the caller's distinct diagnostics and exact positioned failure. Substituting errno 5 for the observed read cause fails the read-failure identity postcondition. Classifying an unsupported version as malformed fails the version diagnostic contract. The admission theorem derives the edits and identifies admitted rows in the original image. [Table refinement](../proof/elf_wire_tables.rs) · [Admission and edit](../proof/elf_wire_admission.rs)
- **Public file-backed ELF admission.** Adding a repeated request to the public receipt without issuing it failed the observation proof. The receipt derives its ordered requests, table locations and physical windows from the starting descriptor image, supplied version policy and the actual failed miss, if one occurs. [Public admission refinement](../proof/elf_wire_admission.rs)
- **ELF table and row origins.** Reading the program table at the section offset or omitting the program count and offset consistency check failed Verus. Ignoring the declared name index, changing a payload size to its offset, or changing the null-row and empty-table rules also failed Verus. Shortening the native name-search window by one byte failed Kani's operand check. [Table proof](../proof/elf_wire_tables.rs) · [Row proof](../proof/elf_wire_rows.rs) · [Native name harness](../proof/object_elf.rs)
- **Public ELF header coordinates.** Giving the shipping adapter the program offset as its declared section offset preserves the pinned parser result and fails the public header observation law. The extracted adapter keeps its original read cause, byte-order diagnostic and both distinct offsets. [Header proof](../proof/elf_wire_admission.rs) · [Source connection](../nix/elf-editor.nix)
- **ELF program extent.** The earlier editor ran out of address space when it loaded a sparse 224 MB program table to obtain its count. The editor now protects the entire declared interval and validates the stride while issuing no read for the program entries. Removing the stride and image-bound checks failed the independent image law even though the generated spec and executable still agreed. [Table refinement](../proof/elf_wire_tables.rs) · [Resource-limited fixture](../nix/tests/producer_effects.py)
- **Shipping ELF table and name adapters.** Discarding the result of the production section or string-table call preserves the read and fails the returned-window law. Flipping one bit of the production name index, negating the selected row's compression check, or shortening the native name-search bound also fails Verus. [Adapter extraction](../nix/elf-editor.nix) · [Table refinement](../proof/elf_wire_tables.rs) · [Name refinement](../proof/elf_wire_rows.rs)
- **Shipping ELF diagnostic labels.** Changing the malformed-input, unsupported-version, compressed-name or compressed-payload message while retaining the constructor kind fails Verus. [Diagnostic refinement](../proof/elf_wire_tables.rs)
- **Shipping ELF cache and row dispatch.** Writing `None` after a positioned read fails the retained-prefix law even though the read call still returns the same status. Replacing the shipping row adapter with an immediate empty result fails its observation law. [Cache refinement](../proof/elf_wire_admission.rs) · [Row refinement](../proof/elf_wire_rows.rs)
- **Pinned ELF scalar and name leaves.** After updating disposable source hashes, Verus rejected using the program offset for the section offset, the row size for the payload offset, the ELF32 class for ELF64, the big-endian conversion for a little-endian read, and the name table start as its end. [Locked extraction](../nix/proof.nix) · [Wire and name refinement](../proof/elf_wire_rows.rs)
- **ELF metadata cache.** Swapping read operands, discarding the read error, returning the enclosing block, allowing an empty read beyond EOF, or recording the wrong origin each failed Verus. Continuing the cache schedule after its first failed miss also failed verification. Kani checks that a pending native errno prevents another read and takes priority over either parser outcome. Corrupting the native `OnceCell` storage failed the fixture that retains a borrowed slice through later fills. [Shared cache](../src/artifact/metadata_cache.rs) · [Proof and native fixture](../proof/elf_metadata_cache.rs) · [Native latch harness](../proof/object_elf.rs)
- **Cache-to-reader refinement.** Weakening the loader contract to accept a short success, dropping the capacity bound, or letting the parser's success take precedence over a saved read error each failed Verus. [Cache and error path](../src/artifact/metadata_cache.rs) · [Byte-reader refinement](../proof/elf_metadata_cache.rs)
- **File-backed typed borrow identity.** Returning an equally spelled program row from the start of a retained block preserved its bytes and length. The file-backed Kani harness failed on the borrowed address. [Native typed-read harness](../proof/object_elf.rs)
- **Exact typed window and POD casts.** Substituting an empty byte borrow for the returned table window failed Verus. In the pinned POD bodies, a wrong tail offset, unchecked extent multiplication and a reversed alignment check also failed. Rebuilding the cast operand from a null pointer at the same numeric address failed only the provenance obligation. Kani separately checks the native reference and tail addresses. [Window proof](../proof/elf_wire_tables.rs) · [POD proof](../proof/elf_typed_reads.rs) · [Native harness](../proof/elf_pod.rs)
- **Cache request receipts.** Recording the image prefix in place of the bytes actually returned for a nonzero offset failed Verus. Counting a failed load as retained bytes or treating a hit as another load failed both the generic schedule and the live cache proof. Replacing the original failure with unexpected EOF also failed. A native Kani check with multiple equal-content allocations rejects cloning the vector inserted on a miss or returning the start of a covering allocation for an interior hit. [Cache schedule](../proof/elf_metadata_cache.rs) · [Native cache step](../proof/object_elf.rs)
- **Derived cache load order.** The retained block coordinates and optional terminal error determine the attempted loads. Omitting the syscall and allocator checkpoint for the failed load still fails the composed proof. The all-feature Rust macro expansion is identical before and after removing the separate ghost list of attempts. [Cache model](../proof/elf_metadata_cache.rs) · [Live composition](../proof/elf_wire_admission.rs)
- **Composed cache load effects.** Verus checked both directions of equivalence between the old checkpoint sequence and the composed exact read effects for arbitrary modeled load histories. Dropping the failed miss from the load order or reporting its error at the first logical request failed verification. The all-feature Rust macro expansion is identical. [Live composition](../proof/elf_wire_admission.rs) · [Shared cache contract](../src/artifact/metadata_cache.rs)
- **Metadata and payload composition.** Replacing the returned metadata error or issuing a payload read after metadata rejection failed Verus. [Editor composition](../proof/elf_wire_admission.rs)
- **ELF edit planning.** Disabling the overlap rejection failed the plan correspondence and disjointness proofs. Reversing callback ranges failed the visit-order and edit contracts. A native regression checks that an earlier matching compressed row determines the diagnostic even when a later row has an invalid name. In a separate comparison on 16,384 generated in-memory layouts, the old and new editors agreed with a pairwise interval oracle and produced identical callbacks. All 78 differences were diagnostics for competing row failures. [Planner](../src/artifact/elf.rs) · [Callback driver](../src/artifact/sections.rs)
- **Exact positioned reads.** With the hash-locked standard-library loop, advancing by one byte after every successful read fails the cursor invariants. Treating an interrupted read as terminal fails the returned-outcome contract. Returning a separate, byte-for-byte copy after a successful read fails the reserved-buffer address condition. [Exact-read proof](../proof/elf_exact_read.rs) · [Source selection](../nix/exact-read.nix)
- **Positioned read adapter.** Substituting the capped count for the caller's original slice length, replacing errno with `EINTR`, dropping the raw byte-transfer relation, and admitting arbitrary syscall histories each failed Verus. [Positioned read adapter](../proof/elf_pread.rs)
- **Exact positioned writes.** Changing the hash-locked loop to discard errno, advance after an interrupted write, or treat an early zero reply as success each failed Verus. After sharing the cursor law, retaining the old slice start while shortening it by the correct count failed the suffix invariant. [Exact-write proof](../proof/artifact_exact_write.rs) · [Shared cursor](../proof/transfers.rs)
- **Positioned I/O operands.** Substituting byte zero for the requested write offset failed the Verus correspondence. Shifting the C harness's observed read pointer by a byte or accessing errno after success failed Kani. [Positioned write adapter](../proof/artifact_pwrite.rs) · [Native ABI harness](../proof/positioned_io.rs)
- **ELF descriptor lifetime.** Duplicating the borrowed descriptor separately for individual reads preserved the byte windows but failed the Linux trace's check that the reads and edit use the original descriptor between its open and close. [Positioned fixture](../nix/tests/producer_effects.py)
- **Descriptor history through ELF admission.** In disposable trials, reserving zero bytes on a cache bypass left the returned bytes intact and broke the no-effect postcondition. Invoking the loader at a hit failed the precondition and the postcondition of the single-traversal cache. Dropping a physical checkpoint or replacing a returned read failure with unexpected EOF also failed verification. [Exact-read proof](../proof/elf_exact_read.rs) · [Admission composition](../proof/elf_wire_admission.rs)
- **Causal ELF admission.** Returning a format error in place of the actual section-table failure or issuing the name-index read twice broke the shared driver proof. Substituting EOF for the actual failed miss also failed with the simplified exact-effect model. Returning a static zero for a zero-valued hit passed the value proof. Kani rejected the changed pointer. [Driver](../src/artifact/table_driver.rs) · [Native pointer harness](../proof/object_elf.rs)
- **ELF cache capacity.** Reducing the original five-slot cache while still reading every table failed the admission theorem that excludes exhaustion. After eliminating the program-entry read, the theorem proves four slots suffice. Replacing a real read error with errno 22 failed the reader's exact reply contract. The Linux fixture reaches all four slots with extended numbering and distinct backing ranges. [Admission](../proof/elf_wire_admission.rs) · [Linux fixture](../nix/tests/producer_effects.py)
- **ELF memory coordinates.** Replacing the start in the pinned Rust range index's successful borrow with zero kept the checked length and failed the Verus address and byte-window contract. Copying an approved payload to the start of the caller's slice failed the exact overwrite proof. [Pinned range source](../nix/elf-editor.nix) · [Public memory refinement](../proof/elf_wire_admission.rs) · [Write](../src/file_bytes.rs)


- **Native caller capture through restore.** Kani checks the constructor, hook selection, query opcode, flag values, signal dispositions, retry attempts and errno handling. Its fixed-arity model receives the slot and value passed to the flag setter. The Linux trace checks the variadic `F_SETFD` call itself. [Harness](../proof/caller_state.rs) · [C model](../proof/caller_state.c) · [Linux trace](../nix/tests/startup_hooks.py)
- **GNU rewrite to launch.** In a disposable projection I kept the files
  and replaced the prepared arguments with an empty vector. Weakening the
  intermediate contract to preserve only the presence of a preparation let
  the old proofs pass. The [child handoff](../proof/response_walker.rs) now
  needs the exact [public report](../src/response/replay.rs) to reconstruct
  the installed argv, so that combination fails. The separate source
  digest also checks the production adapter.
- **Recursive GNU response expansion.** The GNU classifier and replay proof now compare the observed visitor words with an independent recursive model using each occurrence’s file contents. A comparison with compiled Nixpkgs C ran 144 visits and 144 staged rewrites, including repeated opens, nested relative names and raw non-UTF-8 bytes. The library and vendor make different choices for an unreadable `@file`. [Expansion proof](../proof/gnu_expansion.rs)
- **Concurrent publishers and durable success.** Two publishers that both saw an absent pathname used to overwrite one another and both report success. The reservation now selects no-replace rename for that case. The final destination check, rename and directory sync use the same directory handle. Injecting a staged-file sync failure leaves the destination unchanged. Injecting a directory sync error after rename returns that errno with the new file visible. [Publication](../src/output/publication.rs) · [Linux fixture](../nix/tests/producer_effects.py)
- **Missing proof receipts.** Thirteen Kani harnesses in the published suite had assertions and no named cover. The old cover gate could succeed if one silently dropped out of discovery. The inventory now checks harness identity and success in addition to the location and status of covers. Removing each of 32 harnesses from the intermediate receipt set failed the gate, as did a duplicate identifier, a failed result and a cover moved to another harness. [Required outcomes](../nix/kani-cases.json) · [Receipt checker](../nix/kani-results.jq)
- **Archive prefix dispatch.** Verus verifies the pinned GNU, COFF and BSD selection code from the header observations it actually consumes. An EOF probe costs no header read. Reducing the shipping buffer to three headers broke the COFF proof and the native four-header regression. Choosing the wrong table, suppressing a table error and looking up an ordinary member at EOF each failed the corresponding proof. [Source-extracted proof](../proof/archive_admission.rs) · [Archive cases](../src/archive/object_cases.rs)
- **Pinned portable byte search.** Kani exercises the GNU/COFF name reader with arbitrary contents of a 24-byte suffix at alignment +1. Ignoring NUL in the aligned word loop changed the result. Returning bytes from the start of the table preserved lengths and failed the pointer check. Both mutants still reached all four named outcomes. [Search and origin harness](../proof/archive_fields.rs)
- **Public ELF editor.** Kani rejects every possible input of length at most 130 before section projection. A 131-byte witness reaches the projection sentinel. For a separate fixed layout with a nonempty selection, a native exhaustive check compares the full result over every original and replacement byte and both callback choices. [Negative proof](../proof/object_elf.rs) · [Public checks](../src/tests.rs)
- **Original callback bytes.** Without disjoint selected ranges, Verus admits a
  two-visit trace in which the first write changes a byte from zero to one and
  the second callback reads one. The strengthened editor contract ties each
  callback to the entry image. Omitting disjointness then fails the proof.
  [Callback proof](../proof/elf_callbacks.rs)

The packaged publication example accepted the absent destination `out/`
or `out/.` and installed the regular file `out`. In the first case its final
`file_name` call discarded the slash. In the second case `absolute` discarded
the dot. The reservation now rejects either original spelling before
resolving it. The native regression also publishes a basename ending in
three dots, which is an ordinary component.
[Path law](../src/output/reservation.rs) · [Filesystem regression](../src/output/tests.rs)

Substituting the destination parent pathname for the rename basename in the
shared driver and its generated trace failed the independent operand law.
The Linux trace also checks the actual relative basename, no-follow lookup,
no-replace flag, and use of the same directory descriptor through fsync.
[Publication law](../src/output/publication.rs) · [Linux fixture](../nix/tests/producer_effects.py)

## Value and composition laws

| Caller observation | Change the check rejected |
| --- | --- |
| The returned publication state permits exactly the installation histories consistent with the rename and directory-sync replies. | Changing both the return calculation and its generated specification to map a failed rename to `NotPublished` broke the history law and the composed producer theorem. [Publication law](../src/output/publication.rs) · [Whole producer](../proof/lib.rs) |
| A durable installation requires a successful sync after rename on the directory handle used for that rename. | Syncing the staged file at the final step passed the old publication module in isolation. The whole-producer theorem caught it. The revised publication law catches it locally, even with the same change in the generated trace. [Publication law](../src/output/publication.rs) |
| Publication syncs the file it edited before rename. An eligible staged file reaches the editor. | The independent Verus composition rejected renaming before the required observations and skipping the editor after successful preparation. An unrestricted comparison proved the previous and derived trace relations agree. [Protocol](../src/output/publication.rs) · [Caller laws](../proof/lib.rs) |
| A direct edit observes the same file version through the path and opened descriptor, keeps preparation errors distinct from editor errors, and retains the descriptor during cleanup. A close failure leaves the edited pathname in place. | Verus rejected ignoring the changed version or misreporting a preparation error. The Linux trace checks that a write failure reaches lookup and unlink before close and that failing close terminates cleanup. [Protocol](../src/files/direct.rs) · [Caller laws](../proof/lib.rs) · [Linux trace](../nix/tests/producer_effects.py) |
| A direct edit consumes one descriptor owner at close. A successful release ignores stale errno, an interrupted close completes the step, and a reported failure retains its errno. | Retrying the same descriptor after interruption violated the ABI call-count assertion. Treating interruption as an ordinary close failure violated the outcome assertion. [Native proof](../proof/direct_close.rs) · [Linux ABI model](../proof/direct_close.c) |
| A zero wait word authorizes editing only when signal restoration succeeded. | Ignoring failed restoration after a zero exit broke the producer gate's postcondition. The public report retains both observations. [Producer gate](../src/process/producer.rs) · [Report conversion](../proof/producer_runner.rs) |
| The owned session retains the raw wait word and primary supervision error. A stop needs matching signal evidence, and cleanup probes before sending termination. | Verus rejected zero in place of the actual wait word, promotion of a restoration error over the primary error, termination before the probe, and suspension on mismatched evidence. [Supervisor](../src/process/supervision.rs) · [Reaping](../src/process/reap.rs) · [Completion](../src/process/entry.rs) |
| Ordered edits produce the original prefix, both replacements, the intervening bytes and the suffix. This includes two insertions at one index. | Copying a gap of the right length starting at zero broke the byte-value postcondition. Inserting a response path after its target field broke the file-list renderer’s fold. [Editor](../src/byte_edits.rs) · [Renderer](../src/response/paths.rs) · [Client law](../proof/lib.rs) |
| Response splices use original coordinates, and a changed frame cannot relocate after a rejected relative rebase. | Verus rejected shifting a splice by one byte, admitting a rejected rebase, and omitting the required rebase decision. [Replay](../src/response/replay.rs) · [Original spans](../src/response/paths.rs) |
| Hash blanking reaches a state in which the scanner sees no candidate. | Making the implementation **and its rendering specification** emit a Nix base32 digit broke the normal-form proof. [Scanner](../src/nix_store/scan.rs) · [Normalizer](../src/nix_store/blank.rs) |
| Canonical archive bytes reparse to an empty metadata edit plan. | Changing the planner and its specification together to schedule already-canonical fields broke the fixed-point theorem. [Wire proof](../proof/archive_normal_form.rs) |
| A physical archive cursor stops with the callback’s prefix. Planned metadata bytes and inline names retain their original coordinates. | Verus rejected advancing after a break, shifting a planned write by one byte, and treating the first space as the end of an inline name. An unrestricted comparison equated the terminal trajectory projection with the previous stable-image layout. [Cursor](../src/archive/layout.rs) · [Write plan](../src/artifact/metadata.rs) · [Name source](../src/archive/index.rs) |
| Each approved ELF edit remains at its original coordinates on subsequent failure. | Allowing a failed direct write to change unrelated bytes broke preservation of earlier disjoint edits. Returning the last callback’s approval broke the any-approved result law. [Payload contract](../src/artifact/sections.rs) · [Preservation](../proof/elf_callbacks.rs) |
| Joining two encoded path maps composes their lookups with the second map taking precedence. | Changing the empty-entry delimiter in both parser and decoder specification broke the composition law. Taking the first applicable prefix broke the lookup contract. [Wire composition](../src/path_prefix_map/parse.rs) · [Rule composition](../src/path_prefix_map/remap.rs) |
| A successful close-on-exec pass restores the original descriptor table, including after partial enabling, under the stable-table and private-descriptor assumptions. | Allowing a failed restoration in the premise invalidated the full-table equality. [Descriptor law](../src/files/inheritance.rs) |
| An explicit scratch release distinguishes failure before removal from failure during recursive removal. | Reporting a failed removal as an unexamined binding broke the production driver's result contract. [Release proof](../src/scratch/cleanup.rs) |
