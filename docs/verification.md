# Verification

Whole-program composition remains open on AArch64 and x86-64. Verus
checks shared Rust under named contracts. Kani, native fixtures, compiler
MIR and linked-image inspections supply evidence for specific cases.

[Public API index](public-coverage.md) · [Domain laws](design.md#domain-laws) ·
[External effects](io-model.md) · [Open work](#open-connections) ·
[Proof directory](../proof/README.md) · [Run the checks](#build-selection) ·
[Historical studies and measurements](measurements.md)

## Work status and next steps

Start with the shipped path below. Each row connects a law to its production
code, proof and distinguishing evidence. The [external assumptions](#obligations-by-owner)
apply throughout.

* **Execution:** [Entry and execution](#entry-and-execution), [process lifecycle](#process-lifecycle), [producer reports](#producer-report-ownership), [command lifetime](#staged-command-lifetime).
* **Files:** [Inputs and response files](#inputs-and-response-files), [producer and editor](#producer-and-editor), [staged publication](#staged-publication), [outputs and scratch](#outputs-and-scratch-space).
* **Cleanup:** [Editor panic](#editor-panic-and-descriptor-scope), [recursive directory streams](#recursive-directory-stream-ownership).
* **Data and installation:** [Artifacts and byte transforms](#artifact-layout-and-byte-transforms), [arithmetic](#index-and-arithmetic-safety), [adjacent installation](#adjacent-installation).

Prioritize a missing connection when a change to the shipped code can
pass the proof. Check simple forwarding in the compiled caller. For an
effectful step, make the next proof use the preceding observation about
the same child, descriptor or input. Before removing a repeated claim,
check that the remaining evidence covers its full scope, not just the
current callers. The [decision to pause the migration search](architecture-comparison.md#decision-pause-the-migration-search)
leaves the [open connections](#open-connections) below unchanged.

### Producer and editor

[Direct editing](../src/files/edit.rs) uses one record of native effects.
The [public proof](../proof/files/public_producer_direct.rs) relates the sample
before launch, the actual returned report and the second sample on the
same parent. The [version check](../src/files/direct.rs) must accept the
whole version observed through the descriptor. `on_file` keeps the same
open description through admission, callback and any cleanup. `concluded`
relates the callback reply to the primary error, optional cleanup and final
release. The path must stay bound between the last lookup and unlink.
A failed unlink leaves the effect on the name uncertain.

The [earlier comparison](producer-editor.md) retained an additional event
log. Its general theorem about arbitrary implementations of a private
file interface no longer applies. The shared Rust now verifies the driver
for any actor and editor satisfying the native contracts, including
arbitrary returning byte callbacks with the stated preconditions.
The [MIR check](../verification/tests/editor-unwind.py) follows the public
constructor, producer handoff, saved file, editor, full length and report
in both panic modes. It covers the compiled calls joining the verified
operations. It does not prove the OS or the compiler.

Five individual changes to production failed Verus. They accepted
matching inodes with unequal versions, narrowed the length to 32 bits,
unlinked a different file, reversed file and editor retirement on an open
mismatch, or inverted the producer decision. The order and width changes
also failed MIR. The [truncation test](../src/files/generated.rs) caught
the narrowing when the file shrank by exactly 4 GiB. It checks the live
descriptor in the unused editor's destructor.

Both output routes now use [one dispatch](../src/artifact/checked.rs) after
admission. The [native proof](../proof/output/native_publication_io.rs) uses
the descriptor observations to justify the loan or retirement. The MIR
check follows the file and expected length into admission, the returned
length into the editor and the original callback through both branches.
Omitting the expected length failed Verus, MIR and the [changed-length
test](../src/tests.rs). Adding one to the length only at the Rust callback
failed MIR and the same test.

The standalone [constructor](../src/artifact/admission.rs) proves the
same observation law without an expected size. The [file loan](../proof/files/public_producer_direct.rs)
uses that returned descriptor and length under the stable image contract.
A constructor returning zero for every length failed the native ELF
seek-offset test but passed the former Verus root. It now fails the public
postcondition. Skipping the flag test fails the admission law.

The [whole-file proof](../proof/artifact/native_artifact.rs) uses progress of the
individual operations on their observed transfers. Removing the evidence
for resize breaks the proof that a successful replacement has the requested
bytes. The resize contract supplies descriptor identity and the resulting image along with the syscall receipt.

### Staged publication

The [reservation driver](../src/output/reservation.rs) establishes the
[native reservation law](../proof/output/native_reservation.rs) directly from
the working directory sample, the no-follow destination lookup and the
mkdir attempts. The private directory cannot be the destination. Its
prefix gives it a different leading-dot pattern from the basename.
One buffer holds the private path. The borrowed `Path` passed to the
builder and the bytes opened by the [publisher](../src/output/publication.rs)
come from that buffer.

The [producer law](../proof/output/public_publication.rs) checks the production
`produce` function. A failed reservation skips the builder. A builder
failure preserves its effects before the directory closes. After a run,
the [parent's receipt](../proof/process/native_parent.rs) connects that command to
the returned report and descriptor table. Entering publication through
the producer requires a zero wait word and both successful signal
restorations even when the first open fails locally. The caller of
`PendingOutput::publish` takes responsibility for producer completion.
Both [public entry points](../src/output.rs) use `Reserved::publish`.
The previous generic theorems about arbitrary reservation implementations,
command runners and close callbacks are retired. The native contracts still
quantify over the allowed replies and returning builders and editors.

The [publication proof](../proof/output/publication_commit.rs) uses that history
directly. It checks the size, editor result, staged identity and the
lifetime of both open descriptions. Before the final lookup each
publication failure returns `NotPublished`. From that lookup until the parent closes,
`publication_knowledge` derives the possible installation states from
the native replies. The interval excludes the editor’s own
operations. The [public proof](../proof/output/public_publication.rs)
keeps the callback and cleanup results separate. The former theorem about
arbitrary implementations of the private publication trait is retired.
The [filesystem assumptions](io-model.md#staged-output) still apply.

Six separate production edits failed Verus. They treated a failed rename
as a successful installation, hid a failed sync, reversed create-only
mode, accepted the wrong inode, truncated the callback length or inverted
the producer gate. The last two also failed the [compiled checks](../verification/tests/editor-unwind.py).
Dropping the refused editor before directory cleanup failed those checks.
The compiled checks follow the borrowed files and the editor between
functions. They leave the native operations subject to their contracts.

A second set of local controls changed mode to `0777`, chose the
prefix from the parent directory, appended the parent instead of the
basename, misreported the failed builder operation, inverted edit
authorization or discarded the cleanup result. Verus rejected each change.
The [MIR check](../verification/tests/editor-unwind.py) also rejected a
builder given the original destination, early retirement of the refused
editor and inverted authorization. It follows the borrowed path, returned
command and directory owner through the compiled calls in both panic modes.

A separate AArch64 Linux check used the public `PendingOutput` API to
write four bytes at offset 4 GiB in a sparse file. For both create-only and
replacement, injecting `EIO` with strace at rename entry left the target
untouched. Letting the same syscall succeed and changing only its return
register to `-EIO` in GDB left the new inode and the four edited bytes at
the target. Both runs returned `PublicationUnknown`. Changing the reply
of the second successful `fsync` instead returned
`PublishedDurabilityUnknown`. All runs reported successful cleanup.
This one-off comparison simulates lost replies. It cannot establish what
survives a crash.

### Entry and execution

| Law | Production and proof | Distinguishing evidence |
| --- | --- | --- |
| Preserve original Unix argument bytes and select the adjacent executable. A launcher error attempts one diagnostic and returns 1. | [Preparation](../src/process/entry.rs) reads the [argument cursor](../src/process/arguments.rs) and constructs the [Tool](../src/process/tool.rs). The [library](../proof/process/library_entry.rs) and [static](../proof/process/exec_runtime.rs) proofs consume either the standalone lookup or the [launcher partition](../src/process/command_words.rs). Only the error path samples the diagnostic writer. | Verus and the compiled launcher reject dropping argument zero or losing the launcher's diagnostic basename. [Kani](../proof/process/completion_kani.rs) checks callback selection, error identity and status for arbitrary preparation and adapter replies. It rejects skipping the diagnostic. [Traced invocations](../verification/tests/supervision.py) reject a procfs executable lookup for either a valid or an invalid launcher operand. [Compiled launcher](../verification/tests/launcher-entry.rs) exercises a supplied argument zero, non-UTF-8 operands, adapter errors and absent descriptors. |
| The static shim uses the captured caller state. Lookup failure returns 1, overlay failure returns 127, and success replaces the image. | The [static proof](../proof/process/exec_runtime.rs) composes the [startup dispatcher](../src/process/entry.rs), the [public forward proof](../proof/process/public_exec.rs), the [musl literal-path law](../proof/platform/execvp.rs) and [shutdown](../proof/process/static_exit.rs). The startup cut supplies the original active environment pointer and inherited process frame. The [capture proof](../proof/process/native_invocation.rs) computes a byte from the query suffix. The startup contract identifies the later load’s source. | [Linked images](../verification/tests/linked-startup.rs) check capture and the AArch64 call to `Tool::forward`. [Kani](../proof/platform/abi/caller_state.rs) checks the restoration mask under symbolic replies and replacement after repeated saves. [Verus](../src/process/caller_hook.rs) rejects swallowing a non-EBADF flag error. [Native traces](../verification/tests/startup_hooks.py) distinguish a lost argument zero and a restore failure that incorrectly reaches the vendor. |
| Direct exec preserves command settings and hook order. On returning failure it copies the program name before releasing the command and closes its staged files directly. | [Command construction](../src/process/tool.rs), [installed Unix command assembly](../src/process/command_words.rs) and its [byte and hook law](../proof/process/command_runtime.rs), [installed exec return](../src/process/entry.rs), [public exec](../proof/process/public_exec.rs), [libc lookup](../proof/platform/execvp.rs) and [stderr](../proof/platform/native_diagnostic.rs). | Verus rejects changing argument zero or dropping the captured environment before lookup. [GNU and musl fixtures](../verification/tests/exec-lookup.py) distinguish inherited rows during the hook, the override during lookup, and restoration of the original environment pointer on return. [Direct descriptor faults](../verification/tests/descriptor_effects.py) check which slots are inheritable at each failure and the order in which drop closes them. |

[Startup capture](../src/process/caller.rs) reads the suffix of native
queries since entry. For [restoration](../src/process/caller_hook.rs)
the entry table determines the accepted prefix of flag replies. The
[native law](../proof/process/native_invocation.rs) also fixes the failing
request, its errno and whether the signal call occurs. Skipping slot 2
failed the Verus effect and call proofs and the [Kani checks](../proof/platform/abi/caller_state.rs)
for the error and attempted slots. The [C model](../proof/platform/abi/caller_state.c)
checks the command and argument of both descriptor operations. The
[callback entry assumption](io-model.md#startup) still leaves live
dispatch open.

The [installed return path](../src/process/exec.rs) uses the original
error and the program copied from the returned command. [MIR](../verification/tests/editor-unwind.py)
rejects substituting a fresh errno in `Tool::exec` under both panic strategies.
Verus rejects skipping release, inverting the guard, reporting the wrapper
as the program, replacing a NUL error with `EINVAL` or returning 1.

An independent Verus comparison reconstructed the former ordered events
from [the new outcome](../proof/process/public_exec.rs). For the same input,
returned command, failure and diagnostic presence, exactly one sequence
satisfies the former event law. Omitting the error identity or whether a
write was attempted broke uniqueness. The [live process connection](#open-connections)
remains open.

The [setup prefix](../proof/process/child_setup.rs) now applies to both paths.
The [in-place proof](../proof/process/supervised_command.rs) uses the observed task
at entry, after setup, after callbacks and at the end of lookup. An early
failure leaves later states unchanged. Retirement uses the callback interval
returned by [dispatch](../proof/process/native_parent.rs). Local faults that dropped
a caller error, rebuilt it from errno, ignored the environment override or
treated a failed reset as successful all failed Verus. Without the local
error assertion the first fault exhausted the solver budget.

### Process lifecycle

The [Linux adapter](../src/process/linux.rs) passes the owned handle
directly to [waiting](../src/process/waiting.rs) and its Rustix PID to
[forwarding](../src/process/forwarding.rs). [MIR](../verification/tests/editor-unwind.py)
checks the handle and request passed to the common wait driver for all
three modes, and the PID, target and signal number sent to the forwarding
driver. Forcing a process target here fails the compiled
check. Inside the driver, Verus rejects a process send for a group and
a group send for PID 1. The [timing and delivery assumptions](io-model.md#wait-and-delivery-effects)
still apply.

One compiled operand remains unchecked by this inspector. Replacing
`SIGKILL` with `SIGTERM` in the [Linux cleanup adapter](../src/process/linux.rs)
passed the focused Verus checks, the producer harness and the existing
MIR check. The [owned-child test](../src/process/linux/tests.rs) rejected
the change. The [comparison](architecture-comparison.md#5-which-tool-earns-its-cost)
also tested a separate MIR check for the handle and kill operand.

The [group law](design.md#selecting-the-launch-group) applies to the shared
selector. The [comparison](launch-groups.md) records the proof boundary
and the faults each check caught. In particular, [MIR](../verification/tests/editor-unwind.py)
checks the platform-only stream call's actual descriptor and strict
positive test under both panic strategies. Changing either can pass Verus.

The [preparation law](design.md#reporting-child-preparation) also covers
a fork that returns no std `Child` to the caller. The [launch comparison](launch-lifecycle.md)
separates redundant statements from necessary connections between observations.

| Law | Production and proof | Distinguishing evidence |
| --- | --- | --- |
| Reserve missing standard slots and select a group before spawn. Close the terminal probe before probing stderr, stdin and stdout in order. | [Group selection](../src/process/group.rs), [stdio guard and launch cut](../src/process/stdio.rs), [parent composition](../proof/process/native_parent.rs) and [spawn contract](../proof/process/native_pipes.rs). The [terminal actor](../proof/process/native_group.rs) carries the actual std `File` through selection and retirement. The selected group is stored through the installed std setter on the composed command. The [reservation actor](../proof/process/native_stdio_guard.rs) records the raw slot reply and the actual Rustix owner in the guard that determines the fork witness and endpoints. | [Native launch and group cases](../verification/tests/process_lifecycle.py) trace the exact tty flags and interrupted open retry under GNU and musl, then the owning query and close before probing stderr, stdin and stdout, including an `EBADF` reply from the still-vacant stderr slot. They check the raw descriptor number, flag command and zero ABI word. They also observe channel reaping and receiver retirement before reverse-order placeholder closes, plus stdin EOF and output peers. |
| Child preparation installs the selected streams and preserves the high slots remaining after the channel reader closes. Hooks permit exec, return a setup error, or exit without a packet. | [Stream setup](../src/process/stdio.rs), [parent report](../proof/process/native_parent.rs), [move history](../proof/process/native_pipes.rs), [preparation](../proof/process/child_setup.rs) and [paired channel](../proof/process/launch_channel.rs). The [registered Linux closure](../src/process/linux/child_hook.rs) checks the setup law, Rustix calls and exit status under the [registration contract](../proof/platform/std_command.rs). | Verus rejects a redirected target left close-on-exec, a reservation that can leak across exec, a missing link to the fork origin and a registered closure that skips its body. [GNU and musl traces](../verification/tests/process_lifecycle.py) match the child to the parent’s pipe writers, channel reader, hook calls and wait. [Credential](../verification/tests/credential_setup.py) and [environment](../verification/tests/inherited-environment.py) probes exercise the adapter. |
| Save and restore state on the launching thread. Preserve a pending child notification until a receive or disposition change can consume it. | [Signal drivers](../src/process/signals.rs), [effect receipts placed in the raw calling-thread history](../proof/process/native_signals.rs), [fork mask](../proof/platform/fork_mask.rs) and [caller proof](../proof/process/primary.rs). | Verus rejects omitting the optional musl unmask and restoring with `SIG_BLOCK`. [GNU and musl birth traces](../verification/tests/process_lifecycle.py) check continuous fork protection. [Kani](../proof/platform/abi/signal_restore.rs) checks save and restore order. |
| Classify received signals, select the recipient, and suspend or resume in order. Keep the first stop error and report restoration separately. | The [driver's stop decision](../src/process/supervision.rs) uses the owned poll and the delivered request. Routing and the [job law](../proof/process/job.rs) project the current stop from the same wait history. The [installed stop driver](../src/process/signals.rs) satisfies the [ordered stop and reporting law](../proof/process/native_stop.rs). | Verus rejects retaining a stale stop after a continued wait, suspending for mismatched signals and promoting a restoration error ahead of an earlier stop error. [Kani](../proof/platform/abi/signal_restore.rs) checks ABI operands and combined failures. [Terminal jobs](../verification/tests/supervision.py) distinguish recipients and poll-before-continue. |
| Wait on the owned PID and consume at most one terminal word. Preserve the supervision error through cleanup. | The [installed wait driver](../src/process/waiting.rs) checks the Rustix PID, flags, retry policy, status bits and errno. The [Rustix contract](../proof/platform/std_wait.rs) records each attempt. The [wait observer](../proof/process/native_wait.rs) places those replies on the child timeline. [Cleanup](../src/process/reap.rs) composes these results under the [progress contract](io-model.md#wait-and-delivery-effects). The [launch law](../src/process/launch.rs) checks that cleanup against the interval from child admission to the first signal restoration call. | Verus rejects changing the wait PID or request, clearing the core-dump bit, or substituting a different cleanup result at release. [Native faults](../verification/tests/process_lifecycle.py) distinguish interrupted probes from blocking retries and check the kill and wait targets. |
| Keep the primary result and restoration report. A launch error and child exit 127 have distinct reports. Editing requires a zero terminal word and successful restoration. | The [launch law](../src/process/launch.rs) checks the wait result, cleanup and unrestored stop from the returned report against that interval. Its final schedule and signal mask come from the first restoration receipt. The [producer driver](../src/process/producer.rs) and [exit interpreter](../src/process/completion.rs) use that same report. A returning [signal operation](../src/process/linux.rs) has `Infallible` as its termination type. The [signal proof](../proof/process/native_exit_signal.rs) also allows termination at reset, unblock or raise. [Public composition](../proof/process/public_producer.rs) · [CLI proof](../proof/process/report_cli.rs) | [Native reports](../src/process/producer_tests.rs) distinguish the two 127 cases. [Kani](../proof/process/completion_kani.rs) rejects retiring the callback before releasing scratch when restoration fails after exit zero. [Exit harnesses](../proof/platform/abi/exit_status.rs) check re-raise and fallback. Verus rejects raising the signal when it could not be added to the singleton mask. |

The [producer checks](../src/process/producer_tests.rs) run as a standalone
Cargo test target. The supervisor must own signal delivery. Even with
`--test-threads=1`, a native trace showed Rust's harness creating a worker
and the other thread receiving a child notification. The standalone test
checks the process has one thread before starting supervision. It compares
a pre-exec denial with a real exit 127 and checks direct and staged editing,
including failed cleanup.

#### Launch and signal returns

The [launch driver](../src/process/launch.rs) chooses the process group and
duplicates any lease into the final callback. The [Linux parent proof](../proof/process/native_parent.rs)
uses the same session law through command retirement. The
[installed callback](../src/process/linux/child_hook.rs) and the
[forked hook sequence](../proof/process/launch_channel.rs) use the same child
decision law. The [compiled check](../verification/tests/editor-unwind.py)
follows the owner and saved pair into the closure. It checks the edges
from flag setup to registration, the query after successful registration
and the actual parent argument. It rejected
replacing that sample with a constant PID. Verus rejected reversing the
parent comparison, including on the path where restoration must be absent.

[Signal replies](../proof/process/native_signals.rs) come from the thread's
kernel history. The [driver](../src/process/signals.rs) establishes the
exact saved operands, the mask rollback on installation failure and both
results in disposition-then-mask order on normal return. The
[signal harness](../proof/platform/abi/signal_restore.rs) rejected hiding a failed mask
change on both rollback and ordinary return.

The [exit driver](../src/process/completion.rs) checks the returning code
and the [allowed termination prefixes](../proof/process/native_exit_signal.rs).
Delivery during reset or unblock can end the history before a send.
Failure to add the signal to the set precludes both unblock and raise.
A returning mask change, even a failed one, still leads to a raise.
Verus rejected reversing the admission test, forcing a separate process
group and restoring the mask first. At [wrapper entry](../proof/process/completion_kani.rs)
Kani checks that every resource and diagnostic event precedes the first
call in the [Linux signal model](../proof/platform/abi/exit_status.c). Moving propagation
before scratch release failed the counter check. The [signal ABI](io-model.md#signal-abi-and-fork) and the
live child state at callback dispatch remain premises. The
[unwind check](io-model.md#parent-signal-restoration-during-unwinding)
covers Rust cleanup separately.

#### Child release

[Release](../src/process/launch.rs) requires the actual result of
[accounting for the child](../src/process/supervision.rs) on its wait,
delivery and cleanup history. The [Linux observer](../proof/process/native_child.rs)
retains the admission and the independent stop restoration error. A second
phase record is unnecessary. [Routing](../proof/process/routing.rs) uses the
receipt and any required fresh poll. [Cleanup](../src/process/reap.rs)
uses the failed operation, probe and signal reply. An implicit pipe
refusal cannot establish loss of child ownership.

The [job law](../proof/process/job.rs) reads the child's stop and the outstanding
request from the same wait and receipt history. A local comparison proved
both projections equal to the previous history queries, including for
mismatched requests. Keeping such a request failed the comparison and
the production polling proof. The [receipt check](../proof/process/sigwaitinfo.rs)
uses libc constants to check how each delivery changes an arbitrary
pending request and which kernel signals address the group. The [send
proof](../proof/process/native_forward.rs) uses the original number through Rustix
conversion. Replacing it with a fixed signal failed Verus.

Verus rejected substituting a successful exit at release, inverting the
`ECHILD` test, omitting the shared-group continue poll, and unblocking
again instead of reblocking. Reversing the error priorities in
[suspension](../src/process/signals.rs) initially exhausted the solver.
Checking the result against the [first error law](../proof/process/native_stop.rs)
in `stop_result` gives a failing postcondition. The [ABI harness](../proof/process/signal_stop.rs)
independently checks the production adapter with combined failures.

A single [interval property](../src/process/signals.rs) classifies every
stop event. Only the initial disposition change collects the old action.
Every disposition change names the requested signal. Each recorded errno
follows its failing stop syscall. Only stop syscalls, those errno reads,
mask operations and disposition changes are allowed. Substituting a
successful exit at release still fails the precondition. Discarding an
unrestored disposition from the reported outcome fails the launch contract.

The [wait driver](../src/process/waiting.rs) issues one of three requests
on the admitted handle. The [child contract](../src/process/supervision.rs)
uses the same returned status and history for supervision, the single
cleanup probe, and blocking waits. [Cleanup](../src/process/reap.rs)
owns the decision to wait again. Every blocking attempt requires a prior
termination request for that PID with success or `ESRCH`. Only interruptions
and nonterminal statuses may intervene. The [trace-stop test](../src/process/linux/tests.rs)
exercises that distinction with a live child.

Verus rejected retrying a probe, using blocking flags for it, starting
with a blocking wait, ignoring a terminal probe and mistaking a trace
stop for lost ownership. The [MIR check](../verification/tests/editor-unwind.py)
rejected forwarding the events mode in place of the requested mode.

#### Channel observations

The [guard](../src/process/stdio.rs) calls std directly in both builds.
Its [observer](../proof/process/native_pipes.rs) uses the handle or translates
the error from that call. Replacing only errors without an OS error
number by `EACCES` once passed the proof because a fork need never
occur. Requiring the exact [invocation reply](../proof/platform/std_child.rs)
now rejects that change. Substituting a constant errno in the observer
fails `command_returned`. The [native fixture](../verification/tests/contracts.rs)
checks the embedded NUL error, program and arguments.

The [session law](../src/process/launch.rs) covers lease placement and
the parent report together. Its [channel](../proof/process/native_stdio_guard.rs)
is the interval of private events projected from the descriptor history.
The fork supplies the birth, mask and optional paired child observation.
Pairing by PID alone fails `reported_child`. Pipe object identity still
needs a separate allocation observation.

[`installed_command`](../proof/process/launch_channel.rs) starts from the
returned parent report and a child observation on its last channel.
For successful replacement it needs the same birth and endpoints, the
post-close table, the ordered preparation replies, the hook frame and
the exec observation. [`admitted_streams` and `routed_streams`](../proof/process/native_pipes.rs)
derive what exec would inherit from each standard slot at the first hook.
The proof recovers the directory operation and group after preparation, the
installed bindings for built-in hooks, the private writer’s exec
disposition and supervision of that child. Arbitrary callbacks can change
bindings. Keeping the channel reader in the first table or ignoring a
nonzero group breaks the proof.

[`failed_preparation`](../proof/process/launch_channel.rs) starts from the
[parent report](../proof/process/native_parent.rs), the associated child path
and the [native setup prefix](../proof/process/child_setup.rs) for the same fork.
It identifies the failing operation, proves that the reader is gone and
the writer survives preparation, and follows a delivered error through
the wait and public report. A failed send permits supervision on EOF.
Verus rejects matching forks by PID alone, changing the failed step,
changing the packet, or accepting a wait for another PID.

The [GNU and musl fixture](../verification/tests/credential_setup.py)
injects failures in the stdin move, `setgid`, `setgroups`, `setuid`,
`chdir` and `setpgid`. It also fails the error write after a group
failure. These cases distinguish a returned launch errno from the raw
abort status observed after EOF. [MIR](../verification/tests/editor-unwind.py)
checks the installed command operand at guard entry and spawn, and the
placeholder drop under both panic strategies.

### Producer report ownership

[Producer completion](../src/process/producer.rs) borrows the report to
decide whether to edit. Verus checks that the raw wait word is zero and both
restorations succeeded exactly when the decision permits editing. Removing
the restoration check allows an invalid edit after a successful child exit.
[Kani](../proof/process/producer_runner.rs) supplies a typed report at the launch
boundary and checks the entire returned report, the diagnostic and the
decision. Setup may have a rollback. Later outcomes require both restoration
attempts. Error tags are independent of their numbers, so even `Err(0)`
blocks an edit after a zero wait word. A boxed primary must retain its
allocation. This harness substitutes the launch reply. The [launch
proof](../src/process/launch.rs) checks how that reply arises. Kani rejected
swapping the restoration results, turning a failed kill into lost ownership
and replacing the boxed primary with a fresh error of the same kind.

The [silent launch proof](../proof/process/native_parent.rs) establishes that
an authorized report comes from a reaped zero status and two successful
restoration calls. The [direct edit proof](../proof/files/public_producer_direct.rs)
uses that implication without expanding the launch relation. Hiding the
relation alone failed the proof. A report with no restoration attempts
could have no recorded restoration error. The [producer report
measurements](measurements.md#producer-report-ownership) show how proving the
implication at launch reduced solver work in the direct edit proof.

The [direct driver](../src/files/edit.rs) and [staged driver](../src/output/reservation.rs)
hold no scratch lease. Both drop the admitted report before editing and
return the complete report on refusal. The [direct proof](../proof/files/public_producer_direct.rs)
starts at the first lookup. Preflight rejection retires the editor before the
command without starting supervision. Producer refusal discards the editor
without a second lookup. The [staged proof](../proof/output/public_publication.rs)
preserves the report and the cleanup result separately. On refusal, directory
close precedes editor drop, then staged path drop, even if close unwinds.
Publication retires an unused editor before directory close.

The [CLI](../src/process/producer.rs) releases scratch before invoking
or dropping the callback on every outcome. The [native proof](../proof/process/native_completion.rs)
carries the caller state returned by that release into the selected action.
The report stays live until both effects finish. A [Linux fixture](../verification/tests/process_lifecycle.py)
renames a surviving directory from a captured destructor on wrapper and
child errors. [MIR checks](../verification/tests/editor-unwind.py) track
the original command, receipt, scratch and callback through normal and
unwind edges. They also check that direct and staged producers call
`run_command` with the original command and no lease.

### Staged command lifetime

[Command construction](../proof/process/native_pipes.rs), [dispatch](../proof/process/native_parent.rs)
and [retirement](../proof/process/command_drop.rs) use the same action positions.
A launch can append one private file action. The saved signal setup is
separate, so both execution paths visit the whole list. The
[producer proof](../proof/process/public_producer.rs) uses the retiring command's
fork fields to establish the original owners' bindings at fork.

The [lease test](../verification/tests/contracts.rs) checks a low slot
and a high slot rebound in the child. Borrowing the high slot passed
ordinary launches but inherited the wrong file after replacement.
Leaving close-on-exec set on the duplicate failed both this test and
the [callback proof](../src/process/linux/child_hook.rs). The proof
uses the same flag pass law for one File and a batch. Identifying the
live child observations at dispatch still relies on the
[std and platform contracts](io-model.md#retiring-a-batch).

The [prepared command](../src/process/command_words.rs) transfers its
file vector into an immutable closure. [MIR](../verification/tests/editor-unwind.py)
checks which command receives that closure, that it captures the original
vector and that it returns the result of enabling those files.
The [flag pass](../src/files/inheritance.rs) establishes the first error,
successful prefix and unchanged unrelated bindings. A failed raw exec
can leave files inheritable until the caller drops the command.

The [descriptor table](../src/files/inheritance.rs) is the last state of
the [native history](../proof/output/native_commit.rs). A flag write must retain
the open description and its directory binding. Clearing the binding in
the native update failed the [flag refinement](../proof/files/response_stage.rs).
The [batch proof](../proof/process/command_drop.rs) derives the net removal from
the ordered close replies for both staged files and command captures.
Excluding the first close from the premise broke the induction and the
proof for a private duplicate.

The [retirement proof](../proof/process/command_drop.rs) uses the same ordered
captures and the native descriptor history. Each vector contributes one
close per owner, including after partial or skipped setup. An opaque
destructor can stop the sequence. A borrowed original must survive the
entire sequence. Its fresh copy need only survive the earlier captures.
Both conclusions require the relevant caller destructors to preserve
that binding. [Rust drop and Linux close assumptions](io-model.md#retiring-a-batch)
include exclusive access and consumption of live descriptors.

[Native tests](../src/process/tests.rs) check repeated launch and independent
command retirement. The [prepared command test](../src/process/invocation.rs)
keeps the original inode alive and checks device and inode after drop.
The [descriptor fault trace](../verification/tests/descriptor_effects.py)
injects failure at each of three enable calls. It checks the exact errno,
pre-drop flags and close order, including the absence of later flag writes.
The [bounded closure check](../proof/process/command_hook.rs) constructs three real
Rust File owners, models flag replies and intercepts OwnedFd destruction.
It checks the same order, exact error and the uncalled case. Reversing
only the staged closes failed Kani and the native trace. Swapping the
stdin and stderr drops failed Verus at the ordered stream close.

The [Unix builder](../src/process/command_words.rs) selects the current or
replacement arguments and the corresponding owners. Its verified loop
connects the iterator's yielded words to the stored bytes and sticky NUL
flag on the same command. Both launch paths consume that observation.
[MIR](../verification/tests/editor-unwind.py) checks each public call,
including the original caller snapshot and the iterator returned by
conversion, and checks registration after restoration and before iteration.
Sampling after conversion failed both panic strategies and the
[side-effecting iterator test](../src/process/invocation.rs). Moving the registration
before restoration or to a different command fails this check. Verus rejects
discarding the new lease during registration. The [duplication contract](../src/files/open.rs)
and [descriptor history](../proof/files/response_stage.rs) apply to the same
file type across scratch acquisition, input preparation and launch.

### Inputs and response files

The [response ownership comparison](architecture-comparison.md#response-file-ownership)
separates preservation of argument bytes from the first callback's use
of the original allocation. The [first-edit test](../src/response/tests.rs)
distinguishes an eager copy even when the byte-level proof succeeds.

| Law | Production and proof | Distinguishing evidence |
| --- | --- | --- |
| Resolve Unix bytes lexically. Only relative nonempty input samples cwd, and its failure preserves the errno. | [Shared std call](../src/unix_path.rs), [observed CWD sample](../src/unix_path.rs) and [original error projection](../proof/response/response_walker.rs) under the [Unix path contract](io-model.md#unix-path-coordinates). | [Pinned lexical cases](../verification/tests/contracts.rs) distinguish root and component spellings. [Native response test](../src/response/tests.rs) checks the empty spelling's exact error. |
| Resolve a cwd alias by followed device and inode using one environment snapshot. | [Remapping](../src/path_prefix_map/remap.rs), [native paths](../proof/files/public_files.rs) and [snapshot](../proof/files/public_values_environment.rs). | [Cwd cases](../src/path_prefix_map.rs) distinguish path spelling from followed identity. |
| Admit a regular input on its opened descriptor, respect the budget and charge bytes before decoding. | The [public walk](../src/response/walker.rs) initializes both limits. The [loader](../src/response/load.rs) takes its resolution policy from the same grammar as the traversal. The [read driver](../src/files/read_budget.rs) borrows the [walker's](../proof/response/response_walker.rs) descriptor history for each lookup, open, metadata sample and close. The [native proof](../proof/files/response_open.rs) relates the opened description to the [File](../src/files/regular_file.rs) used for both seeks and the [capped collection](../proof/files/response_take.rs). The [File contracts](io-model.md#file-reads) cover returning operations. | Verus rejects disabling symlink following and changing the measurement offset. Local faults also failed for opening after a nonregular lookup, returning the version from the path, omitting retirement and rebuilding an embedded-NUL error with the same errno. The [GNU response traces](../verification/tests/response.py) check both seek operands and the slot, distinguish a positive EOF probe from a synthetic end at zero cap, and check failure after a consumed prefix. |
| Release the input before running or discarding the staged rewrite editor. Store only a replacement the editor supplied. | Verus checks [`InputFiles::stage_rewrite`](../src/files/inputs.rs) itself. The [rewrite law](../proof/files/public_files.rs) composes the [public read](../src/files/read_budget.rs) and [registration](../src/files/staged.rs) at the descriptor table left by the returning editor or unused capture. As before, user code may change other slots but must preserve the live owners. | The [one-slot test](../verification/tests/descriptor_effects.py) lets the editor occupy the released input slot. Creation must fail with `EMFILE` while the editor’s file stays usable. Holding the input instead fails the editor. [MIR](../verification/tests/editor-unwind.py) checks the budget, editor and pending drops on panic. [Public tests](../src/files.rs) distinguish read failure, unchanged input, editor error and substitution of the original bytes. |
| Admit each word through the first refusal. A successful registration names the new owner, which holds the requested bytes above stderr. Reserve keeps a separate writer. | Verus checks [`anonymous_file`, `InputFiles::stage` and `reserve`](../src/files/staged.rs) against [native observations](../proof/files/response_stage.rs). The [response walker](../src/response/walker.rs) calls the same `stage` as the public rewrite. Registration establishes the final slots and preservation of all previous bindings at every step. The [installed operations](../src/files/open.rs) record creation, writes and relocation on the [walker's](../proof/response/response_walker.rs) descriptor history. [Callback and reopen assumptions](io-model.md#response-files) · [Private file assumptions](io-model.md#anonymous-input-failures) | Verus rejects changing the [GNU name](../src/response/bounds.rs), writing at offset one, raising the duplication minimum above three or retaining stderr. [MIR](../verification/tests/editor-unwind.py) rejects passing empty contents from [`InputFiles::stage`](../src/files/staged.rs) and omitting `MFD_CLOEXEC`. [Kani](../proof/response/response_storage.rs) distinguishes equal words by occurrence. It and the [native traces](../verification/tests/descriptor_effects.py) check low-slot relocation. The [reservation test](../src/files.rs) checks the path, distinct descriptors, shared offset, close-on-exec flags and contents after writer release. |
| Preserve earlier bindings and release a failed candidate. Report the first failed operation with its original error and the effects of a partial write. | The [failure law](../src/files/staged.rs) and [native history](../proof/files/response_stage.rs) identify the attempted close, the acknowledged prefix and the failed request. The individual operations alone imply restoration; the failure theorem does not assume it. [Positioned writes](../proof/artifact/artifact_exact_write.rs) | Verus rejects skipping a close in a batch or losing the failed candidate's close observation. [Kani](../proof/response/response_storage.rs) checks interrupted creation without a candidate and interrupted duplication with a filled candidate. Neither call retries. [Write faults](../verification/tests/response.py) distinguish short writes, zero progress and interruption. [Descriptor traces](../verification/tests/descriptor_effects.py) check candidate release. |
| Walk each occurrence through the first error or stop. Distinguish a stop from unchanged completion. Without a replacement the walk neither stages nor receives files. | The [walker](../src/response/walker.rs) classifies the unedited suffix with its source path. It takes replacement files in order before validation. Verus proves the first argv splice from the two surviving slices and the replacement, then proves a single slot update for owned words. [MIR](../verification/tests/editor-unwind.py) checks the original closure, typed word, files and prepared result. Verus checks [completed or cut intervals](../src/response/chronology.rs) of one reply ledger. Each field contributes a [splice](../src/response/chronology.rs) to its own group. Closing the group updates only its final slot. [Returning callback contract](io-model.md#response-files) · [Walker proof](../proof/response/response_walker.rs) | Verus rejects keeping the old word after a replacement, skipping a callback, misclassifying a group error or validating only part of the replacement. [Native tests](../src/response/tests.rs) check both allocation identities on a first edit at each position, repeated paths and editor-before-owner release. [Kani](../proof/response/response_owners.rs) distinguishes stopping from unchanged completion and checks the transferred owners. |
| Deliver the classifier's typed value. Stage the completed, changed replay of the child just read. | [Shared traversal](../src/response/include.rs), [child staging](../src/response/walker.rs) and [callback trace](../proof/response/response_walker.rs). [MIR](../verification/tests/editor-unwind.py) checks that staging receives the child's completed words, syntax and owner batch. The stage reply carries the bytes supplied to storage and the registered owner’s slot and description. The same receipt drives the traversal and the reopen law. | Verus rejects a substitute with equal projected bytes and an unchanged return after a successful child edit. Shared references compare by referent value in the [Verus type model](https://verus-lang.github.io/verus/guide/reference-types.html#shared-reference-t). |
| GNU callbacks deliver the original expansion or its exact prefix at a cut. After unchanged or edited completion, the child expands the accepted arguments at the native depth under the [reopen contract](io-model.md#response-files). | One [reference expansion](../proof/response/gnu_expansion.rs) follows the same group and child cuts as the [shared walk](../src/response/walker.rs). The [launch proofs](../proof/response/response_walker.rs) bind staged images to the installed descriptors after direct replacement or a supervised launch, excluding shell fallback. | [Native tests](../src/response/tests.rs) stop at every callback in a nested expansion. [GNU](../verification/tests/response.py) checks original argv without staging, the vendor attempt limit and replay through procfs. [Clang](../verification/tests/clang_config.py) checks its config syntax. |
| Preserve each original `io::Error`. Read and rewrite conversions keep it intact or box a structural refusal. Response conversion boxes the full failure with the correct category. | [Read](../src/files/read_error.rs), [rewrite](../src/files/inputs.rs) and [response](../src/response/issue.rs) conversions use the [standard error contract](../proof/response/response_diagnostic.rs). The [walk proof](../proof/response/response_walker.rs) uses the same error as the original file, grammar or editor operation. | Verus rejects relabeling a read error, changing the category or boxing an OS error again. [MIR](../verification/tests/editor-unwind.py) and [native downcasts](../src/response/tests.rs) reject replacing the response payload with its message. [Rewrite tests](../src/files.rs) check identity and errno. |
| Report the failing operation, word and emitted prefix. Stop on formatter failure. | [Diagnostic rendering](../proof/response/response_diagnostic.rs) and [path formatting](../proof/platform/quoted_path.rs) describe the writer under the [formatting contract](io-model.md#response-files). | [Native tests](../src/response/tests.rs) interrupt the public diagnostic at every byte of a message containing malformed UTF-8, multibyte characters and escapes. A failed prefix prevents the cause formatter from running. |

Verus checks the actual [default limits](../src/response/replay.rs) of
15 levels and 64 MiB. It also checks the [empty owner list](../src/files/staged.rs)
used by the walker, word replacement and unprepared commands. Adding one
byte when assembling `Limits::default()` used to pass verification because
the proof stopped at a tuple. The same change now fails the public method's
postcondition.

The [public walk](../src/response/walker.rs) constructs the root, calls
the [recursive traversal](../src/response/include.rs) and delivers the
result. Verus checks this body against `walked` in the [native
proof](../proof/response/response_walker.rs). The walker records the original
arguments, storage, budget and editor. Each step uses the preceding
observation on that walk. [Replay](../src/response/replay.rs) reads the
ordered replies directly. Initializing the remaining budget to zero
fails the entry check even with an empty history. The public and verified paths use
the same classifier suffix, input bytes, cursor, editor call and load.
The [GNU methods](../src/response/gnu.rs) include the default field
operations. Other grammars must satisfy the [syntax laws](../src/response.rs).

At `5dda1ed` the focused Verus modules still passed with three simultaneous
production changes. The initial byte budget was zero, the classifier
received the whole file at every index, and the field scanner always
started at zero. On the shared path these failed the root readiness
condition, the suffix assertion and the scan relation respectively.
Discarding transferred files also failed the edit postcondition. These
were local controls. The [MIR checks](../verification/tests/editor-unwind.py)
cover the original borrowed argv, frame and walker cleanup on unwind,
the editor reborrow, the staged label and encoder captures. The
[owner harness](../proof/response/response_owners.rs) rules out includes in its
two-word fixture. The [load harness](../proof/response/response_loader.rs)
uses two read replies and rejects any stage before its early stop.
The [storage harness](../proof/response/response_storage.rs) runs the walker's
stage on a completed child with injected descriptor operations.

The [walker's trace](../proof/response/response_walker.rs) starts with the supplied
arguments, byte limit, editor and storage. Each native transition uses
the preceding editor, storage, owners and remaining bytes. The first
failure is the last action's result or a structural refusal at that prefix.
The [order law](../src/response/replay.rs) takes just the original words,
depth, replies and result. The recorded read supplies the child's input.
Distinct [occurrence keys](../src/response/observations.rs) exclude an
earlier read at the same address. The native proof establishes
ownership and encoding at the step that observes a reply. This includes
callback transfers before failed validation, and the absence of both
staging attempts and retained owners on any prefix without replacements.
The [external contracts](io-model.md#response-files) still cover returning
user code, destructors and the stability of bytes reopened through procfs.

The [loader](../src/response/load.rs) pairs the result with directory samples
and the last parser call reached. A preparation call retains both word
lists, including any mutation before an error. The [native proof](../proof/response/response_walker.rs)
ties the bytes to the closed reader, the charge and both grammar replies.
Verus rejects reporting the original words as the post-call list. Returning
success on a preparation error also fails the [charged-read test](../src/response/tests.rs).

The [interval law](../src/response/chronology.rs) checks the updated argv
after each group. [Field edits](../src/response/include.rs) use the
[original coordinates](../src/byte_edits.rs). The parent combines any
staged path with the [rebasing rule](../src/unix_path.rs). A [native test](../src/response/tests.rs)
checks all 16 edit subsets of four occurrences both in separate words
and in a list with empty fields. It checks callback order, the exact
spellings, owner order and staged contents, including an identical-byte
replacement. Counting a rebase as an edit or preferring it to a staged
path fails both Verus and this test. Forgetting a refused rebase fails the
frame invariant and the test for an unspellable list path.

The [structural error law](../src/response/replay.rs) and the
[native test](../src/response/tests.rs) `include_failures_do_not_blame_the_parent`
distinguish the target refused at the depth limit (after any file-relative
rebase) from an unrepresentable staged path (no source). The enclosing
file is not the error path in either case.

The [GNU proof](../proof/response/gnu_expansion.rs) interprets those same intervals
using the [GNU grammar](../src/response/gnu.rs) and its [reply laws](../proof/response/response_walker.rs).
It compares callbacks with every defined reference expansion consistent
with the original reads and supplies a finite witness. For either result
of a completed walk, each unstaged occurrence must still yield its original contents.
An installed stage must reopen on its own descriptor and yield the
encoded words for that child. The generic loops carry no GNU invariant.

Verus rejected letting any stage discharge a read in another occurrence,
omitting the unchanged child's result and dropping the separation between
completed groups. Ignoring a staged edit in the field loop broke its
history invariant and the [repeated-include test](../src/response/tests.rs).

The [field loop](../src/response/include.rs) records the original operand and
cursor at the parser call. `child_visit` in the [interval law](../src/response/chronology.rs)
relates that field to its own read, prepared words and return. This replaces
searching the earlier ledger for a possible start of staging. A refusal to
rebase is local to the frame. Resetting it or forgetting an earlier edit
when rebasing a later field fails the field invariant and respectively
`validates_relative_list_rebases_only_when_replaying` or
`replay_paths_follow_each_occurrence_and_edit` in the [native suite](../src/response/tests.rs).
The [MIR check](../verification/tests/editor-unwind.py) follows the moved
frame through grouping, editing and descent; an extra pending allocation
across the editor call changes the expected unwind sequence.

For a completed GNU walk, `direct_rewrites` uses
[`prepared_forward`](../proof/process/public_exec.rs) and `child_rewrites` uses
`prepared_install`. Both supply [`installed_walk`](../proof/response/response_walker.rs)
with the actual installed words and the binding of every retained owner.
`completed_selection` relates the [builder's choice](../src/process/tool.rs)
to the walk. Only `None` requires the tool's current arguments to match
the walked bytes. It selects those arguments and no owners. `Some` supplies
both independently. Removing that equality or selecting an empty argv fails
the lemma. Discarding the current arguments in the [builder](../src/process/command_words.rs)
fails its postcondition. The [GNU fixture](../verification/tests/response.py)
checks both reads before exec, absence of staging, original `@outer` and
archive bytes. Flattening argv or skipping the walk produced the right
archive but failed the argument or read check respectively.

Omitting the final owner from that premise fails the precondition of
[`installed_rewrite`](../proof/response/gnu_expansion.rs). Dropping it in the
[command builder](../src/process/command_words.rs) fails its postcondition
and [nested GNU replay](../verification/tests/response.py). Shell fallback
installs different argv. The launch proofs assume the [reopen and stability
conditions](io-model.md#response-files); they do not prove vendor behavior
or the choice of command by an arbitrary adapter.

### Outputs and scratch space

| Law | Production and proof | Distinguishing evidence |
| --- | --- | --- |
| Direct edit requires a new or changed, singly linked regular file matching the sampled entry. Cleanup rechecks identity and preserves the primary error. A rejection before artifact admission drops any opened file before the unused editor. | The [direct driver](../src/files/edit.rs) checks the exact result and cleanup prefix. [Native open and status](../proof/files/native_direct_output.rs) and the [producer proof](../proof/files/public_producer_direct.rs) carry the actual opened `File` through cleanup and release its open description. | Verus rejects admission on inode equality alone when the version changed. [Producer effects](../verification/tests/producer_effects.py) distinguish editor, unlink and late close errors. [Kani](../proof/files/direct_close.rs) checks close results. [MIR](../verification/tests/editor-unwind.py) rejects reversing the pre-admission file and editor drops. [Rust tests](../src/files/generated.rs) check typed errors and diagnostics. |
| Use the held descriptor for file status and preserve the directory, spelling and follow mode for pathname status. | [Installed metadata](../src/file_identity.rs) records both Rustix calls on the [shared native history](../proof/output/native_publication_io.rs). | Verus rejects changing the actual follow flag. [Kani direct status](../proof/files/native_direct.rs) rejects swapping device and inode and checks the other version fields. [Kani destination lookup](../proof/output/native_publication.rs) checks the directory, name, flags and distinct replies. |
| Preserve the borrowed descriptor across the metadata and flag checks. Reject a changed length before invoking the editor. | [Artifact admission](../src/artifact/admission.rs) composes actual metadata and [`F_GETFL`](../src/artifact/positioned_file.rs) on the same [descriptor history](../proof/output/native_publication_io.rs). | Verus rejects dropping the length check or testing a different status bit. [Rust tests](../src/tests.rs) distinguish a size change or a change to append mode through an alias. |
| Publish after producer and editor admission. Use the coordinates captured at reservation. Preserve the meaning of sync and rename replies, including uncertainty. | [Reservation](../src/output/reservation.rs) captures the coordinates. The [publication driver](../src/output/publication.rs) checks the [native history](../proof/output/publication_commit.rs), from file admission through reverse-order retirement. | [Verus and MIR controls](#staged-publication) distinguish incorrect reports, operands and lifetimes. [Native faults](../verification/tests/producer_effects.py) and [Kani](../proof/output/native_publication.rs) distinguish pre-rename failure, unknown rename and unknown durability. |
| Retire the reserved directory after the preceding publication or caller effects. Keep the original cleanup result and any partially removed subtree. | [Installed TempDir close](../src/output/directory.rs) consumes the real owner. [Reservation cleanup](../proof/output/native_reservation.rs) projects its returning observation onto the same native history, preserving prior slots. Implicit rollback uses the [pinned Drop contract](io-model.md#staged-output). | Verus rejects replacing a cleanup error with success. [Producer effects](../verification/tests/producer_effects.py) distinguish descriptor retirement before recursive removal. |
| A scratch lease binds the resolved path, lock and marker. Release rechecks the binding and reports the first removal failure. | [Acquisition](../src/scratch/acquire.rs), [native observation contracts](../proof/scratch/scratch_acquire.rs), [preparation](../src/scratch/prepare.rs), [release](../src/scratch/cleanup.rs), [lease proof](../proof/scratch/scratch_lease.rs) and [ID framing](../src/scratch/stable_id.rs). [Installed entry clearing](../src/scratch/cursor.rs) reads the returned entry's type and uses its same path for the selected removal. The [stream contract](../proof/scratch/scratch_acquire.rs) relates the marker lookup to the opened directory, listing and retirement. | Verus rejects a substituted removal path and a wrong removal branch. [Native preparation faults](../verification/tests/process_lifecycle.py) distinguish a successful unlink prefix before the returned recursive error. Verus and the [native permission handoff](../src/scratch.rs) reject reuse of the pre-lock sample. The native rebinding test distinguishes a symlink from the held description. Other lease cases distinguish unmarked contents and a competing holder. Stable IDs can collide. |

#### Lease observations

[Acquisition](../src/scratch/acquire.rs) proves the shared path selection,
marker default and public result construction. `retries` includes unsuccessful
opens. Each `attempt` relates adjacent states of the same actor, with both
status samples tied to the descriptor returned by that open. The listing
keeps the initial marker metadata across all visits or the newly
created marker's metadata. The [validity rule](../src/scratch/prepare.rs)
requires the regular file itself, the requested owner, one link and size
zero. The ordered removal prefix still determines permitted changes to
the namespace. [Release](../src/scratch/cleanup.rs)
uses the same open and close observations for explicit release and drop.
It checks the independent description, lock result, lookup and possible
partial removal before retiring the reopened slot.

The [public owner](../src/scratch/owner.rs) carries the same `PathBuf`
and file through the acquisition result, borrowing for command setup
and explicit release. `ScratchRelease` now carries `io::Error` directly.
Callers that specified an error type argument must remove it. The
[release proof](../proof/scratch/scratch_public.rs) also checks that the
destructor after explicit release has no remaining work. The release
warning uses the error from the removal result. The [native test](../src/scratch.rs)
checks the escaped acquisition path and the identity of the error source.
Formatting itself and Rust's invocation of the destructor remain external
to Verus.

[Scratch](../src/scratch/acquire.rs), [response loading](../src/response/load.rs)
and [reservation](../src/output/reservation.rs) relate their paths to the
same [absolute path contract](../src/unix_path.rs). The [alias
proof](../proof/files/public_files.rs) checks the exact capture prefix and
live descriptors. Verus rejects a second capture, reversing the
identity decision during cleanup and always returning `Removed` from
the public method. Verus also rejects accepting a marker with multiple
links and treating an error other than ENOENT as a missing entry.

The [native lifecycle test](../verification/tests/process_lifecycle.py)
locates three successful no-follow lookups of the scratch root. It
injects EACCES at each in turn. A failed acquisition leaves an empty
directory. A failed release lookup returns `Unexamined`. A failed lookup
inside recursive removal returns `RemovalFailed`. Both release errors leave
the prepared tree intact. A separate fault at the second unlink checks
partial cleanup.

The [descriptor view](../proof/scratch/scratch_lease.rs) now comes from the last
slot table of the [native history](../proof/output/native_commit.rs). The
[producer](../proof/process/public_producer.rs) carries the same binding across
supervision. The close contract removes the descriptor from that table
even on a reported late failure. No second table is supplied by the
directory interface.

In disposable controls Verus rejected reusing the first sample, treating
a missing binding as a match, reversing the open retry, opening a different
path, omitting close and replacing a preparation error. The [permission
handoff](../src/scratch.rs) also failed at the public API with the stale
sample. Release controls rejected ignoring a busy lock, reversing identity,
misclassifying a removal failure and skipping the final close. The
[bounded native check](../proof/scratch/native_scratch_open.rs) still checks the
installed mkdir, open and lock calls. The [external contracts](io-model.md#directory-streams-during-recursive-removal)
and [open connections](#open-connections) below still apply.

### Editor panic and descriptor scope

[MIR](../verification/tests/editor-unwind.py) checks file drop before
staging removal, panic before resize, and child drop before signal
restoration during unwind. It checks that normal restoration uses the
same saved pair and disarms the guard. Abort has no unwind edge.
[Native tests](../src/process/linux/tests.rs) panic after arming the guard
and observe mask and `SIGCHLD` restoration. [Staging tests](../src/output/tests.rs) retain a handle
across unlink to distinguish unlink from undoing writes.

### Recursive directory stream ownership

[Locked preparation](../src/scratch/acquire.rs) opens the descriptor path
and constructs the marker path once for lookup and possible creation.
At `7819931` substituting `b"wrong"` for the requested marker at lookup
failed three native tests but passed the focused proof. The same change
at [marker path construction](../src/scratch/cursor.rs) now fails the
[lookup precondition](../proof/scratch/scratch_acquire.rs). The [recovery test](../src/scratch.rs)
also checks that changing permissions to `0750` after acquisition still
permits removal after a successful independent lock and identity check. Both
this case and the [command's last duplicate](../src/process/tests.rs) run
[alone](../src/tests.rs): a sibling test's fork can keep even a close-on-exec
lease live until exec. The removal check still requires immediate `Removed`;
the separate retained-holder test requires `InUse` and unchanged contents.

The [preparation loop](../src/scratch/prepare.rs) polls `ReadDir`
directly. Only a marked directory needs individual entry names.
The trusted filesystem signatures use the `Listing` and `Removal` record
declarations. Only the namespace may change in a primitive call. The
verified caller appends each removal and carries the marker, error and
iterator facts. The next observation must be valid for the namespace
left by this visit.
An error ends the traversal with the same I/O error and the ordered
prefix of attempted removals. At `037a83d` changing the adapter to
return success without removal passed the scratch proofs. The [stale
lease and subtree tests](../src/scratch.rs) failed. Verus now rejects
this change, ignoring a removal error and swapping the removal branches. The [tree proof](../proof/scratch/scratch_tree.rs)
preserves unmapped siblings and bindings with a missing ancestor. It
uses the standard library's [whole returning removal contract](io-model.md#directory-streams-during-recursive-removal).
[GNU and musl probes](../verification/tests/process_lifecycle.py)
distinguish the two no-follow status failures through the public release
report. A later unlink fault checks partial pruning and the outside symlink
target. A separate preparation fault checks stream then lease retirement.
Panic and abort inside the standard library remain outside this contract.

### Artifact layout and byte transforms

The [reversed-section check](../verification/tests/producer_effects.py)
exercises the [public editor](../src/artifact/sections.rs) through the
[compiled probe](../verification/tests/contracts.rs). A short write
at the first match must stop the visit and leave a lower-addressed
second match untouched. Sorting writes by offset failed this check
even though every successful output byte was correct.

The [compiled ELF check](../verification/tests/editor-unwind.py) follows
the public name, policy, output, editor, admitted table and resulting
plan into the [installed edit](../src/artifact/sections.rs), then checks
that its answer reaches the caller. Substituting an empty name, sending a
valid plan to a different output or discarding the answer fails with either
panic strategy.

The [writer harness](../proof/artifact/object_elf.rs) `writes_keep_the_admitted_file`
calls [`Artifact::write`](../src/artifact/storage.rs) directly for lengths
1 through 24. It follows `write_all_at` to the first `write_at`. Given a
stable slot and a successful non-append check, it checks that slot, offset,
length and an arbitrary byte, then requires the original `ENOSPC` error.
A different slot after admission fails the assertion. The harness does not
run the [ELF](../src/artifact/sections.rs) or [archive](../src/artifact/metadata.rs)
caller. [Native archive tests](../verification/tests/producer_effects.py)
check the ordered 24-byte writes and the prefix left by a partial failure.
See the [I/O assumptions](io-model.md#artifact-source-offsets) for the
remaining gap between a descriptor number and the underlying file.

| Law | Production and proof | Distinguishing evidence |
| --- | --- | --- |
| Reads return the requested interval or the first error. Reject reads and writes outside the recorded size before allocation or I/O. Short magic probes skip I/O. | The [public methods](../src/artifact/storage.rs) prove the interval, reservation, cursor and write-prefix laws directly. [Native transfers](../proof/artifact/native_artifact.rs) supply the descriptor observations. The [magic proof wrapper](../proof/artifact/artifact_read.rs) calls the same `starts_with` as the [public probe](../src/artifact.rs). Whole rewrites read the same range at zero. | [Tests](../src/artifact.rs) exercise file reads and writes at EOF and at overflowing offsets, checking contents, size and cursor. Verus rejects a write redirected to byte zero. Checking a read against `u64::MAX` instead of the recorded extent fails the interval proof. [Kani](../proof/artifact/elf_allocation.rs) rejects reading after a refused allocation. The [MIR check](../verification/tests/editor-unwind.py) requires the original file, zero offset and its recorded length. |
| Reject append mode for edits. Use the inspected descriptor and sampled length for the editor and preserve partial effects on failure. A mode or snapshot rejection retires the unused editor with its file still borrowed and preserves the original error. | [Admission](../src/artifact/admission.rs), [shared rewrite](../src/artifact/rewrite.rs), [native composition](../proof/artifact/native_artifact.rs) and [raw transfer law](../proof/artifact/transfers.rs). | [MIR](../verification/tests/editor-unwind.py) rejects taking the snapshot before the mode check. Both panic modes check the original editor goes to the callback or to `drop`. Unwinding through that drop releases the saved error. [Kani](../proof/platform/abi/positioned_io.rs) checks signed offsets and errno. [Native writes](../verification/tests/response.py) distinguish a short write followed by failure. [Artifact tests](../src/tests.rs) observe length after partial rewrite. |
| Admit ELF64 from an ordered prefix of up to four ranges. Declared table extents must fit, including an end exactly at EOF. Reject before editing or visit matching sections in order, including empty matches. | [Wire law](../proof/artifact/elf_wire_tables.rs), [table driver](../src/artifact/table_driver.rs), [row observation](../src/artifact/object_row.rs), [plan](../src/artifact/elf.rs), [editing](../src/artifact/sections.rs) and [admission proof](../proof/artifact/elf_wire_admission.rs). | [Native comparisons](../src/tests.rs) use pinned `object` to check [wire coordinates](../src/artifact/object_layout.rs) and all eight numbering combinations. The wire proof checks table shape and endpoints with mathematical byte counts. Verus rejects a misdirected metadata read and a scan that rejects touching ranges. The sorted scan uses the same pairwise isolation rule as planning. [Kani](../proof/artifact/object_elf.rs) checks the native error prefix. For a nonempty interval it checks the requested position and the returned allocation. Empty and invalid ranges must never reach the file. [Injected failures](../verification/tests/producer_effects.py) exercise distinct overlapping requests and [allocation refusal](../proof/artifact/elf_allocation.rs). [Compiled MIR](../verification/tests/editor-unwind.py) checks the mode gate and plan before editing. |
| Consult the version policy once for an identified header with a file version above one. Use its returned decision before reading tables. | [Admission](../src/artifact/table_driver.rs) invokes the supplied `FnOnce`. The [wire law](../proof/artifact/elf_wire_tables.rs) determines its input and when a call is due. [The public editor](../src/artifact/sections.rs) ties the response to the actual call and proves that the default policy never admits an extension. | Verus rejects inverting the callback's decision. [Kani](../proof/artifact/object_elf.rs) checks the decoded fields, both answers and the ordering between header and table reads. [MIR](../verification/tests/editor-unwind.py) checks transfer of the original policy, its consumption or release, and editor retirement first on a failed mode check. For `EV_CURRENT`, the [unused capture](../verification/tests/contracts.rs) refuses the next allocation on drop. The [native trace](../verification/tests/producer_effects.py) requires the complete metadata prefix and a planning failure before any payload read, even for an absent section. |
| Traverse physical headers through the first break or failure. Report every external GNU thin member in order with its physical offset. | [Opening](../src/archive/read.rs), [layout](../src/archive/layout.rs), [thin walk](../src/archive/thin.rs), [name decoding](../src/archive/index.rs), and [call prefixes](../proof/archive/archive_thin_api.rs). | [Public traces](../src/archive.rs) distinguish a skipped repeat, a read after a break or callback error, a duplicate table, a pad byte included in the table and a lost read error. The [interruption matrix](../src/archive.rs) cuts a GNU fixture at every request and callback, with or without a short tail. [Symbolic magic and fields](../proof/archive/archive_fields.rs) and [borrow checks](../proof/archive/kani_object.rs) check addresses and whole entries. [Native cases](../src/archive/object_cases.rs) compare the common GNU subset with the pinned reader. |
| Normalize only after validation. A failed scan preserves its original error and the entire image. A failed write retains its effects. A second successful normalization needs no writes. | [Normalization](../src/artifact/metadata.rs) relates the mode check, read and reservation failures, write history and final image to one plan from the initial bytes. [Reservation boundary](../proof/archive/archive_metadata.rs) · [Idempotence](../proof/archive/archive_normal_form.rs) | Verus rejects replacing a failed read with a malformed-input error or requesting two extra slots. [Native tests](../verification/tests/producer_effects.py) check the first failing operation, an unchanged second pass and failure one byte into the second write. |
| Preserve untouched bytes, escape order and last matching prefix. Detect store hashes across read boundaries. Require a whole-component store prefix and reject later `..`. | [Splicing](../src/byte_edits.rs), [quoting](../src/quoting.rs) and [prefix maps](../proof/files/public_values.rs) check their byte laws. The [public scan](../src/nix_store.rs) and [block law](../src/nix_store/positioned.rs) partition one raw pread history on the borrowed description under the [pinned FileExt contract](io-model.md#artifact-source-offsets). Each step proves the new block and carries earlier receipts unchanged. Only complete blocks may supply a match; only the last may fail. [Store path and hash](../src/nix_store.rs) under the [Unix path contract](io-model.md#unix-path-coordinates) and [blanking](../src/nix_store/blank.rs). | Verus and the [native store tests](../src/nix_store.rs) reject restarting each block at zero. The [full-block test](../src/nix_store.rs) rejects treating a truncated block as a match or a miss. It also requires early stop before a later truncated block. Other cases check component spelling and seek preservation. |

#### File-only artifact editing

The [public range methods](../src/artifact/storage.rs) serve ELF payloads,
archive fields and whole-file rewrites. All check append mode before every
mutation. A [rewrite](../src/artifact/rewrite.rs) checks it before the
snapshot and checks again before a resize and before writing. Removing
the last check fails the [alias test](../src/tests.rs), the write proof
and [compiled descriptor check](../verification/tests/editor-unwind.py).
The [read proof](../proof/artifact/elf_exact_read.rs) borrows the file and transfer
log from the kernel contract and calls the [installed read](../src/artifact/positioned_file.rs).
The loan still assumes a stable image. The transfer receipt, post-admission
flag sampling, resize and native write behavior depend on the
[platform contracts](io-model.md#artifact-source-offsets).

[Archive normalization](../src/artifact/metadata.rs) uses the same descriptor
and positioned operations throughout. The original bytes determine the plan.
Successful writes must match its prefix. The first failed attempt must name
the next field and obey the buffered or direct write law. The [native fixture](../verification/tests/contracts.rs)
downcasts an allocation error and checks the seek position on return.
The [producer](../proof/files/public_producer_direct.rs) now uses the rewrite
postcondition directly. The [native model](../proof/artifact/native_artifact.rs)
records the final image before retiring an unused editor with the descriptor
still borrowed. Verus rejects skipping that retirement
on snapshot failure. The compiled check follows the snapshot slice and
the original editor through the shared callback helper under both panic strategies.

The [ELF trace](../proof/artifact/elf_wire_admission.rs) starts at the original
file and records requests through the current read, including the first
failure. [Kani](../proof/artifact/object_elf.rs) supplies successful windows for the
symbolic extended counts, including the largest valid row index. A separate
check takes arbitrary nonempty representable intervals through the production
window and verifies allocation identity and file coordinates. The ordered
file fixture checks overlapping reads, two equal name tables, bad termination
and failure at each request. Redirecting the second name table to the
first failed the request check even with identical bytes. Redirecting the
installed owned read to zero failed the `FileExt` offset check. Verus
also rejected redirecting the read loan or metadata request to zero.

Below 131 bytes, permitting inconsistent reads
except at the shared section-type byte still rules out every successful
admission. The [131-byte fixture](../src/tests.rs) checks the boundary.

### Index and arithmetic safety

[File ranges](../src/file_bytes.rs), [archive names](../src/archive/index.rs)
and [option bounds](../src/response/option.rs) check ends before narrowing
or indexing. [Archive layout](../src/archive/layout.rs) checks decimal sizes
and padding. [Table loading](../src/archive/thin.rs) uses that admitted
extent and checks length representability before reserving the buffer.
[Kani](../proof/kani.rs) compares member ends with widened arithmetic.

### Adjacent installation

The [packaged hook](../nix/install-adjacent-wrapper.sh) compares the staged
shim before exchanging names. The [process gate](../verification/check-process.sh)
loads that hook and checks the tools Bash selected. The [native fixture](../verification/tests/install-adjacent-wrapper.sh)
distinguishes same-length corruption and comparison errors. A failed write
and failed cleanup leave a strict source prefix at the private name and
preserve the original public inode without reaching comparison. The fixture
also tests lost replies and process death around copy, sync and exchange
under the [installer effect contracts](io-model.md#installer-effects).

## Remaining proof obligations

### Open connections

Close a connection at the production call or return that supplies the
proof's premise. Carry the observed value, owned resource or effect through
that handoff. Check that changing the handoff can fail the composed proof.

| Boundary | What remains |
| --- | --- |
| Static shim | The [static proof](../proof/process/exec_runtime.rs) projects the public overlay under the [startup contract](io-model.md#startup). The reset, registered callback, libc and retirement observations must describe one task. The [image check](../verification/tests/linked-startup.rs) and [fault trace](../verification/tests/startup_hooks.py) connect selected linked instructions and the first failed descriptor mark. Attach the live callback and terminal observations to that same task. |
| Direct exec | [Dispatch and lookup](../proof/process/supervised_command.rs) use one modeled task. Connect the observed std setup, callback entry and resulting descriptor state to the live command, including child and parent stream cleanup on return. The [public proof](../proof/process/public_exec.rs) still assumes the caller and destruction views describe that process. |
| CLI diagnostics | Packaged startup uses the [same typed write receipt](../proof/platform/native_diagnostic.rs) as library entry. Join the [installed stderr lock](../src/diagnostic.rs) to that receipt for stable formatting. The [pinned Verus formatting contracts](https://github.com/verus-lang/verus/blob/f823b28/source/vstd/std_specs/fmt.rs#L91-L161) hide the template bytes and typed argument order. [External effects](io-model.md#reporting-and-completion) · [Native write faults](../verification/tests/startup_hooks.py) |
| Parent spawn | The [guard](../src/process/stdio.rs) uses the [std reply](../proof/platform/std_child.rs). Establish the [observer contract](../proof/process/native_pipes.rs) for the private operations of that call, including the failed fork or birth, reader close, native setup logs and observed [child path](../proof/process/launch_channel.rs). Account for stream-owner cleanup after a failure. Bind callback dispatch, the registered closure’s signals and image replacement to that child. [Native traces](../verification/tests/credential_setup.py) cover selected failures. |
| Calling thread signals | Tie each installed libc reply and saved or restored signal state to the calling task used by spawn, supervision and cleanup. An errno observation belongs to the failed call on that task. The [returning signal model](../proof/process/native_signals.rs) and [installed adapter](../src/process/linux.rs) still use separate actors. [Linux and libc contracts](io-model.md#process-effects) |
| Scratch acquisition | Prove the [listing contract](../proof/scratch/scratch_acquire.rs) for the installed open, initial marker sample, enumeration and retirement on the [directory actor](../proof/platform/native_dirstream.rs). The [installed sample](../src/scratch/cursor.rs) and the [acquisition driver](../src/scratch/acquire.rs) check the same descriptor-status fields. The compiled adapter still needs to connect all the replies and descriptor lifetimes to a single execution. |
| Staged command lifetime | Relate the installed std callback identity and live dispatch table directly to the [verified enable](../src/files/inheritance.rs) and [retirement](../proof/process/command_drop.rs) on the same command. [MIR](../verification/tests/editor-unwind.py), [Kani](../proof/process/command_hook.rs) and [native traces](../verification/tests/descriptor_effects.py) check the compiled capture and its use under the [drop contract](io-model.md#retiring-a-batch). |
| ELF adapter | [The public functions](../src/artifact/sections.rs) prove the [admission and edit law](../proof/artifact/elf_wire_admission.rs). The [reader](../src/artifact/table_driver.rs) carries the same file through the last metadata read and the first payload read under the stable image contract. [Rust errors](../src/artifact/object_elf.rs), [native transfer contracts](io-model.md#artifact-source-offsets) and fixed-width row addresses still require dependency assumptions and [bounded native evidence](../proof/artifact/object_elf.rs). |
| Adjacent installer | Compose the [installation law](design.md#adjacent-installation) with Bash and utility effects for all admitted histories. Native faults cover selected histories. |

### Obligations by owner

| External owner | Assumptions used by these proofs |
| --- | --- |
| Linux and filesystem | [Syscalls, scheduling and signals](io-model.md#process-effects), [stable admitted descriptors and aliases](io-model.md#artifact-descriptors), procfs reopen and [stable sampled names and sync effects](io-model.md#staged-output). Publication assumes a durable parent name, a producer that reports write errors and storage that honors both syncs. |
| Rust std command and libc | [Unix command words](io-model.md#unix-command-words) assumes std byte conversion, sticky rejection and argument storage. [Ordinary spawn](io-model.md#supervised-command-admission) assumes an intact channel, ordered preparation, a wait after a received error packet, exact `Child` field projections and stdin descriptor retirement on drop. A failed close-on-exec change can delay EOF. Hard channel errors can panic. The nightly pidfd option needs a separate channel proof. Explicit supplementary groups, chroot and session creation need setup contracts. [In-place exec](io-model.md#in-place-command-admission) uses ordered preparation. [GNU or musl lookup](io-model.md#program-lookup-and-image-replacement) supplies default paths, buffer limits and the full retry set. |
| Compiler, runtime and CPU | Faithful compilation, valid pointer provenance, allocation, atomics and instruction effects. [Startup](io-model.md#startup) covers loader, TLS, stack and capture order. [Static shutdown](../proof/process/static_exit.rs) assumes ordered musl finalization and the exit-group ABI. |
| Rust std I/O and paths | [File reads](io-model.md#file-reads) and [anonymous inputs](io-model.md#anonymous-input-failures) assume descriptor identity, cursor effects, retry rules and error reporting. The [error contract](../proof/response/response_diagnostic.rs) includes the public payload types, the `kind` observation and typed `io::Error::new` calls. [Stderr and formatting](../proof/platform/native_diagnostic.rs) supply the write effects of the requested diagnostic, including fragment boundaries, descriptor identity, short writes and the returning error. [Path Debug](../proof/platform/quoted_path.rs) supplies byte spelling and failure prefixes. [Unix coordinates](io-model.md#unix-path-coordinates) and the [directory cursor](io-model.md#directory-streams-during-recursive-removal) are dependency contracts. [Native probes](../verification/tests/contracts.rs) exercise unusual Unix path spellings. |
| Dependencies | [ELF borrows](io-model.md#artifact-source-offsets) depend on standard slice partitioning and allocation. Pinned `object` is a test oracle for ELF and GNU archives. [Archive delivery](../proof/archive/archive_thin_api.rs) assumes a stable reader image and fallible standard vector reservation. The [trusted vector reborrow](../src/archive/thin.rs) exposes the allocation to the reader. [Bounded checks](../proof/archive/kani_object.rs) supply native address evidence for inline and table names. Review evidence when [Cargo](../Cargo.lock) or [Nix](../flake.lock) pins change. |
| Application and tools | Returning laws require returning callbacks. Custom formatting, destructors and hooks supply their own effects. Static transfer assumes ordinary nonprivileged images and stable inherited state. [Installer effects](io-model.md#installer-effects) assume shell interpretation, utility effects, stable bindings and atomic exchange. |

### Consumers

Check consumer response grammars against the real compiler or linker.
A consumer accepting an additional ELF version supplies layout compatibility.
Cargo feature unification can select Rustix's libc backend. The descriptor
and process proofs use `linux_raw`, checked in the [build](../nix/package.nix).
See [target and consumer checkpoints](measurements.md#target-and-consumer-checkpoints)
for the tested pins and limits of those runs.

## Choice of verifier

| Gate | Evidence |
| --- | --- |
| Verus | [Direct verification](../nix/verification.nix) of [the proof crate](../proof/lib.rs), which imports production Rust. It uses `--no-cheating` under the named contracts. |
| Kani | [Bounded harnesses](../verification/check-kani.sh) run standalone, as separate C ABI links and against the Cargo library. [Each report](../verification/kani-results.jq) must account for every selected harness. The gate recounts passes, unreachable assertions and satisfied covers from the checks and compares them with the reported totals. An empty check list, failed check or unsatisfied cover fails the gate. |
| Rust | [Cargo](../nix/native-tests.nix) tests the base and all-feature builds, lints all three feature configurations and checks rustdoc and MIR. |
| Process | [Native integration](../verification/check-process.sh) uses the actual shim and its pre-strip symbol image, GNU and static musl probes, Python process and fault drivers, and the installed Bash hook. |

The [ABI harnesses](../verification/check-kani.sh) share a private
target directory for one invocation. With `CARGO_TARGET_DIR` pointing at
a previous checkout's artifacts, the earlier script accepted a changed
`F_GETFD` argument of one. The isolated build rejected it at the
[zero argument assertion](../proof/platform/abi/caller_state.c), even with that
environment setting. The packaged Nix check already used a fresh build.

Kani's gate checks consistency within a run. Harness selection and property
discovery remain tool assumptions. Detecting a source obligation that Kani
omits from both the counts and the results requires independent discovery.
The pinned Kani run checks actual offset arithmetic and native call operands
over each harness's stated bounds. A substituted scanner contract reduced
the caller's formula but its separate leaf proof timed out. The gate keeps
the scanner inline. Verus checks the unbounded traversal and its stopping law.

Returning effect receipts preserve the ordered effects before `Err`. Aeneas
can express pure slice recombination directly. Translation of our mutable
callback shapes is still open, and the default Rust translation models failure
without a Linux event trace. [Slice law](https://github.com/AeneasVerif/aeneas/blob/ab0f2177190919e93e9ad19ede397c239ab229eb/backends/lean/Aeneas/Std/Slice.lean#L739-L797) ·
[Mutable argument](https://github.com/AeneasVerif/aeneas/issues/1575) · [Mutable capture](https://github.com/AeneasVerif/aeneas/issues/1576)

Anneal’s second profile composes summaries for captured crate-local calls. Its
current capture runs on x86-64 GNU, and external call contracts remain a design
boundary. [Target gate](https://github.com/google/anneal/blob/3f2abe53d96e922ccb60ebf45ceb226d3820ca2d/trusted/rustc-capture/src/lib.rs#L722-L727) ·
[Call summaries](https://github.com/google/anneal/blob/3f2abe53d96e922ccb60ebf45ceb226d3820ca2d/theory/Anneal/CallSummaryV2.lean#L19-L49) ·
[External-call design](https://github.com/google/anneal/blob/3f2abe53d96e922ccb60ebf45ceb226d3820ca2d/docs/trust-model.md#L508-L528)

### Build selection

The [package recipe](../nix/package.nix) builds the static musl shim with
`wrapper`, checks the Rustix backend, and keeps the symbols from the same
link for the startup check. The [flake](../flake.nix) exports the package,
setup hook, development shell, and formatting tools.

The shim, native probes and ordinary Cargo use Nixpkgs Rust. The
[verifier recipes](../nix/verification.nix) use Nixpkgs' binary Rust
installer with hash-pinned official distributions. The Verus release
loads Rust 1.100.0 and Kani loads nightly-2026-08-21. The default
development shell puts those compiler builds on the verifier commands'
paths. The [proof package](../proof/Cargo.toml) uses pinned Rustix and
the Verus standard-library contracts.

Run from the repository root in `nix develop`.

```sh
cargo verus verify --manifest-path proof/Cargo.toml --frozen \
  --config 'source.crates-io.replace-with="vendored"' \
  --config "source.vendored.directory=\"$VERUS_VENDOR\"" \
  --fwd-verus-args-to roots -- --no-cheating
verification/check-kani.sh
```

For library harnesses only, use
`cargo kani --lib --features publish -Z stubbing -Z unstable-options --cbmc-args --unwindset memcmp.0:9`.
The full runner also checks each reported cover and accepts an optional report directory.

The package exposes the suites through `passthru.tests`. Formatting and
pre-commit checks are available through `nix flake check`.

```sh
nix build --option builders "" --no-link --keep-going -L \
  .#tool-wrapper.tests.{verus,kani,rust,process}
```
