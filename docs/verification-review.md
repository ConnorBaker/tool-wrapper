# Adversarial review of 4aaf7d8, 12 December 2026

The previous report counted 18 [public API groups](public-coverage.md) with evidence.
That count survives review. It gives no measure of end-to-end coverage.
Two launch contracts need attention before using their conclusions together.
Two public adapters also admitted behavior changes through the maintained Verus gate.
These are gaps in assurance. The unchanged executable did not exhibit the injected errors.

**Follow-up.** This report describes the original revision. The
[verification inventory](verification.md#work-status-and-next-steps) tracks each
repair and the counterexamples now rejected by the maintained proofs.
Further checks found that a consistent error-number swap can pass a
round-trip law, and that an otherwise correct planner can select the wrong
ELF name. Both require an independent connection to the original observation.

## 1. A failed launch can be accounted for twice in the proof

**Law.** The caller observes the calling thread's actual mask after the last attempted
restore. Failure can leave a temporary mask. Each receipt must connect the input and
output of the same attempt.

[ForkTimeline::rejected](../proof/native_parent.rs#L102) takes an immutable timeline,
a child state and a reusable ghost start. Its only precondition is history retention.
For a nonempty receipt sequence, the last entry mask equals the input mask and its
returned mask equals the output mask. Feed that output into a second call on the
same history. The second entry is still the first entry, so entry equals returned.
Neither successful restoration nor normalization was required. Compare the premises
of [parent_mask](../proof/fork_mask.rs#L187). Removing just the second call made
Verus reject the equality.

The [actual adapter](../proof/native_parent.rs#L265) calls once. The issue is the
strength of the assumed interface. Any returning implementation satisfying it for
both calls would exclude changed masks on those histories. This does not demonstrate
a double restore on Linux, a solver bug, or reachability of every modeled history.

Bind the caller state before launch and consume a unique observation on either
outcome. Check the successful branch's `established` separately. Require a positive
case with a failed restore and different masks, and rejection of replay and swapped
callers. Proving only the rejection of replay could hide an impossible failure case.

## 2. The prepared descriptor needs an identity through fork

**Law.** Whichever open description preparation actually selects must supply the
child's corresponding stream, unless setup fails first. The particular slot number
can vary across launches.

[Preparation](../proof/native_pipes.rs#L684) accepts two children for the same
command with null stdout and inherited defaults for the other streams. The witness
uses the same empty parent pipes and different writer slots and descriptions
(7 and 8). This freedom is legitimate before choosing a writer. The problem is
where the choice is fixed. [Command fields](../proof/native_pipes.rs#L150) and
[fork origin](../proof/launch_channel.rs#L226) do not carry that prepared vector.
[Child setup](../proof/child_setup.rs#L76) checks admissibility of the supplied
configuration. [Remapping](../proof/native_pipes.rs#L2541) can therefore establish
a result relative to the supplied sources without itself establishing their origin.

The witness proves local nonuniqueness only. It does not construct two complete
reachable executions or show that Linux installed the wrong stream. Preserve the
chosen sources in the fork observation, then require a substitution **after**
preparation to fail even when both writers are live and admissible. Keep the
existing remap law independent of how preparation chose a slot.

### Replaying the two checks

In a disposable checkout of `4aaf7d8`, apply the [witness patch](drafts/launch-witnesses.patch)
with `git apply --unidiff-zero` using the patch's path from this tree. Run
`nix build --no-link -L path:.#checks.aarch64-linux.verus`. Both witnesses passed
together (3,143 and 10 verified). The single-call negative control used focused
Verus verification. These witnesses are review probes, inappropriate as permanent
success criteria. A stronger contract should invalidate the first one.

## 3. The launch report can lose the actual duplication error

**Law.** If attaching the lease fails, return that error, skip spawn and retain
the configured command and table. [Duplication](../src/files/inheritance.rs#L418)
preserves the error locally. The [outer relation](../src/process/launch.rs#L315)
constrains state and failure stage without carrying that error to the report.

I first changed the immediate forwarding arm to return `P::pipe_error()`. Focused
Verus accepted it. The full gate rejected the edit through the
[command setup source check](../nix/command-setup.sh#L41). That contradicted the
initial conclusion that the edit passed verification. I then recorded
`let failed_duplicate = attached.is_err();` before the match and changed only
the [report construction](../src/process/launch.rs#L546) to
`CommandResult::LaunchFailed(if failed_duplicate { P::pipe_error() } else { error })`.
The full Verus gate passed (3,141 and 10). The native `process` gate failed on
[descriptor exhaustion](../nix/tests/descriptor_effects.py#L68) because the
[fixture](../nix/tests/contracts.rs#L342) expected an OS error and received none.
Carry the observed failure through the result and prove the public error projection.
Retain the native control for the real OS boundary.

## 4. A verified option parser can receive the wrong callback

**Law.** For an option without an attached operand, pass the next word exactly
once if present, including an empty word. [Public option_group](../src/response/option.rs#L79)
is excluded under `verus_keep_ghost`. The private helper proves what it supplies
to its immediate callback. Replacing the public forwarding argument with
`|name, next| classify(name, next.filter(|s| !s.is_empty()))` passed all 119
all-feature library tests. This external test passed on the original and failed
on the changed adapter with `None` instead of `Some([])`.

```rust
use tool_wrapper::response::{option_group, OptionKind};

#[test]
fn empty_argument() {
    let words = [b"--probe".to_vec(), Vec::new()];
    option_group(&words, |_, next| {
        assert_eq!(next, Some(b"".as_slice()));
        Ok(OptionKind::Plain)
    }).unwrap();
}
```

The full Verus run (3,141 and 10) included both that edit and a second edit
returning `None` from [FileError::source](../src/response.rs#L502).
The [existing cause test](../src/response/tests.rs#L710) caught the latter.
I restored the cause before the 119-test run and reran the distinguishing test.
Verify the actual public forwarding call and preserve the cause independently of
the formatting policy. A test distinguishes this mutation without proving all
callback traces.

All mutation runs used isolated AArch64 Linux copies. I did not repeat the
mutations under Kani or on x86_64. No mutant was applied to shipping sources.

## Reassessing library overlap and size

* [ELF](../src/artifact/object_elf.rs#L165) delegates parsing to object, including
  [section names and ranges](../src/artifact/elf.rs#L69). Keep the wrapper's
  positioned I/O error evidence and rules for safe edits.
* [Archive](../src/archive.rs#L132) uses object. Its [regular iterator](https://github.com/gimli-rs/object/blob/0.41.0/src/read/archive.rs#L335-L347)
  skips special members needed for physical metadata edits. Keep physical coverage.
  [Ordinary name termination](../src/archive/index.rs#L391) repeats work. Try
  deriving the length from object's chosen name while retaining the original byte
  origin, table-entry boundary and empty/NUL policy.
* [Delimiter search](../src/file_bytes.rs#L68) has two callers that already pass
  the complete loaded slice. Try the slice ReadRef operation there. Preserve
  range admission separately, especially zero-length reads beyond the end.
* [Wait decoding](../src/process/child.rs#L48) overlaps Unix ExitStatusExt.
  [Kani](../proof/kani.rs#L128) already compares raw statuses. Any replacement
  must retain raw identity, stop/continue handling and invalid-status policy.
* Simple substitutions also cost proof work. In a scratch trial the pinned Verus
  rejected `is_ascii_digit` as unsupported. After reverting it, direct slice
  equality and `ends_with` failed to establish the existing postconditions.
  This tests those substitutions alone. Try a shared proved library contract
  before keeping many separate loops or trusting new axioms.

The earlier physical line count reproduces as 24,653 Rust lines under src,
52,343 Rust and 550 C under proof, and 16,209 selected source lines under nix.
The sum of 93,755 includes tests, comments and blanks. Six process proof files
account for 8,951. Rust under src includes specifications and proofs. Rust under
proof includes dependency projections and 858 textual include! occurrences.
These numbers do not separate executable code from annotations. Much of the
cost lies in reconstructing dependency behavior and carrying state between
interfaces. The first two findings show why adding more local lemmas alone
can leave the central question unanswered.

Native rustdoc JSON for default, wrapper and publish yielded 28, 79 and 83
public function records respectively, filtering on crate 0, public visibility,
function kind and src spans. These overlapping snapshots miss hidden exports
and can miss methods exposed through aliases. They cannot supply a completion
percentage either. Track each observable from input to report, including failures,
visible prefixes and conditional progress, with a control at the last projection.

## Upstream check

[Aeneas nightly](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.12-b89ab1e)
is [one update](https://github.com/AeneasVerif/aeneas/commit/b89ab1eb38812ae8d668fae9974bbb92ca3eb37f)
past the [decimal trial](simplification.md#aeneas-decimal-experiment). It updates
the Charon pin, lock and MultiTarget test. [Charon field extraction](https://github.com/AeneasVerif/charon/pull/1695)
can help with private foreign layouts. External call semantics still need justification.
The saved trial used 236 handwritten Lean lines plus 32 external model lines
against 100 Rust and Verus lines, with different formatting premises.
I checked the saved evidence and upstream diff without rerunning the new nightly.

[Anneal alpha.18](https://github.com/google/anneal/releases/tag/anneal-v0.2.0-alpha.18)
adds [Drop abort handling](https://github.com/google/anneal/pull/999) and
[pointer support](https://github.com/google/anneal/pull/981). The
[21 subsequent commits reviewed](https://github.com/google/anneal/compare/anneal-v0.2.0-alpha.18...6bfa75bb3564418d48fbc2607e4241d93eb2488a)
include [unwinding](https://github.com/google/anneal/pull/1022),
[ABI handling](https://github.com/google/anneal/pull/1027) and
[concurrency](https://github.com/google/anneal/pull/1039). The
[capture target check](https://github.com/google/anneal/blob/6bfa75bb3564418d48fbc2607e4241d93eb2488a/trusted/rustc-capture/src/lib.rs#L723-L728)
accepts only x86_64-unknown-linux-gnu. This excludes AArch64 and x86_64 musl.
[Staged externs](https://github.com/google/anneal/blob/6bfa75bb3564418d48fbc2607e4241d93eb2488a/trusted/rustc-capture/src/lib.rs#L248-L262)
cannot supply modeled calls, types or drop glue. This was a source review.
A useful pilot would check the actual [Installed destructor](../src/files/hook.rs#L17)
against a recording target and the [existing controls](../proof/kani.rs#L199).
Keep the maintained tools until a pilot handles the same production paths and
distinguishes the same failures.
