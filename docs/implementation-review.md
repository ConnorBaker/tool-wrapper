# Implementation review

This records changes from the implementation and lint audit. The baseline
for the observations is `c48110a8` with the documentation and default-check
changes that preceded the behavioral fixes.

## 1. Direct output editing

**Change.** Require a regular, singly linked entry for direct output editing.
Preserve failure details from metadata lookup and treat only `NotFound` as
absence. Check the path before launching the producer and recheck afterward
with non-following metadata, a no-follow open, and descriptor metadata before
invoking the editor. Skip deletion on an open or verification failure. After
an editor failure, remove a potentially partial output only when the path
still names the open, singly linked regular file. A close failure leaves the
path in place. [Current cleanup law](./io-model.md#publication)

**Evidence.** [GeneratedFile at the audit baseline](https://github.com/ConnorBaker/tool-wrapper/blob/c48110a897882c1c9a0c7dce0e54bae437fd21b8/src/files.rs) followed links at both stages.
The native probe observed a write through a symlink, an editor error, deletion
of the symlink, and retention of the partially edited target. Independent
controls showed that editing through a hard link changed its peer and that
failing to open a read-only generated file removed it before the editor ran.

**Controls and scope.** Test an ordinary existing output, a newly created
output, aliases both before launch and created by the producer, and failure
before and after editor invocation. Verify CUDA's normal nvcc PTX, nvlink,
and nvprune paths. In particular, the nvlink tests require a rejected edited
output to disappear and an unchanged output to survive. Tightening the
preflight changes the behavior for callers that deliberately supply aliased
destinations. The producer can act on an
alias before postflight. Path checks and unlink are separate operations, so
the direct-edit contract requires callers to control the output directory and
keep the entry stable during editing and cleanup. Atomic publication solves a
different problem and gives the producer a different path.

## 2. GNU replacement words that become includes

**Change.** Validate ordinary replacements using the grammar after joining
the group prefix, for both argv and nested files. For GNU syntax, reject a
replacement beginning with `@` followed by a nonempty filename. Keep
walker-generated response references in the include path. Reject embedded
NUL bytes before launching with an edited argv.

**Evidence.** [The walker](../src/response.rs) classifies words before the
callback, then accepts the callback's replacement. GNU `ar` expanded
`"@inner"` from a response file and archived the member named by `inner`.
With the include removed, both direct argv and nested response-file inputs
instead archived the literal file named `@inner`. With the include present,
`./@inner` still selected the literal file. The
[GNU decoder](../src/response/gnu.rs) operates below response
expansion. Its byte-level round trip alone cannot establish argument roles.

**Controls and scope.** Test top-level and nested replacements with the
include file present and absent, bare `@`,
`./@name`, a real include that the walker stages, and cleanup after rejection.
Keep the validation grammar-specific. Reclassifying every replacement with
`Syntax::next` can repeat CUDA option probes or change grouped-option
semantics. The in-tree GNU rewrite example changes `crU` to `crD`. Tujob
uses the GNU decoder, and CUDA uses its own named-options grammar.

## 3. Exec failure and argument ownership

**Change.** Mark `Tool::exec`, `Tool::forward`, and
`Tool::with_prepared_args` as `#[must_use]` with specific messages.
Document why adapters should return the failed-exec status immediately.
Cover failure in a subprocess fixture using the actual startup hook.

**Evidence and controls.** [Tool::exec](../src/process.rs) attempts to restore
staged descriptors' close-on-exec flags and returns 127. The
[caller-state hook](../src/process/invocation.rs) runs in the current process
before exec and can mark standard descriptors close-on-exec or change
`SIGPIPE`. The native probe launched a wrapper with stderr closed and
observed Rust reopen it on startup. After failed exec, the staged
descriptor was back in close-on-exec mode. A regression fixture should
launch the wrapper directly to preserve the initial descriptor state. Discarding
the value from `with_prepared_args` discards the returned tool along with its
prepared invocation. Existing example and consumer call sites use the return
values. Getter annotations have lower value.

## 4. Public failure contracts

**Change.** Document error and mutation behavior where callers use it to decide
whether to retry, retain, or remove artifacts. Prioritize
[Artifact](../src/artifact.rs), [archive visitors](../src/archive.rs),
[direct output](../src/files.rs), [atomic publication](../src/output.rs), and
[response traversal](../src/response.rs). Give
[`ByteEdits::replace`](../src/byte_edits.rs) a `# Panics` heading.

**Evidence and controls.** ELF selection validates ranges before editing,
while a later I/O failure can leave prior writes applied. Archive metadata
normalization completes its physical walk before writing, while
`visit_thin_paths` can invoke callbacks before a later decoded name fails.
Response visitors likewise can have observable effects before a later
inspection error. Breaking a rewrite drops its staged state. The publication
tests verify that an edit failure preserves the old destination. The
publisher syncs the staged file and, after rename, the destination
directory. A failure of that final sync leaves the new entry visible. These distinctions matter more than satisfying a heading count.

## 5. Featureless runtime coverage

**Change.** Add `cargo test --locked --offline --no-default-features --lib`
to the [Rust flake check](../flake.nix) and remove the unnecessary `publish`
gate from the [store scanner boundary test](../src/nix_store.rs).

**Evidence and controls.** The scanner and its file behavior are part of the
featureless API. `tempfile` is already a dev-dependency, so the test can run
without enabling production publication support. Removing the test gate in
the farm derivation yielded 11 passing featureless library tests, including
that scanner test. The all-features tests and
native process check exercise additional behavior. The three Clippy
configurations and strict rustdoc are already in the local default-check
changes.

## 6. Lint triage

The initial survey recorded 137 distinct Clippy locations and 77 distinct rustc
locations, counted by diagnostic code, file, and line. The location count
combines two casts on the same artifact slice expression.

- **Actionable contracts.** Prioritize the three return-value annotations
  and the API documentation changes above. The 40 missing error headings and
  70 missing-doc diagnostics include overlapping API locations.
- **Narrowing and sign conversions.** The artifact slice offsets follow
  checks against the slice length. Positioned reads and store scans cap
  their byte counts at an existing buffer length. The archive header is a
  fixed-size constant, the test offsets and header fields are fixture-local,
  the descriptor index comes from the nonnegative standard descriptor
  range, and the exit-status conversion uses an eight-bit Linux status.
  These sites do not justify a blanket conversion rewrite.
- **Diagnostic quality and FFI.** Keep byte-escaped paths in error messages
  and the safety reasoning for related operations in each `pre_exec` hook.
  The targeted documented-unsafe-block check caught a missing local safety
  explanation and is already enabled in the working tree.
- **Remaining style and dependency findings.** Leave optional const APIs,
  pointer spelling, test literal formatting, and getter annotations to
  individual changes with a caller benefit. The seven unused-dependency
  diagnostics are on binary and example targets that use dependencies
  through the library. Keep the broad lint groups outside the default gate.

The follow-up cleanup completed public API documentation and enabled the
documentation lints by default. It made intentional status truncation and
pointer conversions explicit, kept byte-escaped paths in diagnostics, and
marked constructors and other return values that callers are expected to use.
The unused-dependency lint runs on the library, where the dependencies are
declared and used. Cargo passes those dependencies to the shim and examples
too, which accounts for the seven findings when forcing this lint across all
targets.

## 7. Archive and ELF index audit

Three independent checks found different problems in the verification tree.

- Comparing ELF wire roles with the since-removed local decoder exposed inputs
  on which its predicate and implementation agreed incorrectly. An in-bounds row
  zero could masquerade as an editable section, and a nonempty name table
  missing its initial NUL could give section-name index zero a name.
  Regressions check that malformed layouts fail before the editor runs and
  separately exercise a valid empty string table and a 65,281-row table
  with an extended name-table index. Production now reads those headers with
  `object`. [ELF fixtures](../src/tests.rs)
  [ELF section headers](https://gabi.xinuos.com/elf/03-sheader.html)
  [ELF string tables](https://gabi.xinuos.com/elf/04-strtab.html)
- Inspecting a GNU thin archive made from a regular archive exposed a
  valid member field that the reader rejected. Its two decimal numbers
  locate the containing archive's name and a member inside that separate
  file. Dependency discovery needs the former. It can succeed even if the
  container is absent at inspection time. [Archive visitor](../src/archive.rs)
- Exercising the real read adapters found lost error identity. ELF planning
  translated an in-bounds read failure into a malformed-file error, and a
  thin archive's name-table read discarded the underlying I/O error. The
  new fixtures check errors as well as successful reads. [ELF read fixture](../src/tests.rs)
  [Archive read fixture](../src/archive.rs)

The missing odd-byte padding and wrong-header lookup used in the Kani
controls were deliberately introduced in test copies. Both produced
counterexamples. Likewise the earlier always-rejecting ELF planner exposed a
weak acceptance specification. These experiments measure what the checks can
detect. The [arithmetic guarantees](./verification.md#index-and-arithmetic-safety)
and [remaining proof obligations](./verification.md#remaining-proof-obligations)
describe the resulting scope.

## 8. Private staging names

The reservation proof exposed a possible name collision before the producer
runs. When a destination such as `.tool-wrapper-ABCDEF` was missing, it
could itself be one of the names eligible for the private temporary directory.
An exclusive directory creation succeeds when a matching path is absent.
Randomness alone therefore could not establish that the destination stayed
absent during reservation.

The driver now requests a two-leading-dot prefix for basenames beginning
with exactly one dot, and a one-leading-dot prefix otherwise. Any suffix
chosen by `tempfile` preserves this difference. The proof assumes a stable
parent binding and lookup that distinguishes leading dots. A native test
checks the private directory, the original filename inside it, destination
absence and cleanup on drop with ordinary, uppercase dot-prefixed and double-dot-prefixed names.
It also exercises a non-UTF-8 basename when the fixture filesystem accepts
that filename. [Reservation](../src/output/reservation.rs)
[Native publication tests](../src/output/tests.rs)
