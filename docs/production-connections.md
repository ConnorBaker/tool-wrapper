# Production connections

Use the [public API index](public-coverage.md) to find the checked behavior
and the [verification inventory](verification.md#work-status-and-next-steps)
for its laws and distinguishing checks. This map records how the maintained
gates get from production code to that evidence. It covers the base library,
`wrapper`, `publish`, the shipped static shim and the adjacent installer.

Verus checks the shared production logic under named external contracts.
Native fixtures, compiler MIR, linked-image inspections, and bounded harnesses
establish the exercised cases or inspected artifact properties. The
[external contracts](verification.md#obligations-by-owner) apply throughout.

## Base library

| Production route | Maintained connection |
| --- | --- |
| Archive opening, physical headers, thin paths, and metadata normalization | Shared [opening and header dispatch](../src/archive/read.rs), [thin traversal](../src/archive/thin.rs), and [metadata plan and writes](../src/artifact/metadata.rs). The [native read adapter](../src/archive.rs) calls object through a sparse snapshot. The [proof adapter](../proof/archive_thin_api.rs) assumes object and standard set behavior. Bounded checks exercise [the pinned reader’s fields](../proof/archive_fields.rs) and [borrow origins](../proof/kani_object.rs). |
| Artifact admission, length, positioned reads and writes, byte rewrites and ELF probing | The shared [admission](../src/artifact/admission.rs) and [storage operations](../src/artifact/storage.rs) run in production and Verus. The [effect model](../proof/native_artifact.rs) accounts for descriptor metadata and flags, positioned transfer prefixes, and completed resizes. The [native adapters](../src/artifact.rs) use the [FileExt and Linux contracts](io-model.md#artifact-source-offsets) and are exercised by [bounded positioned I/O](../proof/positioned_io.rs), the [native ELF fixture](../verification/tests/producer_effects.py), and [staged writes](../verification/tests/response.py). |
| ELF admission, object headers, row positions, slice and cache identity, ordered callbacks and writes | [The production driver](../src/artifact/table_driver.rs) arbitrates format errors and the version policy, then [the planner](../src/artifact/elf.rs) validates section ranges. The [entry and edit sequence](../src/artifact/sections.rs) also runs in [the Verus proof](../proof/elf_wire_admission.rs). [The native object adapter](../src/artifact/object_elf.rs) instantiates the positioned-read, typed-field and table observations. The [bounded object harnesses](../proof/object_elf.rs) compare actual object and cache calls, including byte origins and retained errno. The [reservation harnesses](../proof/elf_allocation.rs) exercise allocation failure and a withheld callback. [ELF adapter contracts](#elf-adapter-contracts) list the dependencies of this connection. |
| Byte edits, quoting, Nix store recognition and replacement, prefix maps and environment snapshots | Direct checking of [splicing](../src/byte_edits.rs), [quoting](../src/quoting.rs), [blanking](../src/nix_store/blank.rs), [store hash recognition](../src/nix_store.rs), [prefix parsing and remapping](../src/path_prefix_map.rs), and [the block driver](../src/nix_store/positioned.rs) with [positioned read effects](../proof/store_scan.rs). Native tests exercise [Unix component spelling and seek preservation](../src/nix_store.rs) and [environment decoding](../src/path_prefix_map.rs). [Environment and component contracts](io-model.md#working-directory-aliases). |
| Vendor byte search | [ELF name offsets](../proof/elf_wire_rows.rs) use the [first-index law](../src/bytes.rs) under the [vendor slice contract](io-model.md#artifact-source-offsets). Native [public ELF edits](../src/tests.rs) and [archive parsing](../src/archive/object_cases.rs) exercise the pinned libraries. |

## Wrapper files and response arguments

| Production route | Maintained connection |
| --- | --- |
| Paths, cwd mapping, metadata identity, procfs names and anonymous files | [Alias selection](../src/path_prefix_map/remap.rs) and [native composition](../proof/public_files.rs) assume the [returning cwd call](io-model.md#working-directory-aliases). Native [cwd alias tests](../src/path_prefix_map.rs) and [descriptor effects](../verification/tests/descriptor_effects.py). |
| Path resolution and coordinates used by publication, scratch, response files and the shim | [The coordinate proof](../proof/path_coordinates.rs) uses contracts for the [standard Unix path operations](io-model.md#unix-path-coordinates). The native [coordinate fixture](../verification/tests/contracts.rs) exercises these APIs on GNU and musl. |
| Input staging, duplicate and retained owners, attached hooks and final release | [Shared staging](../src/files/staged.rs), [staging effect refinement](../proof/response_stage.rs) and the [anonymous input contracts](io-model.md#anonymous-input-failures). Native [descriptor effects](../verification/tests/descriptor_effects.py) exercise creation, duplication and flag updates. [Count and retirement composition](../proof/command_drop.rs) uses the [Rust drop contract](io-model.md#strong-owner-occurrences). |
| Regular reads, size and budget, response visit and rewrite, GNU replay, option and error reports | The [shared admission and read drivers](../src/files/read_budget.rs) and [response walk](../src/response/replay.rs) use the [file](io-model.md#file-reads) and [response adapter contracts](io-model.md#response-files). [Open](../proof/response_open.rs) proves observation order and ownership. [Stream receipts](../proof/response_take.rs) establish capped reads and stable-image results. [Traversal composition](../proof/response_walker.rs) checks callback history and GNU replay. Native [GNU](../verification/tests/response.py) and [Clang](../verification/tests/clang_config.py) fixtures. |
| Scratch ID, acquisition, marker, locking, directory walk, release and drop | Direct checks of [ID framing](../src/scratch/stable_id.rs), [admission](../src/scratch/acquire.rs), [preparation](../src/scratch/prepare.rs) and [release](../src/scratch/cleanup.rs). The [adapter model](../proof/scratch_lease.rs) composes ownership and locking under the [Rust and Linux contracts](io-model.md#scratch-directory-contents). Native [leases and recovery](../src/scratch.rs) and [recursive removal fault probes](../nix/directory-unwind.nix). |

## Commands and the static executable

| Production route | Maintained connection |
| --- | --- |
| Library macro, launcher and standalone entry, original arguments and startup errors | Direct [mode and path selection](../src/process/command_words.rs) and [entry dispatch](../src/process/entry.rs) under the [library entry contract](io-model.md#library-entry). Native [launcher macro](../verification/tests/launcher-entry.rs), [startup hooks](../verification/tests/startup_hooks.py), and [process report assertions](../verification/tests/supervision.py). |
| Static shim, startup capture and caller-state restoration | The [entry proof](../proof/exec_runtime.rs) uses the [startup handoff contract](io-model.md#startup) for successful executable relocation and libc and Rust initialization. The [linked image check](../verification/tests/linked-startup.rs) uses unstripped symbols from the same link to validate initializer targets and selected startup instructions. The [constructor table proof](../proof/initializer_table.rs) validates the shared table checker. Bounded [caller state](../proof/caller_state.rs). [Descriptor adapter check](verification.md#checked-adapter-bodies). |
| Tool construction, prepared arguments, direct `forward` and `exec`, and returning failure | Shared [prepared arguments](../src/process/tool.rs), [command builder](../src/process/command_words.rs) and [failure driver](../src/process/entry.rs). The [effect refinement](../proof/public_exec.rs) composes the [Unix command](../proof/command_runtime.rs), [returning overlay](io-model.md#in-place-command-admission), [libc lookup](io-model.md#program-lookup-and-image-replacement) and [stderr](../proof/native_diagnostic.rs) contracts. Native [lookup](../verification/tests/exec-lookup.py), [descriptor effects](../verification/tests/descriptor_effects.py) and [wrapper tests](../src/process/tests.rs). |
| Supervised spawn, process group, stdio protection, ordered child hooks and private error channel | The shared [parent and child launch drivers](../src/process/launch.rs), [group selection](../src/process/group.rs) and [stdio protection](../src/process/stdio.rs) use [Command spawn and stdio](../proof/native_pipes.rs), [fork and channel](../proof/launch_channel.rs), and [fork mask](../proof/fork_mask.rs) contracts. Native [supervision](../verification/tests/supervision.py), [lifecycle](../verification/tests/process_lifecycle.py) and [credentials](../verification/tests/credential_setup.py) tests exercise the compiled adapter. |
| Signal setup and restoration, receive, forwarding, stop, wait and cleanup | The [shared signal drivers](../src/process/signals.rs) compose [returning native effects](../proof/native_signals.rs) under the [signal ABI contract](io-model.md#signal-abi-and-fork). [Child supervision](../proof/native_child.rs) uses the [shared receipt decoder](../src/process/wake.rs) and [native receive contracts](../proof/native_delivery.rs). Verus checks the shared [forwarding](../src/process/forwarding.rs), [stop](../src/process/signals.rs) and [reaping](../src/process/waiting.rs) drivers under the [wait and delivery contracts](io-model.md#wait-and-delivery-effects). Kani checks [signal restore](../proof/signal_restore.rs) and [receipt](../proof/sigwaitinfo.rs). Native tests check [lifecycle effects](../verification/tests/process_lifecycle.py) and [restoration on unwind](../src/process/linux/tests.rs). |
| Run reports, exit status, failure diagnostics and producer authorization | Verus checks the [shared CLI report dispatch](../src/process/completion.rs) and [terminal composition](../proof/report_cli.rs). The [shared producer driver](../src/process/producer.rs) chooses completion or exit propagation, using [native completion](../proof/public_producer.rs), [signal exit](../proof/native_exit_signal.rs) and the [stderr contract](../proof/native_diagnostic.rs). Bounded [exit status](../proof/exit_status.rs) and [callback eligibility](../proof/completion_kani.rs). The [native report fixture](../src/process/tests.rs) distinguishes launch failure from child exit 127 and observes the complete wait word through std. |

## Output editing and publication

| Production route | Maintained connection |
| --- | --- |
| Direct output edits, generated files, descriptor close and failure cleanup | Shared [initial observation, edit and primary error selection](../src/files/generated_state.rs) with [native edit composition](../proof/public_producer_direct.rs). The [shared direct output driver](../src/files/direct.rs) admits either an editor or the original producer report. Bounded [direct close](../proof/direct_close.rs), [MIR](../verification/tests/editor-unwind.py) and native [producer effects](../verification/tests/producer_effects.py). [Generated-file tests](../src/files/generated.rs) exercise diagnostic text and typed primary and cleanup errors. |
| Staged output reservation, editing, publication, reports and cleanup | Shared [reservation and producer driver](../src/output/reservation.rs) and [publication driver and reports](../src/output/publication.rs). The [native composition](../proof/public_publication.rs) uses [Tempfile and Linux contracts](io-model.md#staged-output). Bounded [publication](../proof/native_publication.rs), native [producer effects](../verification/tests/producer_effects.py) and [public API and error tests](../src/output/tests.rs) check the adapter. [Compiler MIR](../verification/tests/editor-unwind.py) checks destructor order and unwind. |

## Adjacent installer

The [installed hook](../nix/install-adjacent-wrapper.sh) is packaged by
[the flake](../flake.nix). The [process gate](../verification/check-process.sh)
loads the packaged hook explicitly after checking the selected utilities.
The [native fixture](../verification/tests/install-adjacent-wrapper.sh)
checks status and name bindings after selected failures and lost replies,
including comparison of the source shim and a same-length corrupted copy.
The [Bash and utility contracts](io-model.md#installer-effects) state the
remaining assumptions.

## Build selection

| Build | Connection to the proof or check |
| --- | --- |
| Base, `wrapper`, and `publish` library configurations | [Cargo features](../Cargo.toml) select the library modules. The flake's [Rust gate](../flake.nix) tests the base and all-feature configurations and lints all three. |
| Verus proof crate | The [Verus gate](../nix/verification.nix) invokes Verus directly on [the proof crate](../proof/lib.rs) with `--no-cheating`. The crate imports the production Rust directly. |
| Rust and dependencies | The [Cargo](../Cargo.lock) and [Nix](../flake.lock) pins select the tested libraries and toolchains. The model uses their named APIs under the repository's production features and ABI contracts. |
| Rustix syscall backend | [The builds](../flake.nix) check Cargo's Rustix configuration for the static shim, the native process fixtures and the library gate. These builds select `linux_raw`, the backend used by the descriptor and process proofs. |
| Kani harnesses | [The Kani runner](../verification/check-kani.sh) selects the standalone harnesses, the `publish` library and the wrapper ABI harnesses. Harnesses and covers live in Rust. The [report check](../verification/kani-results.jq) requires each reported cover to be satisfied. |
| Native process fixtures | The [process gate](../flake.nix) builds the GNU examples and static musl contracts with `publish`. It also runs the packaged shim. |
| Adjacent installer setup hook | The [process gate](../verification/check-process.sh) checks the packaged shell source and the coreutils and diffutils programs selected by Bash. |
| Shipped static executable | The [package](../flake.nix) builds the shim with `wrapper` and static musl. The [linked-image check](../verification/tests/linked-startup.rs) has target-specific checks for initializers and selected startup instructions, with additional AArch64 wrapper probes. Rust body correspondence relies on compiler correctness. [Gate status](verification.md#open-connections) |

## ELF adapter contracts

- An ELF cache starts with vacant slots and an empty pending error. `OnceCell::get`
  observes the installed block and `get_or_init` installs the supplied block in a
  vacant slot. The shared borrow remains valid across visits to other slots.
  `Cell::take` and `Cell::set` move the pending error through a returning,
  non-reentrant read. The [shared cache driver](../src/artifact/metadata_cache.rs)
  establishes the prefix and first-containing-block laws. Its [Verus witness](../proof/elf_cache_witness.rs)
  supplies vacant slot permissions and preserves installed borrows. The
  [native cache harnesses](../proof/object_elf.rs) exercise cold initialization,
  allocation identity and preservation of errno with the standard library adapter.
- `Vec::as_slice` borrows the owner's bytes. A valid shared range of those bytes
  or the input image preserves lifetime and allocation provenance. Its start is
  displaced by the requested offset, including for an empty range. Verus proves
  the [checked window arithmetic](../src/file_bytes.rs) and uses the
  [borrow contract](../proof/slice.rs) for identity. Kani compares actual native
  pointers with allocation base plus file displacement.
- [Owned positioned reads](../src/artifact/owned_read.rs) convert the requested
  length, reserve an empty buffer, and read through its initialized slice.
  Successful `Vec::try_reserve_exact` supplies sufficient capacity. The pinned
  `Vec::resize` preserves the reserved allocation when the length fits, and the
  mutable slice exposes its storage. Verus follows the allocation through the
  exact read into the cache. The [allocation probe](../proof/elf_allocation.rs)
  checks that a rejected reservation reports insufficient memory before a
  positioned read.
- The [native object adapter](../src/artifact/object_elf.rs) maps pinned ELF64
  observations to the shared driver's header, row, table and error inputs.
  The proof composes the [object request and borrow contract](io-model.md#artifact-source-offsets)
  with the wrapper's checked offset and retained-slice laws. It uses
  normalized error variants. The mapping to `io::Error` kinds and
  display messages is a trusted boundary. [Native regressions](../src/tests.rs)
  check malformed-output diagnostics. The [object harnesses](../proof/object_elf.rs)
  check admission before table I/O, typed row origins, extended counts and
  propagation of a positioned read error.

## Audit

For each route above, follow the production entry through feature selection,
dispatch and cleanup. At each external adapter, account for its operands, replies,
error conversion and effect order under the named contract. Record the proof
and a distinguishing case in the [inventory](verification.md#work-status-and-next-steps).

The [checked bodies](verification.md#checked-adapter-bodies) record changes
that the previous gate accepted, and the [open list](verification.md#open-connections)
tracks the remaining coverage audit. End-to-end audit status remains open.
