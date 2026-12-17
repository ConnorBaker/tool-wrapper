# Public API evidence index

The [verification inventory](verification.md#work-status-and-next-steps)
connects public behavior to production paths, evidence and open obligations.

## Base library

| API | What to check |
| --- | --- |
| `Archive::open`, `visit_headers`, `MemberHeader::date` | [Magic read, physical header offsets and first error](../src/archive/read.rs) and [bounded date-field borrow](../proof/kani_object.rs#L43) |
| `Archive::visit_thin_paths` | [Reader buffer](../proof/archive_thin_api.rs), [ordered name borrows](../src/archive/thin.rs), and [public callback-prefix regression](../src/tests.rs#L583) |
| `Artifact::file`, `FileArtifact`, `size` | [Descriptor admission and sampled length](../proof/native_artifact.rs) |
| `Artifact::{read,write,rewrite}` | [Range, snapshot, editor and surviving bytes](../proof/native_artifact.rs) |
| `is_elf` | [Four-byte prefix and short inputs](../proof/artifact_read.rs) |
| `edit_elf_sections`, `edit_elf_sections_with_versions`, `ElfHeaderVersion` | [Reader and version policy](../proof/elf_wire_admission.rs) and [selected writes](../src/artifact/sections.rs) |
| `normalize_archive_metadata` | [Scan before writes](../proof/archive_metadata.rs) and [idempotence](../proof/archive_normal_form.rs) |
| `ByteEdits::{new,replace,finish}` | [Ordered splices and untouched gaps](../src/byte_edits.rs) |
| `StoreHash::{from_bytes,from_store_path,blank_in}` | [Hash alphabet, path components and exact substitution](../src/nix_store.rs) |
| `blank_store_hashes`, `contains_store_hash_candidate` | [Blanking](../src/nix_store/blank.rs) and [public fixed-width scan](../src/nix_store.rs) and its [block law](../src/nix_store/positioned.rs) |
| `PathPrefixMap::{default,from_environment,parse,is_empty,remap}` | [Environment snapshot](../proof/public_values_environment.rs) and [last matching rule](../proof/public_values.rs) |
| `quoting::{Escape,split_words,push_double_quoted,double_quoted_lines}` | [Escape callbacks and byte encoding](../src/quoting.rs) |

## Wrapper feature

| API | What to check |
| --- | --- |
| `files::{descriptor_path,anonymous_file}`, `InputFiles::{default,stage,reserve,stage_rewrite}` | [Live descriptor, staged bytes and editor effects](../proof/public_files.rs) |
| `mapped_working_directory`, `same_file`, `special_file` | [Directory spelling and followed identity samples](../proof/public_files.rs) |
| `open_regular`, `FileVersion::{identity,len,is_empty}` | [Descriptor admission](../proof/response_open.rs) and [sampled fields](../src/file_identity.rs) |
| `read_regular` | [Read budget](../src/files/read_budget.rs) and [installed file and seek receipts](../src/files/regular_file.rs) |
| `ReadError`, `ReadOperation`, `StoreError`, `StoreOperation`, `RewriteError` | [Failed operation, original cause and context](../proof/response_diagnostic.rs) |
| `GeneratedFile::{new,edit,rewrite_text}`, `DirectCleanup`, `DirectEditCause`, `RejectedEntry` | [Version, callback, close and cleanup](../proof/public_producer_direct.rs) |
| `response::{visit,rewrite,Edit}`, `Syntax`, `Gnu`, [`IncludeField::plain`](../src/response/bounds.rs), `Limits` | [Traversal prefix](../proof/response_walker.rs) and [GNU expansion](../proof/gnu_expansion.rs) |
| `option_group`, `Group`, `Kind`, `OptionArg`, `OptionKind`, `OptionError` | [Operand consumption, classification and errors](../src/response/option.rs) |
| `response::Error::{io_error,into_io_error,path,kind}`, `FileError`, `LoadError`, `GrammarError`, `StageError` | [Path, source and diagnostic prefix](../proof/response_diagnostic.rs) |
| `ScratchDirectory::{acquire,acquire_with_marker,path,lease,release}`, drop, `ScratchAcquireError`, `ScratchFailure`, `ScratchRelease` | [Acquisition and error reporting](../proof/scratch_public.rs), [lease and removal](../proof/scratch_lease.rs) and [drop diagnostic](../proof/scratch_diagnostic.rs) |
| `StableId::{new,push,finish}` | [Byte framing and identifier](../src/scratch/stable_id.rs) |

### Commands and the static executable

| API | What to check |
| --- | --- |
| `wrap_tool!`, `save_invocation`, `caller_state`, `CallerState::restore` | [Startup capture](../proof/native_invocation.rs) and [command hooks](../proof/pre_exec.rs) |
| `set_descriptor_flags` (hidden export) | [Shared descriptor operand](../src/process/caller.rs), [libc result contract](../proof/native_fcntl.rs) and [native descriptor traces](../verification/tests/descriptor_effects.py) |
| `Invocation`, `wrapper_main`, [standalone shim](../src/bin/tool-wrapper.rs) | [Launch arguments](../proof/library_entry.rs), [static forwarding](../proof/exec_runtime.rs) and [exit](../proof/static_exit.rs) |
| `Tool` name, launcher options, installed path, argv0 and vendor accessors | [Byte-preserving values and overrides](../proof/tool_values.rs) |
| `Argument`, `Arguments`, `PreparedArgs::new`, `Tool::{command_prepared,command,command_from}` | [Captured inputs](../proof/command_materialization.rs) and [owner release](../proof/command_drop.rs) |
| `Tool::{forward,exec}` | [Image transfer or returning failure](../proof/public_exec.rs) |
| `Tool::{run_command,supervise,run_then}` | [Launch and restoration](../proof/native_parent.rs), [wait and cleanup](../proof/primary.rs), [completion gate](../proof/public_producer.rs) |
| `RunReport::{restoration_error,into_cli_status}`, `RunOutcome`, `ChildCleanup` | [Launch result](../src/process/launch.rs) and [CLI projection](../proof/report_cli.rs) |
| `SignalRestoration::{error,into_result}`, `UnrestoredStop` | [Restoration errors](../src/process/signals.rs) and [stopped child](../src/process/supervision.rs) |
| `WaitStatus` conversions and `exit_status` | [Wait word](../src/process/child.rs) and [signal propagation](../proof/native_exit_signal.rs) |
| `Tool::edit_output`, `DirectEditOutcome`, `DirectEditError` | [Producer report, edit and failure priority](../proof/public_producer_direct.rs), [primary error selection](../src/files/generated_state.rs) and native [error formatting tests](../src/files/generated.rs) |

## Publish feature

| API | What to check |
| --- | --- |
| `PendingOutput::{path,publish}`, `Tool::publish_output` | [Reservation, edit and producer admission](../proof/public_publication.rs) and [parent supervision](../proof/native_parent.rs) |
| `PublishReport`, `PublishOutcome`, `PublishError`, `PublicationOperation`, `UnpublishedCause`, `StagingCleanup` | [Report and error projection](../proof/public_publication.rs), [native sync, rename and cleanup effects](../proof/native_publication_io.rs) |
