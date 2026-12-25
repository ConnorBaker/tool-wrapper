# Public API evidence index

The [verification inventory](verification.md#work-status-and-next-steps)
connects public behavior to production paths, evidence and open obligations.
To browse the proofs by capability, start with the [proof directory](../proof/README.md).

## Base library

| API | What to check |
| --- | --- |
| `Archive::open`, `visit_headers`, `MemberHeader::date` | [Magic read](../src/archive/read.rs), [physical header offsets and first error](../src/archive/layout.rs) and [bounded date-field borrow](../proof/archive/kani_object.rs) |
| `Archive::visit_thin_members` | [Reader buffer](../proof/archive/archive_thin_api.rs), [ordered name borrows](../src/archive/thin.rs), and [callback prefixes and repeated names](../src/archive.rs) |
| `Artifact::file`, `size` | [Descriptor admission](../src/artifact/admission.rs) and [recorded length](../src/artifact/storage.rs) |
| `Artifact::{read,write,rewrite}` | [Positioned ranges](../src/artifact/storage.rs), [snapshot and editor](../src/artifact/rewrite.rs), [surviving bytes](../proof/artifact/native_artifact.rs) |
| `is_elf` | [Public call and short-input tests](../src/artifact.rs), [shared prefix check](../src/artifact/storage.rs) and [proof wrapper](../proof/artifact/artifact_read.rs) |
| `edit_elf_sections`, `edit_elf_sections_with_versions`, `ElfHeaderVersion` | [Wire ranges and policy](../proof/artifact/elf_wire_tables.rs), [admission and read failures](../proof/artifact/elf_wire_admission.rs) and [selected writes](../src/artifact/sections.rs) |
| `normalize_archive_metadata` | [Scan and ordered writes](../src/artifact/metadata.rs) and [idempotence](../proof/archive/archive_normal_form.rs) |
| `ByteEdits::{new,replace,finish}` | [Ordered splices and untouched gaps](../src/byte_edits.rs) |
| `StoreHash::{from_bytes,from_store_path,blank_in}` | [Hash alphabet, path components and exact substitution](../src/nix_store.rs) |
| `blank_store_hashes`, `contains_store_hash_candidate` | [Blanking](../src/nix_store/blank.rs) and [public fixed-width scan](../src/nix_store.rs) and its [block law](../src/nix_store/positioned.rs) |
| `PathPrefixMap::{default,from_environment,parse,is_empty,remap}` | [Environment snapshot](../proof/files/public_values_environment.rs) and [last matching rule](../proof/files/public_values.rs) |
| `quoting::{Escape,split_words,push_double_quoted,double_quoted_lines}` | [Escape callbacks and byte encoding](../src/quoting.rs) |

## Wrapper feature

| API | What to check |
| --- | --- |
| `files::{descriptor_path,anonymous_file}`, `InputFiles::{default,stage,reserve,stage_rewrite}` | [Creation and registration](../src/files/staged.rs), [installed file operations](../src/files/open.rs), [owner and write history](../proof/files/response_stage.rs), [rewrite decisions](../src/files/inputs.rs) and [live descriptors across editor effects](../proof/files/public_files.rs) |
| `mapped_working_directory`, `same_file`, `special_file` | [Directory spelling and followed samples](../proof/files/public_files.rs) and [device and inode comparison](../src/file_identity.rs) |
| `open_regular`, `FileVersion::{identity,len,is_empty}` | [Descriptor admission](../proof/files/response_open.rs) and [sampled fields](../src/file_identity.rs) |
| `read_regular` | [Public read and budget](../src/files/read_budget.rs), [read law](../proof/files/response_open.rs) and [installed file and seek receipts](../src/files/regular_file.rs) |
| `ReadError`, `ReadOperation`, `StoreError`, `StoreOperation`, `RewriteError` | [Read](../src/files/read_error.rs), [store](../src/files/staged.rs) and [rewrite](../src/files/inputs.rs) preserve the failed operation and original cause through [diagnostic conversion](../proof/response/response_diagnostic.rs) |
| `GeneratedFile::{new,edit,rewrite_text}`, `DirectCleanup`, `DirectEditCause`, `RejectedEntry` | [Version, callback, close and cleanup](../proof/files/public_producer_direct.rs) |
| `response::{walk,Edit}`, [`Syntax`](../src/response.rs), `Gnu`, [`IncludeField::plain`](../src/response/bounds.rs), `Limits` | [Default limits](../src/response/replay.rs), [verified public entry](../src/response/walker.rs), [borrow and cleanup in MIR](../verification/tests/editor-unwind.py), [traversal prefix](../proof/response/response_walker.rs) and [GNU expansion](../proof/response/gnu_expansion.rs) |
| `option_group`, `Group`, `Kind`, `OptionArg`, `OptionKind`, `OptionError` | [Operand consumption, classification and errors](../src/response/option.rs) |
| `response::Error::{io_error,into_io_error,path,kind}`, `FileError`, `LoadError`, `GrammarError`, `StageError` | [Public path and cause](../src/response/issue.rs), [payload and diagnostic prefix](../proof/response/response_diagnostic.rs) and [compiled constructor](../verification/tests/editor-unwind.py) |
| `ScratchDirectory::{acquire,acquire_with_marker,path,lease,release}`, drop, `ScratchAcquireError`, `ScratchFailure`, `ScratchRelease` | [Acquisition](../src/scratch/acquire.rs), [release](../src/scratch/cleanup.rs), [ownership and error reporting](../proof/scratch/scratch_public.rs), [native observations](../proof/scratch/scratch_lease.rs) and [drop diagnostic](../proof/scratch/scratch_diagnostic.rs) |
| `StableId::{new,push,finish}` | [Byte framing and identifier](../src/scratch/stable_id.rs) |

### Commands and the static executable

| API | What to check |
| --- | --- |
| `wrap_tool!`, `save_invocation`, `caller_state`, `CallerState::restore` | [Startup capture](../proof/process/native_invocation.rs) and [command hooks](../proof/process/pre_exec.rs) |
| `descriptor_control` (hidden Kani export) | [Shared descriptor operand](../src/process/caller.rs), [symbolic requests](../proof/platform/abi/caller_state.c), [libc result contract](../proof/platform/native_fcntl.rs) and [native descriptor traces](../verification/tests/descriptor_effects.py) |
| `Invocation`, `wrapper_main`, [standalone shim](../src/bin/tool-wrapper.rs) | [Launch arguments](../proof/process/library_entry.rs), [static forwarding](../proof/process/exec_runtime.rs) and [exit](../proof/process/static_exit.rs) |
| `Tool::{name,launcher_options,installed_path,argv0,vendor,use_installed_name,set_vendor}` | [Tool values](../src/process/tool.rs), [public overrides](../src/process.rs) and [Unix byte tests](../src/process/invocation.rs) |
| `Argument`, `Arguments`, `PreparedArgs::new`, `Tool::{command_prepared,command,command_from}` | [Selection](../src/process/tool.rs), [Unix builder](../src/process/command_words.rs), [compiled arguments](../verification/tests/editor-unwind.py) and [owner release](../proof/process/command_drop.rs) |
| `Tool::{forward,exec}` | [Image transfer or returning failure](../proof/process/public_exec.rs), [installed failure driver](../src/process/exec.rs) and [compiled caller](../verification/tests/editor-unwind.py) |
| `process::run_command`, `Tool::{supervise,run_then}` | [Launch and restoration](../proof/process/native_parent.rs), [conditional child and report correspondence](../proof/process/launch_channel.rs), [wait and cleanup](../proof/process/primary.rs), [completion gate](../proof/process/public_producer.rs) |
| `RunReport::{restoration_error,into_cli_status}`, `RunOutcome`, `ChildCleanup` | [Launch result](../src/process/launch.rs) and [CLI projection](../proof/process/report_cli.rs) |
| `SignalRestoration::{error,into_result}`, `UnrestoredStop` | [Restoration errors](../src/process/signals.rs) and [stopped child](../src/process/supervision.rs) |
| `WaitStatus::{from_exit_status,into_exit_status}`, `exit_status` | [Wait word](../src/process/child.rs) and [signal propagation](../proof/process/native_exit_signal.rs) |
| `files::edit_output`, `DirectEditOutcome`, `DirectEditError` | [Producer report, edit and failure priority](../proof/files/public_producer_direct.rs), [primary error selection](../src/files/edit.rs) and native [error formatting tests](../src/files/generated.rs) |

## Publish feature

| API | What to check |
| --- | --- |
| [`PendingOutput::{new,path,publish}`, `output::publish`](../src/output.rs) | [Reservation and producer admission](../src/output/reservation.rs), [publisher](../src/output/publication.rs) and [parent supervision](../proof/process/native_parent.rs) |
| `PublishReport`, `PublishOutcome`, `PublishError`, `PublicationOperation`, `UnpublishedCause`, `StagingCleanup` | [Report and error projection](../proof/output/public_publication.rs), [native sync and rename effects](../proof/output/publication_commit.rs), [cleanup](../proof/output/native_reservation.rs) |
