# Public API proof index

Find an entry point below, then follow the link for its checked contract.
The [inventory](verification.md#work-status-and-next-steps) gives the
distinguishing checks and outstanding obligations. The [Linux model](io-model.md)
explains what an OS reply, callback or successful sync lets a caller infer.

## Base library

| API | What to check |
| --- | --- |
| `Archive::open`, `visit_headers`, `MemberHeader::date` | [Magic read, physical header offsets and first error](../proof/archive_api.rs) |
| `Archive::visit_thin_paths` | [Reader buffer](../proof/archive_thin_api.rs) and [ordered name borrows](../src/archive/thin.rs) |
| `Artifact::file`, `FileArtifact`, `size` | [Descriptor admission and sampled length](../proof/native_artifact.rs) |
| `Artifact::{read,write,rewrite}` | [Range, snapshot, editor and surviving bytes](../proof/native_artifact.rs) |
| `is_elf` | [Four-byte prefix and short inputs](../proof/artifact_read.rs) |
| `edit_elf_sections`, `edit_elf_sections_with_versions`, `ElfHeaderVersion` | [Reader and version policy](../proof/elf_wire_admission.rs) and [selected writes](../src/artifact/sections.rs) |
| `normalize_archive_metadata` | [Scan before writes](../proof/archive_metadata.rs) and [idempotence](../proof/archive_normal_form.rs) |
| `ByteEdits::{new,replace,finish}` | [Ordered splices and untouched gaps](../src/byte_edits.rs) |
| `StoreHash::{from_bytes,from_store_path,blank_in}` | [Hash alphabet, path components and exact substitution](../proof/public_values.rs) |
| `blank_store_hashes`, `contains_store_hash_candidate` | [Blanking](../src/nix_store/blank.rs) and [fixed-width scan](../proof/store_scan.rs) |
| `PathPrefixMap::{default,from_environment,parse,is_empty,remap}` | [Environment snapshot](../proof/public_values_environment.rs) and [last matching rule](../proof/public_values.rs) |
| `quoting::{Escape,split_words,push_double_quoted,double_quoted_lines}` | [Escape callbacks and byte encoding](../src/quoting.rs) |

## Wrapper feature

| API | What to check |
| --- | --- |
| `files::{descriptor_path,anonymous_file}`, `InputFiles::{default,stage,reserve,stage_rewrite}` | [Live descriptor, staged bytes and editor effects](../proof/public_files.rs) |
| `mapped_working_directory`, `same_file`, `special_file` | [Directory spelling and followed identity samples](../proof/public_files.rs) |
| `open_regular`, `FileVersion::{identity,len,is_empty}` | [Descriptor admission](../proof/response_open.rs) and [sampled fields](../src/file_identity.rs) |
| `read_regular` | [Read budget](../src/files/read_budget.rs) and [slot lifetime](../proof/response_input.rs) |
| `ReadError`, `StoreError`, `RewriteError` | [Failed operation, original cause and context](../proof/response_diagnostic.rs) |
| `GeneratedFile::{new,edit,rewrite_text}` | [Version, callback, close and cleanup](../proof/public_producer_direct.rs) |
| `response::{visit,visit_until,rewrite,rewrite_until}`, `Syntax`, `Gnu`, [`IncludeField::plain`](../src/response/bounds.rs), `Limits` | [Traversal prefix](../proof/response_walker.rs) and [GNU expansion](../proof/gnu_expansion.rs) |
| `option_group`, `OptionError` | [Operand consumption and errors](../src/response/option.rs) |
| `response::Error::{io_error,into_io_error,path,kind}` | [Path, source and diagnostic prefix](../proof/response_diagnostic.rs) |
| `ScratchDirectory::{acquire,acquire_with_marker,path,lease,release}`, drop | [Acquisition](../proof/scratch_public.rs), [lease and removal](../proof/scratch_lease.rs) |
| `StableId::{new,push,finish}` | [Byte framing and identifier](../src/scratch/stable_id.rs) |

### Commands and the static executable

| API | What to check |
| --- | --- |
| `wrap_tool!`, `save_invocation`, `caller_state`, `CallerState::restore` | [Startup capture](../proof/native_invocation.rs) and [command hooks](../proof/pre_exec.rs) |
| `Invocation`, `forward_main`, `wrapper_main`, [shim](../src/bin/tool-wrapper.rs) | [Launch arguments](../proof/library_entry.rs), [static forwarding](../proof/exec_runtime.rs) and [exit](../proof/static_exit.rs) |
| `Tool` name, launcher options, installed path, argv0 and vendor accessors | [Byte-preserving values and overrides](../proof/tool_values.rs) |
| `PreparedArgs::new`, `Tool::{with_prepared_args,command,command_from}` | [Captured inputs](../proof/command_materialization.rs) and [owner release](../proof/command_drop.rs) |
| `Tool::{forward,exec}` | [Image transfer or returning failure](../proof/public_exec.rs) |
| `Tool::{run_command,supervise,run_then}` | [Launch and restoration](../proof/native_parent.rs), [wait and cleanup](../proof/primary.rs), [completion gate](../proof/public_producer.rs) |
| `RunReport::{restoration_error,into_cli_status}`, `RunOutcome`, `ChildCleanup` | [Launch result](../src/process/launch.rs) and [CLI projection](../proof/report_cli.rs) |
| `SignalRestoration::{error,into_result}`, `UnrestoredStop` | [Restoration errors](../src/process/signals.rs) and [stopped child](../src/process/supervision.rs) |
| `WaitStatus` conversions and `exit_status` | [Wait word](../src/process/child.rs) and [signal propagation](../proof/native_exit_signal.rs) |
| `Tool::edit_output`, `DirectEditOutcome`, `DirectEditError` | [Producer report, edit and failure priority](../proof/public_producer_direct.rs) |

## Publish feature

`publish` enables `wrapper`. [PendingOutput](../proof/public_publication.rs)
covers reservation, `path` and `publish`. [Tool::publish_output](../proof/native_parent.rs)
connects the command to that protocol. [PublishReport](../src/output.rs)
separates the publication outcome from staging cleanup. The
[native history](../proof/native_publication_io.rs) records which file and
directory were synced and whether the rename was acknowledged.
