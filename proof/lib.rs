#![feature(proc_macro_hygiene, sized_hierarchy)]

//! Verify the Rust modules shared with the production crate.

#[cfg(not(verus_keep_ghost))]
compile_error!("the verification root requires Verus ghost code");

#[macro_use]
#[path = "../src/proof_macros.rs"]
mod proof_macros;

#[verus_verify]
#[path = "process/public_producer.rs"]
mod public_producer;
#[verus_verify]
#[path = "files/public_values.rs"]
mod public_values;

#[verus_verify]
#[path = "platform/native_metadata.rs"]
mod native_metadata;
#[path = "platform/native_mkdir.rs"]
mod native_mkdir;
#[verus_verify]
#[path = "platform/native_path_status.rs"]
mod native_path_status;

#[verus_verify]
#[path = "platform/native_directory.rs"]
mod native_directory;
#[verus_verify]
#[path = "platform/native_dirstream.rs"]
mod native_dirstream;

#[verus_verify]
#[path = "process/command_drop.rs"]
mod command_drop;
#[verus_verify]
#[path = "process/command_runtime.rs"]
mod command_runtime;

#[verus_verify]
#[path = "process/library_entry.rs"]
mod library_entry;
#[verus_verify]
#[path = "process/supervised_command.rs"]
mod supervised_command;

#[verus_verify]
#[path = "process/command_setup.rs"]
mod command_setup;

#[verus_verify]
#[path = "process/child_setup.rs"]
mod child_setup;

#[verus_verify]
#[path = "process/startup_path.rs"]
mod startup_path;

#[verus_verify]
#[path = "process/pre_exec.rs"]
mod pre_exec;

#[verus_verify]
#[path = "process/launch_channel.rs"]
mod launch_channel;

#[verus_verify]
#[path = "process/musl_startup.rs"]
mod musl_startup;

#[verus_verify]
#[path = "output/native_reservation.rs"]
mod native_reservation;
#[verus_verify]
#[path = "platform/path_coordinates.rs"]
mod path_coordinates;
#[verus_verify]
#[path = "output/public_publication.rs"]
mod public_publication;

#[verus_verify]
#[path = "output/native_commit.rs"]
mod native_commit;
#[path = "platform/native_named_entry.rs"]
mod native_named_entry;
#[path = "platform/native_unlink.rs"]
mod native_unlink;

#[verus_verify]
#[path = "files/native_direct_output.rs"]
mod native_direct_output;

#[path = "../src/files/open.rs"]
mod installed_open;
#[verus_verify]
#[path = "output/native_publication_io.rs"]
mod native_publication_io;
#[verus_verify]
#[path = "output/publication_commit.rs"]
mod publication_commit;

#[path = "../src/process/forwarding.rs"]
mod forwarding;
#[verus_verify]
#[path = "process/job.rs"]
mod job;
#[verus_verify]
#[path = "process/native_forward.rs"]
mod native_forward;
#[verus_verify]
#[path = "process/primary.rs"]
mod primary;
#[verus_verify]
#[path = "process/routing.rs"]
mod routing;

#[verus_verify]
#[path = "platform/native_fcntl.rs"]
mod native_fcntl;
#[path = "process/native_invocation.rs"]
mod native_invocation;
#[verus_verify]
#[path = "process/native_task.rs"]
mod native_task;

#[path = "platform/fork_mask.rs"]
mod fork_mask;
#[verus_verify]
#[path = "process/native_signals.rs"]
mod native_signals;
#[path = "platform/raw_sigaction.rs"]
mod raw_sigaction;
#[path = "platform/raw_signals.rs"]
mod raw_signals;

#[verus_verify]
#[path = "../src/diagnostic.rs"]
mod diagnostic;

#[verus_verify]
#[path = "platform/native_diagnostic.rs"]
mod native_diagnostic;

#[verus_verify]
#[path = "platform/quoted_path.rs"]
mod quoted_path;
#[verus_verify]
#[path = "response/response_diagnostic.rs"]
mod response_diagnostic;
#[verus_verify]
#[path = "scratch/scratch_diagnostic.rs"]
mod scratch_diagnostic;

#[verus_verify]
#[path = "process/diagnostic_exit.rs"]
mod diagnostic_exit;
#[verus_verify]
#[path = "process/public_exec.rs"]
mod public_exec;

#[verus_verify]
#[path = "process/static_exit.rs"]
mod static_exit;

#[verus_verify]
#[path = "process/native_child.rs"]
mod native_child;
#[verus_verify]
#[path = "process/native_wait.rs"]
mod native_wait;

#[verus_verify]
#[path = "process/native_delivery.rs"]
mod native_delivery;
#[verus_verify]
#[path = "process/native_exit_signal.rs"]
mod native_exit_signal;
#[verus_verify]
#[path = "process/native_stop.rs"]
mod native_stop;
#[verus_verify]
#[path = "process/report_cli.rs"]
mod report_cli;

#[verus_verify]
#[path = "process/native_group.rs"]
mod native_group;

#[verus_verify]
#[path = "process/native_pipes.rs"]
mod native_pipes;

#[verus_verify]
#[path = "process/native_stdio_guard.rs"]
mod native_stdio_guard;

#[path = "../src/process/stdio.rs"]
#[verus_verify]
mod stdio_guard;

#[verus_verify]
#[path = "archive/archive_metadata.rs"]
mod archive_metadata;
#[path = "../src/archive/read.rs"]
#[verus_verify]
mod archive_read;
#[verus_verify]
#[path = "archive/archive_thin_api.rs"]
mod archive_thin_api;
#[verus_verify]
#[path = "artifact/artifact_exact_write.rs"]
mod artifact_exact_write;
#[verus_verify]
#[path = "artifact/artifact_read.rs"]
mod artifact_read;
#[path = "../src/process/linux/child_hook.rs"]
mod child_hook;
#[verus_verify]
#[path = "artifact/elf_exact_read.rs"]
mod elf_exact_read;
#[verus_verify]
#[path = "artifact/elf_wire_admission.rs"]
mod elf_wire_admission;
#[verus_verify]
#[path = "artifact/elf_wire_rows.rs"]
mod elf_wire_rows;
#[verus_verify]
#[path = "artifact/elf_wire_tables.rs"]
mod elf_wire_tables;
#[verus_verify]
#[path = "process/exec_runtime.rs"]
mod exec_runtime;
#[path = "platform/execvp.rs"]
mod execvp;
#[path = "platform/linux_hook_abi.rs"]
mod linux_hook_abi;
#[verus_verify]
#[path = "process/native_arguments.rs"]
mod native_arguments;
#[verus_verify]
#[path = "artifact/native_artifact.rs"]
mod native_artifact;
#[verus_verify]
#[path = "../src/artifact/object_header.rs"]
mod object_header;
#[path = "../src/artifact/object_layout.rs"]
mod object_layout;
#[verus_verify]
#[path = "../src/artifact/object_row.rs"]
mod object_row;
#[path = "../src/artifact/owned_read.rs"]
mod owned_read;
#[verus_verify]
#[path = "files/public_files.rs"]
mod public_files;
#[path = "../src/files/regular_file.rs"]
mod regular_file;
#[verus_verify]
#[path = "files/response_open.rs"]
mod response_open;
#[verus_verify]
#[path = "files/response_stage.rs"]
mod response_stage;
#[verus_verify]
#[path = "files/response_take.rs"]
mod response_take;
#[verus_verify]
#[path = "response/response_walker.rs"]
mod response_walker;
#[verus_verify]
#[path = "scratch/scratch_lease.rs"]
mod scratch_lease;
pub(crate) use scratch_lease::acquisition::acquire;
pub(crate) use scratch_lease::cleanup;
#[path = "platform/std_child.rs"]
mod std_child;
#[path = "platform/std_command.rs"]
mod std_command;
#[path = "platform/std_os_str.rs"]
mod std_os_str;
#[path = "platform/std_path.rs"]
mod std_path;
#[path = "platform/std_terminal.rs"]
mod std_terminal;
#[path = "platform/std_wait.rs"]
mod std_wait;
#[verus_verify]
#[path = "artifact/transfers.rs"]
mod transfers;

// Verify each production module by default, including its ordinary Rust types.
macro_rules! verified_modules {
    ($($name:ident => $source:literal),* $(,)?) => {$(
        #[verus_verify]
        #[path = $source]
        mod $name;
    )*};
}

verified_modules! {
    installed_tempdir => "../src/output/directory.rs",
    artifact_admission => "../src/artifact/admission.rs",
    artifact_storage => "../src/artifact/storage.rs",
    artifact_positioned_file => "../src/artifact/positioned_file.rs",
    blank => "../src/nix_store/blank.rs",
    arguments => "../src/process/arguments.rs",
    bounds => "../src/response/bounds.rs",
    byte_edits => "../src/byte_edits.rs",
    bytes => "../src/bytes.rs",
    caller => "../src/process/caller.rs",
    caller_hook => "../src/process/caller_hook.rs",
    child => "../src/process/child.rs",
    command_words => "../src/process/command_words.rs",
    completion => "../src/process/completion.rs",
    decimal => "../src/decimal.rs",
    direct => "../src/files/direct.rs",
    elf => "../src/artifact/elf.rs",
    entry => "../src/process/entry.rs",
    exec => "../src/process/exec.rs",
    file_bytes => "../src/file_bytes.rs",
    file_identity => "../src/file_identity.rs",
    group => "../src/process/group.rs",
    header => "../src/archive/header.rs",
    invoke => "../src/invoke.rs",
    include => "../src/response/include.rs",
    issue => "../src/response/issue.rs",
    index => "../src/archive/index.rs",
    inheritance => "../src/files/inheritance.rs",
    inputs => "../src/files/inputs.rs",
    launch => "../src/process/launch.rs",
    layout => "../src/archive/layout.rs",
    lexical => "../src/nix_store/lexical.rs",
    nix_store => "../src/nix_store.rs",
    load => "../src/response/load.rs",
    metadata => "../src/artifact/metadata.rs",
    model => "../src/response/model.rs",
    chronology => "../src/response/chronology.rs",
    observations => "../src/response/observations.rs",
    option => "../src/response/option.rs",
    paths => "../src/response/paths.rs",
    positioned => "../src/nix_store/positioned.rs",
    path_prefix_map => "../src/path_prefix_map.rs",
    prefix_map_parse => "../src/path_prefix_map/parse.rs",
    prepare => "../src/scratch/prepare.rs",
    producer => "../src/process/producer.rs",
    publication => "../src/output/publication.rs",
    quoting => "../src/quoting.rs",
    read_budget => "../src/files/read_budget.rs",
    reap => "../src/process/reap.rs",
    remap => "../src/path_prefix_map/remap.rs",
    replay => "../src/response/replay.rs",
    reservation => "../src/output/reservation.rs",
    rewrite => "../src/artifact/rewrite.rs",
    scan => "../src/nix_store/scan.rs",
    scratch_cursor => "../src/scratch/cursor.rs",
    sections => "../src/artifact/sections.rs",
    signals => "../src/process/signals.rs",
    stable_id => "../src/scratch/stable_id.rs",
    staged => "../src/files/staged.rs",
    supervision => "../src/process/supervision.rs",
    table_driver => "../src/artifact/table_driver.rs",
    tool => "../src/process/tool.rs",
    thin => "../src/archive/thin.rs",
    unix_path => "../src/unix_path.rs",
    waiting => "../src/process/waiting.rs",
    wake => "../src/process/wake.rs",
}

use vstd::prelude::*;

verus! {
    spec fn owned_wait_status<S:raw_sigaction::Kernel,const MUSL:bool,E:child::WaitError>(
        stage:launch::Stage<signals::Mask,E>, io:&native_signals::LinuxSignalIo<S,MUSL>, report:launch::Report<E>, status:child::WaitStatus,
    ) -> bool {
        let end = signals::restore_start(io);
        let history = io.chronology().take(end);
        &&& report.outcome == launch::CommandResult::Exited(status)
        &&& stage matches launch::Stage::Spawned(admitted, _) && admitted.pid > 0 && admitted.pipes() == (false,false)
            && admitted.first < end <= io.chronology().len()
            && supervision::returned_wait::<E>(admitted,history,signals::restore_schedule(io),native_wait::FLAGS,Ok(child::Child::Exited(status)))
    }

    spec fn reaped_status<S:raw_sigaction::Kernel,const MUSL:bool,E:child::WaitError>(
        stage:launch::Stage<signals::Mask,E>, io:&native_signals::LinuxSignalIo<S,MUSL>, report:launch::Report<E>, status:child::WaitStatus,
    ) -> bool {
        &&& owned_wait_status(stage,io,report,status)
        &&& status.0 == 0 ==> (report.restoration matches signals::SignalRestoration::Attempted { disposition, mask } && disposition is Ok && mask is Ok)
    }

    /// A returning application that passes through run_then's result. The inputs
    /// are the postconditions of the actual launch, completion and entry drivers.
    proof fn supervised_process<P:raw_sigaction::Kernel,const MUSL:bool,K,E:child::WaitError,I:entry::Report<E>>(
        stage: launch::Stage<signals::Mask,E>, watched: signals::Mask, io:&native_signals::LinuxSignalIo<P,MUSL>, pipe_error:E,
        report: launch::Report<E>, outcome: Result<child::Outcome<E>,E>,
        before:&I, after:&I, projected:i32, byte:u8,
        state: completion::CompletionState<K,E>, completed_callback: K, directive:Result<completion::ExitDirective,E>, forwarded: Result<i32,E>,
    )
        requires
            launch::reported(stage,watched,pipe_error,report,io), outcome == report.result(),
            producer::finished(outcome,state,completed_callback,directive),
            forwarded == match directive {
                Err(error) => Err(error),
                Ok(completion::ExitDirective::Code(code)) => Ok(code),
                Ok(completion::ExitDirective::Wait(status)) => Ok(completion::returning_code(status)),
            },
            entry::completed(before,after,forwarded,1i32,projected), byte == projected as u8,
        ensures
            forall|error:E| (#[trigger] report.cli_error(error)
                || state == completion::CompletionState::Completed(completed_callback,Err(error)))
                == (byte == 1 && forwarded == Err(error) && before.reported(after,error)),
            report.outcome is LaunchFailed ==> byte == 127 && before == after && forwarded == Ok(127),
            byte == match outcome {
                Ok(child::Outcome::LaunchFailed(_)) => entry::LAUNCH_FAILED as u8,
                Ok(child::Outcome::Exited(status)) if !(state matches completion::CompletionState::Completed(_,Err(_))) =>
                    match status.cause() {
                        child::Termination::Code(code) => code,
                        child::Termination::Signal(signal) => (128 + signal) as u8,
                        child::Termination::Other => 1,
                    },
                _ => 1,
            },
            outcome matches Ok(child::Outcome::Exited(status)) ==> reaped_status(stage,io,report,status),
    {
        assert(child::WaitStatus(0).cause() == child::Termination::Code(0)) by(compute_only);
    }

    /// Rendering accepts arbitrary bytes. The GNU decoder rejects them
    /// exactly when at least one word contains a NUL.
    fn gnu_round_trip(words: &[Vec<u8>]) {
        let encoded = quoting::double_quoted_lines(words);
        let decoded = quoting::split_gnu(&encoded);
        assert(quoting::split_bytes(decoded) == if exists|i:int| 0 <= i < words.len()
            && #[trigger] words@[i]@.contains(0) { None } else { Some(quoting::word_bytes(words@)) });
    }

    /// A client may run the public normalizer again on an already edited buffer.
    fn normalize_twice(bytes: &mut [u8])
        ensures !scan::has_candidate(final(bytes)@),
    {
        blank::blank_store_hashes(bytes);
        let ghost once = bytes@;
        let changed_again = blank::blank_store_hashes(bytes);
        assert(!changed_again && bytes@ == once);
    }

    /// Two ordered replacements leave the original prefix, middle and suffix intact.
    fn two_edits(input: &[u8], a: usize, b: usize, c: usize, d: usize, first: &[u8], second: &[u8])
        requires a <= b <= c <= d <= input.len(),
    {
        let mut edits = byte_edits::ByteEdits::new(input);
        edits.replace(a..b, first);
        edits.replace(c..d, second);
        let result = edits.finish();
        proof {
            reveal(byte_edits::splice);
            let prefix = input@.take(a as int) + first@;
            let intermediate = prefix + input@.skip(b as int);
            assert(intermediate.take(prefix.len() + c - b) =~= prefix + input@.subrange(b as int, c as int));
            assert(intermediate.skip(prefix.len() + d - b) =~= input@.skip(d as int));
            assert(result matches Some(bytes) && bytes@ == prefix + input@.subrange(b as int, c as int)
                + second@ + input@.skip(d as int));
        }
    }
}
