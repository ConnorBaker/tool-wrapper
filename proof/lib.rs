#![feature(proc_macro_hygiene, sized_hierarchy)]

//! Verify the Rust modules shared with the production crate.

#[cfg(not(verus_keep_ghost))]
compile_error!("the verification root requires Verus ghost code");

#[macro_use]
#[path = "../src/proof_macros.rs"]
mod proof_macros;

mod trace;

#[verus_verify]
#[path = "../src/files/generated_state.rs"]
mod generated_file;
#[verus_verify]
mod public_producer;
#[verus_verify]
mod public_values;

#[verus_verify]
mod native_metadata;
mod native_mkdir;
#[verus_verify]
mod native_path_status;

#[verus_verify]
mod native_directory;
#[verus_verify]
mod native_dirstream;

#[verus_verify]
mod command_drop;
#[verus_verify]
mod command_runtime;

#[verus_verify]
mod library_entry;
#[verus_verify]
mod supervised_command;

#[verus_verify]
mod command_setup;

#[verus_verify]
mod child_setup;

#[verus_verify]
mod startup_path;

#[verus_verify]
mod pre_exec;

#[verus_verify]
mod launch_channel;

#[verus_verify]
mod musl_startup;

#[verus_verify]
mod native_reservation;
#[verus_verify]
mod path_coordinates;
#[verus_verify]
mod public_publication;

#[verus_verify]
mod native_commit;
mod native_named_entry;
mod native_unlink;

#[verus_verify]
mod native_direct_output;

#[path = "../src/files/open.rs"]
mod installed_open;
#[verus_verify]
mod native_publication_io;

#[path = "../src/process/forwarding.rs"]
mod forwarding;
#[verus_verify]
mod job;
#[verus_verify]
mod native_forward;
#[verus_verify]
mod primary;
#[verus_verify]
mod routing;

#[verus_verify]
mod native_fcntl;
mod native_invocation;
#[verus_verify]
mod native_task;

mod fork_mask;
#[verus_verify]
mod native_signals;
mod raw_sigaction;
mod raw_signals;

#[verus_verify]
#[path = "../src/diagnostic.rs"]
mod diagnostic;

#[verus_verify]
mod native_diagnostic;

#[verus_verify]
mod quoted_path;
#[verus_verify]
mod response_diagnostic;
#[verus_verify]
mod scratch_diagnostic;

#[verus_verify]
mod diagnostic_exit;
#[verus_verify]
mod public_exec;

#[verus_verify]
mod static_exit;

#[verus_verify]
mod native_child;
#[verus_verify]
mod native_wait;

#[verus_verify]
mod native_delivery;
#[verus_verify]
mod native_exit_signal;
#[verus_verify]
mod native_stop;
#[verus_verify]
mod report_cli;

#[verus_verify]
mod native_group;

#[verus_verify]
mod native_pipes;

#[verus_verify]
mod native_stdio_guard;

#[path = "../src/process/stdio.rs"]
#[verus_verify]
mod stdio_guard;

#[verus_verify]
mod archive_metadata;
#[path = "../src/archive/read.rs"]
#[verus_verify]
mod archive_read;
#[verus_verify]
mod archive_thin_api;
#[verus_verify]
mod artifact_exact_write;
#[verus_verify]
mod artifact_read;
#[path = "../src/process/linux/child_hook.rs"]
mod child_hook;
#[verus_verify]
mod elf_exact_read;
#[verus_verify]
mod elf_wire_admission;
#[verus_verify]
mod elf_wire_rows;
#[verus_verify]
mod elf_wire_tables;
#[verus_verify]
mod exec_runtime;
mod execvp;
mod linux_hook_abi;
#[verus_verify]
mod native_arguments;
#[verus_verify]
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
mod public_files;
#[path = "../src/files/regular_file.rs"]
mod regular_file;
#[verus_verify]
mod response_open;
#[verus_verify]
mod response_stage;
#[verus_verify]
mod response_take;
#[verus_verify]
mod response_walker;
#[verus_verify]
mod scratch_lease;
pub(crate) use scratch_lease::acquisition::acquire;
pub(crate) use scratch_lease::cleanup;
mod std_child;
mod std_command;
mod std_os_str;
mod std_path;
mod std_terminal;
mod std_wait;
#[verus_verify]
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
    render => "../src/response/render.rs",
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
    spec fn owned_wait_status<S:signals::SignalIo<Error=E>,E:child::WaitError>(
        stage:launch::Stage<S::Mask,E>, io:&S, report:launch::Report<E>, status:child::WaitStatus,
    ) -> bool {
        let end = signals::restore_start(io);
        let history = io.chronology().take(end);
        &&& report.outcome == launch::CommandResult::Exited(status)
        &&& stage matches launch::Stage::Spawned(admitted, _) && admitted.pid > 0 && admitted.pipes() == (false,false)
            && admitted.first < end <= io.chronology().len()
            && supervision::returned_wait::<E>(admitted,history,signals::restore_schedule(io),native_wait::FLAGS,Ok(child::Child::Exited(status)))
    }

    spec fn reaped_status<S:signals::SignalIo<Error=E>,E:child::WaitError>(
        stage:launch::Stage<S::Mask,E>, io:&S, report:launch::Report<E>, status:child::WaitStatus,
    ) -> bool {
        &&& owned_wait_status(stage,io,report,status)
        &&& status.0 == 0 ==> (report.restoration matches signals::SignalRestoration::Attempted { disposition, mask } && disposition is Ok && mask is Ok)
    }

    /// A returning application that passes through run_then's result. The inputs
    /// are the postconditions of the actual launch, completion and entry drivers.
    proof fn supervised_process<P:launch::Parent<Error=E>,L,T,C,K,E:child::WaitError>(
        stage: launch::Stage<P::Mask,E>, watched: P::Mask, io:&P::Signals,
        report: launch::Report<E>, outcome: Result<child::Outcome<E>,E>,
        entry: Seq<entry::Event<L,T,C,E>>, callback: C, byte: u8,
        state: completion::CompletionState<K,E>, completed_callback: K, directive:Result<completion::ExitDirective,E>, forwarded: Result<i32,E>,
    )
        requires
            launch::reported(stage,watched,P::pipe_diagnostic(),report,io), outcome == report.result(),
            producer::finished(outcome,state,completed_callback,directive),
            forwarded == match directive {
                Err(error) => Err(error),
                Ok(completion::ExitDirective::Code(code)) => Ok(code),
                Ok(completion::ExitDirective::Wait(status)) => Ok(completion::returning_code(status)),
            },
            entry::returned(entry, callback, byte), entry.len() >= 3,
            entry[2] matches entry::Event::Called(_, _, r) && r == forwarded,
        ensures
            forall|error:E| (#[trigger] report.cli_error(error)
                || state == completion::CompletionState::Completed(completed_callback,Err(error)))
                == (byte == 1 && entry.len() == 4 && entry[3] == entry::Event::Reported(error)),
            report.outcome is LaunchFailed ==> byte == 127 && entry.len() == 3,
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

    /// A refused report returns intact after the unused editor retires.
    /// Only a restored zero exit permits another output lookup.
    proof fn edited_producer<L:launch::Parent<Error=E>,P,H,C,E: child::WaitError,Cmd,S>(
        stage: launch::Stage<L::Mask,E>, watched:L::Mask, io:&L::Signals,
        report: launch::Report<E>, run: Option<(Cmd,S,producer::Report<E>)>, log: Seq<direct::Event<P,H,C,E>>,
        path:P, command:Cmd, scratch:S, editor:C, result:Result<direct::DirectEditOutcome<producer::Report<E>>,direct::DirectEditCause<E>>,
    )
        requires direct::produced(log,path,editor,if run is Some { Some(report) } else { None },result),
            run matches Some(observed) ==> observed == (command,scratch,report)
                && launch::reported(stage,watched,L::pipe_diagnostic(),report,io),
        ensures (log.len() > 1) == (run is Some),
            log.len() > 1 ==> {
                &&& run == Some((command,scratch,report))
                &&& (log[1] is Lookup) == (report.result() == Ok(child::Outcome::Exited(child::WaitStatus(0))))
                &&& !(log[1] is Lookup) ==> direct::unused_at(log,1,editor)
                    && result == Ok(direct::DirectEditOutcome::ProducerReturned(report))
            },
            log.len() > 1 && log[1] is Lookup ==> {
            let selected = match (log[0], log[1]) {
                (direct::Event::Lookup(_,before), direct::Event::Lookup(_,Ok(Some(after))))
                    if after.regular && after.links == 1 &&
                        (direct::initial(before) matches Ok(original) && Some(after.version) != original) => Some(after.version),
                _ => None,
            };
            let admitted = if log.len() <= 2 { None } else { match log[2] {
                direct::Event::Open(p,Ok((file,entry))) if p == path && entry.regular && entry.links == 1 &&
                    selected == Some(entry.version) => Some((file,entry.version.size)),
                _ => None,
            }};
            &&& reaped_status(stage,io,report,child::WaitStatus(0))
            &&& log[1] matches direct::Event::Lookup(name,_) && name == path
            &&& (log.len() > 2 && log[2] is Open) == (selected is Some)
            &&& (log.len() > 3 && log[3] is Edit) == (log.len() > 2 && admitted is Some)
            &&& log.len() > 2 ==> (log[2] matches direct::Event::Open(_,Ok((owner,_))) ==>
                match log[direct::file_retirement(log)] {
                    direct::Event::Close(file,_) | direct::Event::Abandon(file,()) => file == owner,
                    _ => false,
                })
            &&& (forall|i:int| 0 <= i < log.len() ==> match #[trigger] log[i] {
                direct::Event::Edit(..) => i == 3,
                direct::Event::Unlink(..) => i + 2 == log.len(),
                direct::Event::Abandon(..) => i == direct::file_retirement(log),
                _ => true,
            })
            &&& log.len() > 3 ==> (log[3] matches direct::Event::Edit(file,size,called,_) ==>
                called == editor && admitted == Some((file,size)))
            &&& result == Ok(direct::DirectEditOutcome::Edited) ==> log.len() == 5 && (log[3] matches direct::Event::Edit(file,_,_,Ok(Ok(()))) &&
                (log[4] matches direct::Event::Close(h, Ok(())) && h == file))
            &&& log.last() matches direct::Event::Close(file,Err(error)) ==> {
                &&& log.len() == 5 && result == Err(direct::DirectEditCause::CloseFailed(error))
                &&& log[3] matches direct::Event::Edit(h,_,_,Ok(Ok(()))) && file == h
            }
            &&& log.len() > 3 ==> (log[3] matches direct::Event::Edit(_,_,_,Ok(Err(error))) ==> {
                &&& log.len() >= 6
                &&& result matches Err(direct::DirectEditCause::EditFailed {error: e, ..}) && e == error
            })
            &&& log.len() == 7 ==> (log[5] matches direct::Event::Unlink(p,file,reply) ==> {
                &&& p == path
                &&& log[2] matches direct::Event::Open(_,Ok((opened_file,opened))) && file == opened_file &&
                    (log[4] matches direct::Event::Lookup(name,Ok(Some(current))) && name == path &&
                        current.regular && current.links == 1 && current.version.identity == opened.version.identity)
                &&& log[3] matches direct::Event::Edit(h,_,_,Ok(Err(error))) && h == file &&
                    result == Err(direct::DirectEditCause::EditFailed { error, cleanup: match reply {
                        Ok(()) => direct::DirectCleanup::Unlinked, Err(e) => direct::DirectCleanup::UnlinkFailed(e),
                    } })
            })
        },
    {}

    /// A rename attempt follows the caller's exact editor and sync on the opened staged file.
    proof fn published_producer<L:launch::Parent<Error=E>,P:publication::PublicationPath,D,Cmd,C,H,E:child::WaitError,B:FnOnce(&P)->Result<Cmd,E>>(
        stage: launch::Stage<L::Mask,E>, watched:L::Mask, io:&L::Signals,
        report: launch::Report<E>, target:reservation::ReservationResult<P,D,E>, build:B, editor:C,
        run:Option<(Cmd,producer::Report<E>)>,
        log:Seq<publication::Event<P,H,C,E>>, result:Result<publication::PublishOutcome<producer::Report<E>>,publication::PublicationError<E>>,
    )
        requires reservation::performed(target,build,editor,run,log,result),
            run matches Some((_,observed)) ==> observed == report && launch::reported(stage,watched,L::pipe_diagnostic(),report,io),
        ensures log.len() > 0 ==> (target matches Ok(reserved) && {
            &&& reaped_status(stage,io,report,child::WaitStatus(0))
            &&& run matches Some((command,observed)) && observed == report &&
                build.ensures((reserved.staged.path_value(),),Ok(command)) && report.result() == Ok(child::Outcome::Exited(child::WaitStatus(0)))
            &&& log[0] matches publication::Event::Open(p,_) && p == *reserved.staged.path_value()
            &&& log.len() > 1 && (log[1] matches publication::Event::Stat(_,Ok(entry)) && entry.regular && entry.links == 1)
                ==> log.len() > 2
            &&& log.len() > 2 ==> (log[2] matches publication::Event::Edit(_,_,_,Ok(Ok(())))) ==> log.len() > 3
            &&& log.len() > 6 && (log[6] matches publication::Event::Destination(_,_,seen) && publication::authorized(reserved.mode,seen) is Ok)
                ==> log.len() > 7
            &&& (forall|i:int| 0 <= i < log.len() && (#[trigger] log[i]) is Rename ==> i == 7)
            &&& log.len() > 2 ==> (match log[2] {
                publication::Event::Edit(_,_,_,Err(e)) => log.len() == 3 &&
                    result == Err(publication::PublicationError::NotPublished(
                        publication::UnpublishedCause::Io(publication::PublicationOperation::PrepareArtifact,e))),
                publication::Event::Edit(_,_,_,Ok(Err(e))) => log.len() == 3 &&
                    result == Err(publication::PublicationError::NotPublished(
                        publication::UnpublishedCause::Io(publication::PublicationOperation::EditArtifact,e))),
                _ => true,
            })
            &&& result == Ok(publication::PublishOutcome::PublishedDurably) ==> (log.len() == 9 && (log.last() matches publication::Event::Sync(_,Ok(()))))
            &&& log.len() > 7 ==> (log[7] matches publication::Event::Rename(from,parent,name,exclusive,r) && {
                &&& from == *reserved.staged.path_value() && exclusive == (reserved.mode is Create)
                &&& name == reserved.staged.destination().1 &&
                    log[5] == publication::Event::Parent(reserved.staged.destination().0,Ok(parent))
                &&& log[0] matches publication::Event::Open(_,Ok(file)) && {
                    &&& log[1] matches publication::Event::Stat(h,Ok(opened)) && h == file && {
                        &&& opened.regular && opened.links == 1
                        &&& log[2] == publication::Event::Edit(file,opened.version.size,editor,Ok(Ok(())))
                        &&& log[4] matches publication::Event::Lookup(p,publication::Lookup::Present(current)) &&
                            p == from && current.regular && current.links == 1 && current.version.identity == opened.version.identity
                    }
                    &&& log[3] == publication::Event::Sync(file,Ok(()))
                    &&& log[6] matches publication::Event::Destination(dir,p,seen) && dir == parent && p == name &&
                        publication::authorized(reserved.mode,seen) is Ok
                }
                &&& match r {
                    Err(e) => log.len() == 8 && result == Err(publication::PublicationError::PublicationUnknown(e)),
                    Ok(()) => log.len() == 9 && (log[8] matches publication::Event::Sync(dir,sync) && dir == parent &&
                        result == match sync { Ok(()) => Ok(publication::PublishOutcome::PublishedDurably), Err(e) => Err(publication::PublicationError::PublishedDurabilityUnknown(e)) }),
                }
            })
        }),
    {}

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
