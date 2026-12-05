#![feature(proc_macro_hygiene)]

//! Verify the Rust modules shared with the production crate.

#[cfg(not(verus_keep_ghost))]
compile_error!("the verification root requires Verus ghost code");

#[macro_use]
#[path = "../src/proof_macros.rs"]
mod proof_macros;

mod trace;

#[cfg(pinned_elf)]
#[verus_verify]
mod artifact_exact_write;
#[cfg(pinned_elf)]
#[verus_verify]
mod elf_exact_read;
#[cfg(pinned_elf)]
#[verus_verify]
mod elf_typed_reads;
#[cfg(pinned_elf)]
#[verus_verify]
mod elf_wire_admission;
#[cfg(pinned_elf)]
#[verus_verify]
mod elf_wire_rows;
#[cfg(pinned_elf)]
#[verus_verify]
mod elf_wire_tables;
#[cfg(pinned_elf)]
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
    acquire => "../src/scratch/acquire.rs",
    blank => "../src/nix_store/blank.rs",
    bounds => "../src/response/bounds.rs",
    byte_edits => "../src/byte_edits.rs",
    bytes => "../src/bytes.rs",
    caller => "../src/process/caller.rs",
    child => "../src/process/child.rs",
    cleanup => "../src/scratch/cleanup.rs",
    command_words => "../src/process/command_words.rs",
    completion => "../src/process/completion.rs",
    decimal => "../src/decimal.rs",
    direct => "../src/files/direct.rs",
    elf => "../src/artifact/elf.rs",
    entry => "../src/process/entry.rs",
    file_bytes => "../src/file_bytes.rs",
    file_identity => "../src/file_identity.rs",
    group => "../src/process/group.rs",
    header => "../src/archive/header.rs",
    identity => "../src/process/identity.rs",
    include => "../src/response/include.rs",
    index => "../src/archive/index.rs",
    inheritance => "../src/files/inheritance.rs",
    inputs => "../src/files/inputs.rs",
    launch => "../src/process/launch.rs",
    layout => "../src/archive/layout.rs",
    lexical => "../src/nix_store/lexical.rs",
    load => "../src/response/load.rs",
    metadata => "../src/artifact/metadata.rs",
    metadata_cache => "../src/artifact/metadata_cache.rs",
    model => "../src/response/model.rs",
    option => "../src/response/option.rs",
    paths => "../src/response/paths.rs",
    positioned => "../src/nix_store/positioned.rs",
    prefix_map_parse => "../src/path_prefix_map/parse.rs",
    prepare => "../src/scratch/prepare.rs",
    producer => "../src/process/producer.rs",
    publication => "../src/output/publication.rs",
    quoting => "../src/quoting.rs",
    range => "../src/artifact/range.rs",
    read_budget => "../src/files/read_budget.rs",
    reap => "../src/process/reap.rs",
    remap => "../src/path_prefix_map/remap.rs",
    replay => "../src/response/replay.rs",
    reservation => "../src/output/reservation.rs",
    rewrite => "../src/artifact/rewrite.rs",
    scan => "../src/nix_store/scan.rs",
    sections => "../src/artifact/sections.rs",
    signals => "../src/process/signals.rs",
    stable_id => "../src/scratch/stable_id.rs",
    staged => "../src/files/staged.rs",
    supervision => "../src/process/supervision.rs",
    table_driver => "../src/artifact/table_driver.rs",
    thin => "../src/archive/thin.rs",
    unix_path => "../src/unix_path.rs",
    wake => "../src/process/wake.rs",
}

use vstd::prelude::*;

verus! {
    spec fn launched<M,A,P,E>(launch: Seq<launch::Event<M,A,P,child::WaitStatus,E>>, parent:i32, watched:M,
        report: launch::Report<child::WaitStatus,E>, outcome: Result<child::Outcome<child::WaitStatus,E>,E>) -> bool {
        &&& outcome == report.result()
        &&& report.cleanup == launch::cleanup_observed(launch)
        &&& report.unrestored_stop == launch::stop_observed(launch)
        &&& if launch.len() == 0 { report.outcome is Err } else {
            &&& launch[0] matches launch::Event::Saved(mask,action) &&
                launch.last() == launch::Event::Released(report.restoration) && report.restoration is Attempted &&
                launch::attempted(launch.drop_last(), parent, watched, mask, action, report.outcome)
        }
    }

    spec fn reaped_status<M,A,P,E>(launch: Seq<launch::Event<M,A,P,child::WaitStatus,E>>, status:child::WaitStatus) -> bool {
        &&& launch.len() == 9
        &&& status.0 == 0 ==> (launch.last() matches launch::Event::Released(signals::SignalRestoration::Attempted { disposition, mask }) && disposition is Ok && mask is Ok)
        &&& launch[1] matches launch::Event::Group(group) &&
            launch[5] matches launch::Event::Spawned(Ok(pid)) &&
            launch[7] matches launch::Event::Finished(target, accesses, cleanup, result, _, _) && {
                &&& result == Ok(status) && target == pid && cleanup.len() == 0
                &&& accesses.len() > 0 && accesses.last() == supervision::Access::Reap(pid,status)
                &&& child::decoded(status.0) == Some(child::Child::Exited(status))
                &&& identity::owned_accesses(accesses, cleanup, pid, group is Shared)
            }
    }

    proof fn reaped_from_launch<M,A,P,E>(launch: Seq<launch::Event<M,A,P,child::WaitStatus,E>>,
        parent:i32, watched:M, report:launch::Report<child::WaitStatus,E>, status:child::WaitStatus)
        requires launched(launch,parent,watched,report,Ok(child::Outcome::Exited(status))),
        ensures reaped_status(launch,status),
    {}

    /// A returning application that passes through run_then's result. The inputs
    /// are the postconditions of the actual launch, completion and entry drivers.
    proof fn supervised_process<M,A,P,L,T,C,E>(
        launch: Seq<launch::Event<M,A,P,child::WaitStatus,E>>, parent: i32, watched: M,
        report: launch::Report<child::WaitStatus,E>, outcome: Result<child::Outcome<child::WaitStatus,E>,E>,
        entry: Seq<entry::Event<L,T,C,E>>, callback: C, byte: u8,
        state: completion::CompletionState<E>, phase: completion::ExitPhase, forwarded: Result<i32,E>,
    )
        requires
            launched(launch,parent,watched,report,outcome),
            completion::completed(outcome, state, phase, forwarded),
            entry::returned(entry, callback, byte), entry.len() >= 3,
            entry[2] matches entry::Event::Called(_, _, r) && r == forwarded,
        ensures match outcome {
            Err(_) => byte == 1 && state is ReleasedOnError && phase is Ready,
            Ok(child::Outcome::LaunchFailed(_)) => byte == 127 && state is Discarded && phase is Ready,
            Ok(child::Outcome::Exited(status)) => {
                &&& reaped_status(launch,status)
                &&& if status.0 == 0 { state is Completed } else { state is Discarded }
                &&& match state {
                    completion::CompletionState::Completed(Err(_)) => byte == 1 && phase is Ready,
                    _ => match status.cause() {
                        child::Termination::Code(code) => byte == code && phase is Ready,
                        child::Termination::Signal(s) => byte == (128 + s) as u8 &&
                            phase == completion::ExitPhase::Raised(s),
                        child::Termination::Other => false,
                    },
                }
            },
        },
    {
        if let Ok(child::Outcome::Exited(status)) = outcome {
            reaped_from_launch(launch,parent,watched,report,status);
        }
        let raw = match outcome { Ok(child::Outcome::Exited(s)) => s.0, _ => 0 };
        entry::supervised_exit_byte(entry, callback, byte, raw, outcome, state, phase, forwarded);
    }

    /// Even an output lookup after preflight requires the direct child's exact zero wait word.
    proof fn edited_producer<M,A,Pid,P,H,C,E,Cmd,S>(
        launch: Seq<launch::Event<M,A,Pid,child::WaitStatus,E>>, parent:i32, watched:M,
        report: launch::Report<child::WaitStatus,E>, run: Option<(Cmd,S,producer::RunResult<E>)>, log: Seq<direct::Event<P,H,C,E>>,
        path:P, command:Cmd, scratch:S, editor:C, result:Result<direct::DirectEditOutcome<producer::RunResult<E>>,direct::DirectEditCause<E>>,
    )
        requires direct::produced(log,path,command,scratch,editor,run,result),
            run matches Some((_,_,r)) ==> r == report && launched(launch,parent,watched,report,report.result()),
        ensures log.len() > 1 ==> {
            &&& run == Some((command,scratch,report)) && report.result() == Ok(child::Outcome::Exited(child::WaitStatus(0)))
            &&& reaped_status(launch,child::WaitStatus(0))
            &&& log[1] matches direct::Event::Lookup(name,_) && name == path
            &&& log.len() > 3 ==> (log[3] matches direct::Event::Edit(file,size,called,_) ==> {
                &&& called == editor
                &&& log[2] matches direct::Event::Open(p,Ok((opened,entry))) &&
                    p == path && file == opened && size == entry.version.size
            })
            &&& result == Ok(direct::DirectEditOutcome::Edited) ==> log.len() == 5 && (log[3] matches direct::Event::Edit(file,_,_,Ok(())) &&
                (log[4] matches direct::Event::Close(h, direct::Close::Released | direct::Close::Interrupted) && h == file))
            &&& log.last() matches direct::Event::Unlink(p,reply) ==> {
                &&& p == path && (log.len() == 6 || log.len() == 7)
                &&& log[2] matches direct::Event::Open(_,Ok((_,opened))) &&
                    log[log.len()-2] matches direct::Event::Lookup(name,Ok(Some(current))) &&
                    name == path && current.regular && current.links == 1 && current.version.identity == opened.version.identity
                &&& result matches Err(direct::DirectEditCause::AfterEdit {operation,error,cleanup}) && {
                    &&& cleanup == match reply { Ok(()) => direct::DirectCleanup::Unlinked,
                        Err(e) => direct::DirectCleanup::UnlinkFailed(e) }
                    &&& match operation {
                        direct::EditOperation::Edit => log[3] matches direct::Event::Edit(_,_,_,Err(e)) && e == error,
                        direct::EditOperation::Close => log[4] matches direct::Event::Close(_,direct::Close::Failed(e)) && e == error,
                    }
                }
            }
        },
    {
        if log.len() > 1 { reaped_from_launch(launch,parent,watched,report,child::WaitStatus(0)); }
    }

    /// A rename attempt follows the caller's exact editor and sync on the opened staged file.
    proof fn published_producer<M,A,Pid,P,D,Cmd,S,C,H,E,B:producer::Builder<P,Command=Cmd,Error=E>>(
        launch: Seq<launch::Event<M,A,Pid,child::WaitStatus,E>>, parent:i32, watched:M,
        report: launch::Report<child::WaitStatus,E>, target:reservation::ReservationResult<P,D,E>, build:B, scratch:S, editor:C,
        run:Option<(Cmd,S,producer::RunResult<E>)>, state:completion::CompletionState<E>,
        log:Seq<publication::Event<P,H,C,E>>, result:Result<publication::PublishOutcome<producer::RunResult<E>>,publication::PublicationError<E>>,
    )
        requires reservation::performed(target,build,scratch,editor,run,state,log,result),
            run matches Some((_,_,observed)) ==> observed == report && launched(launch,parent,watched,report,report.result()),
        ensures log.len() > 0 ==> (target matches Ok(reserved) && {
            &&& reaped_status(launch,child::WaitStatus(0))
            &&& build.prepared(reserved.staged) matches Ok(command) &&
                run == Some((command,scratch,report)) && report.result() == Ok(child::Outcome::Exited(child::WaitStatus(0)))
            &&& log[0] matches publication::Event::Open(p,_) && p == reserved.staged
            &&& result == Ok(publication::PublishOutcome::PublishedDurably) ==> (log.len() == 9 && (log.last() matches publication::Event::Sync(_,Ok(()))))
            &&& log.len() > 7 ==> (log[7] matches publication::Event::Rename(from,to,parent,mode,r) && {
                &&& from == reserved.staged && to == reserved.destination && mode == reserved.mode
                &&& log[5] == publication::Event::Parent(to,Ok(parent))
                &&& log[0] matches publication::Event::Open(_,Ok(file)) && {
                    &&& log[1] matches publication::Event::Stat(h,Ok(opened)) && h == file && {
                        &&& opened.regular && opened.links == 1
                        &&& log[2] == publication::Event::Edit(file,opened.size,editor,Ok(()))
                        &&& log[4] matches publication::Event::Lookup(p,publication::Lookup::Present(current)) &&
                            p == from && current.regular && current.links == 1 && current.identity == opened.identity
                    }
                    &&& log[3] == publication::Event::Sync(file,Ok(()))
                    &&& log[6] matches publication::Event::Destination(dir,p,seen) && dir == parent && p == to &&
                        publication::authorized(mode,seen) is Ok
                }
                &&& match r {
                    Err(e) => log.len() == 8 && result == Err(publication::PublicationError::PublicationUnknown(e)),
                    Ok(()) => log.len() == 9 && (log[8] matches publication::Event::Sync(dir,sync) && dir == parent &&
                        result == match sync { Ok(()) => Ok(publication::PublishOutcome::PublishedDurably), Err(e) => Err(publication::PublicationError::PublishedDurabilityUnknown(e)) }),
                }
            })
        }),
    {
        if log.len() > 0 {
            reaped_from_launch(launch,parent,watched,report,child::WaitStatus(0));
        }
    }

    /// Exercise the contracts together with an arbitrary number of Unix words.
    fn gnu_round_trip(words: &[Vec<u8>])
        requires forall|i: int| 0 <= i < words.len() ==> !(#[trigger] words@[i]@.contains(0)),
    {
        let encoded = quoting::double_quoted_lines(words);
        let decoded = quoting::split_gnu(&encoded);
        assert(decoded matches Some(values) &&
            values@.map_values(|w: Vec<u8>| w@) == words@.map_values(|w: Vec<u8>| w@));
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
