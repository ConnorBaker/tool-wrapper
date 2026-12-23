//! Supervised launch in the parent, and the hook that returns to exec in the child.

use super::child::WaitStatus;
#[cfg(verus_keep_ghost)]
use super::child::{Outcome, WaitError};
use super::entry::LAUNCH_FAILED;
use super::group;
#[cfg(not(verus_keep_ghost))]
use super::linux::{self as parent, pipe_error};
use super::reap::{self, ChildCleanup};
use super::signals::{self, SignalRestoration, UnrestoredStop};
use super::supervision;
#[cfg(verus_keep_ghost)]
use crate::inheritance::{self, OpenFile, Table};
#[cfg(verus_keep_ghost)]
use crate::native_stdio_guard::{last_channel, last_origin};
#[cfg(verus_keep_ghost)]
use crate::{
    native_child::pipe_error,
    native_pipes::{
        Command as Program, Lease,
        native_parent::{self as parent, ForkTimeline, LinuxLaunch},
    },
    native_signals::{Action, LinuxSignalIo},
    native_wait::Error,
    raw_sigaction::Kernel as SignalKernel,
    signals::{Mask, SignalState},
    wake::{Scheduled, Timeline},
};
#[cfg(not(verus_keep_ghost))]
use libc::{sigaction as Action, sigset_t as Mask};
#[cfg(not(verus_keep_ghost))]
use std::{fs::File as Lease, io::Error, process::Command as Program};
use std::{io, os::unix::process::CommandExt, process::Command};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Append a callback that is safe to run during Unix process preparation.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(ensures
    crate::std_command::registered(old(command),final(command),crate::std_command::callback_id(callback)),
    crate::std_command::stored_callback(callback),
))]
pub(crate) unsafe fn register_hook<F: FnMut() -> io::Result<()> + Send + Sync + 'static>(
    command: &mut Command,
    callback: F,
) {
    // SAFETY: The caller supplies the post-fork safety guarantee for the callback.
    unsafe { command.pre_exec(callback) };
}

// The installed closure takes ownership of the saved state. Only this module
// constructs or interprets the child's copy.
#[derive(Clone, Copy)]
pub(super) struct ChildSetup {
    parent: i32,
    mask: Mask,
    action: Action,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ChildSetup {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(signals).native is Some,
        ensures signals::restored(old(signals),final(signals),self.mask,self.action,r),
            r.first() matches Err(e) ==> e is Os,
    ))]
    fn restore<
        #[cfg(verus_keep_ghost)] S: SignalKernel,
        #[cfg(verus_keep_ghost)] const MUSL: bool,
    >(
        &self,
        #[cfg(verus_keep_ghost)] signals: &mut LinuxSignalIo<S, MUSL>,
    ) -> SignalRestoration<Error> {
        with_actor!(signals, signals::restore(&self.mask, &self.action))
    }
}

verus! {
    impl ChildSetup {
        pub(super) closed spec fn saved(&self) -> (i32,Mask,Action) {
            (self.parent,self.mask,self.action)
        }
    }
}

pub(super) enum ChildStep {
    Exec,
    Exit(i32),
}

verus! {
    // Registration errors retain their identity. A different parent exits
    // without touching signals. Only a match admits the two restore calls.
    pub(super) open spec fn child_decision<S:SignalKernel,const MUSL:bool>(
        setup:&ChildSetup, parent:io::Result<Option<i32>>, before:&LinuxSignalIo<S,MUSL>,
        after:&LinuxSignalIo<S,MUSL>, result:io::Result<ChildStep>,
    ) -> bool {
        &&& crate::linux_hook_abi::registered_parent(parent)
        &&& result matches Err(e) ==> crate::std_command::errno(&e) is Some
        &&& match parent {
            Err(e) => result == Err(e) && before == after,
            Ok(pid) if pid != Some(setup.saved().0) => result == Ok(ChildStep::Exit(LAUNCH_FAILED)) && before == after,
            Ok(_) => {
                let (_,mask,action) = setup.saved();
                let report = signals::restoration(after,mask,action)->Some_0;
                &&& signals::restored(before,after,mask,action,report)
                &&& match report.first() {
                    Ok(()) => result == Ok(ChildStep::Exec),
                    Err(Error::Os(n)) => result matches Err(e) && crate::std_command::errno(&e) == Some(n),
                    _ => false,
                }
            },
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(signals).native is Some, crate::linux_hook_abi::registered_parent(parent),
    ensures child_decision(setup,parent,old(signals),final(signals),r),
))]
pub(super) fn before_exec<
    #[cfg(verus_keep_ghost)] S: SignalKernel,
    #[cfg(verus_keep_ghost)] const MUSL: bool,
>(
    parent: io::Result<Option<i32>>,
    #[cfg(verus_keep_ghost)] signals: &mut LinuxSignalIo<S, MUSL>,
    setup: &ChildSetup,
) -> io::Result<ChildStep> {
    if parent? != Some(setup.parent) {
        return Ok(ChildStep::Exit(LAUNCH_FAILED));
    }
    let restored = setup
        .restore(
            #[cfg(verus_keep_ghost)]
            signals,
        )
        .into_result();
    #[cfg(verus_keep_ghost)]
    let restored = crate::native_signals::callback_result(restored);
    restored?;
    Ok(ChildStep::Exec)
}

/// The result of attempting a supervised command, including evidence from cleanup.
#[derive(Debug)]
#[cfg_attr(kani, derive(PartialEq, Eq, kani::Arbitrary))]
pub enum CommandResult<E> {
    /// The original signal state could not be prepared for supervision.
    SetupFailed(E),
    /// Lease setup, standard descriptor reservation, spawn, or a child hook failed.
    LaunchFailed(E),
    /// A child was launched, but supervision failed before its terminal status was observed.
    SupervisionFailed {
        /// The original supervision error.
        error: E,
        /// What cleanup established about the direct child after the error.
        cleanup: ChildCleanup<E>,
        /// A job-control disposition that the wrapper could not restore.
        unrestored_stop: Option<UnrestoredStop<E>>,
    },
    /// The direct child terminated with this complete wait status.
    Exited(WaitStatus),
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(command_result), open))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    r.supervision() == Some((completed, if completed is Ok { None } else { unrestored_stop })),
))]
pub(super) fn after_supervision<E>(
    completed: reap::Completed<E>,
    unrestored_stop: Option<UnrestoredStop<E>>,
) -> CommandResult<E> {
    match completed {
        Ok(status) => CommandResult::Exited(status),
        Err((error, cleanup)) => CommandResult::SupervisionFailed {
            error,
            cleanup,
            unrestored_stop,
        },
    }
}

/// A command's primary result and the independent effects on its caller.
#[derive(Debug)]
#[cfg_attr(kani, derive(PartialEq, Eq, kani::Arbitrary))]
pub struct Report<E> {
    /// The primary command result, including cleanup when supervision failed.
    pub outcome: CommandResult<E>,
    /// Each attempted restoration retains its own I/O result.
    pub restoration: SignalRestoration<E>,
}

verus! {
    pub(super) enum Stage<M,E> {
        Initial,
        LeaseFailed(group::Group, E),
        Failed(E),
        Spawned(supervision::Admission, M),
    }

    impl<E> CommandResult<E> {
        pub(super) open spec fn supervision(self) -> Option<(reap::Completed<E>,Option<UnrestoredStop<E>>)> {
            match self {
                Self::Exited(status) => Some((Ok(status),None)),
                Self::SupervisionFailed { error, cleanup, unrestored_stop } => Some((Err((error,cleanup)),unrestored_stop)),
                _ => None,
            }
        }
    }

    impl<E> Report<E> {
        pub open spec fn restored(self) -> Result<(),E> {
            match self.outcome {
                CommandResult::SupervisionFailed { unrestored_stop: Some(stop), .. } => Err(stop.error),
                _ => self.restoration.first(),
            }
        }

    }

    pub(super) open spec fn reported<S:SignalKernel,const MUSL:bool,E:super::child::WaitError>(
        stage: Stage<Mask,E>, watched:Mask, pipe_error:E, report:Report<E>, io:&LinuxSignalIo<S,MUSL>,
    ) -> bool {
        match stage {
            Stage::Initial => report.outcome is SetupFailed,
            Stage::LeaseFailed(_,error) | Stage::Failed(error) =>
                report.outcome == CommandResult::LaunchFailed(error) && report.restoration is Attempted,
            Stage::Spawned(admission, mask) => {
                let end = signals::restore_start(io);
                let chronology = io.chronology().take(end);
                let schedule = signals::restore_schedule(io);
                &&& mask == watched && report.restoration is Attempted
                &&& admission.first < end <= io.chronology().len()
                &&& admission.pid > 0
                &&& crate::wake::offered(admission.start)
                &&& crate::wake::may_drain(admission.first,chronology) || crate::wake::undrained(admission.start,schedule)
                &&& report.outcome.supervision() matches Some((completed,stop))
                    && supervision::accounted(admission,completed,chronology,schedule,stop)
                    && match completed {
                    Ok(status) => admission.pipes() == (false,false) && stop is None
                        && super::child::decoded(status.0) == Some(super::child::Child::Exited(status)),
                    Err((error,_)) => admission.pipes() != (false,false) ==> error == pipe_error && stop is None,
                }
            },
        }
    }
    pub(super) open spec fn group_report<K: crate::native_group::Observed,M,E>(
        before:&K, after:&K, stage:Stage<M,E>, configured:Option<i32>,
    ) -> bool {
        if stage is Initial {
            crate::native_commit::unchanged_history(before,after)
        } else {
            exists|cut:K, choice:group::Group| {
                &&& #[trigger] crate::native_group::selected(before,&cut,choice)
                &&& crate::native_commit::retains(&cut,after)
                &&& configured == Some(choice.configured())
                &&& match stage {
                    Stage::LeaseFailed(group,_) => group == choice,
                    Stage::Spawned(admission,_) => admission.group == choice,
                    _ => true,
                }
            }
        }
    }

    pub(super) open spec fn rejection_mask<K:crate::native_stdio_guard::Linux, S:SignalKernel,const MUSL:bool>(
        before:&K, after:&K, stage:Stage<Mask,K::Error>, io:&LinuxSignalIo<S,MUSL>,
    ) -> bool {
        let start = io.reinstall@.0.blocked().members();
        let entry = io.ready().blocked().members();
        stage is Failed || stage is LeaseFailed ==> {
            match stage {
                Stage::Failed(error) => crate::native_stdio_guard::handoff(before,after,Err(error),entry,start),
                _ => start == entry && crate::native_stdio_guard::same_launches(before,after),
            }
        }
    }

    // Setup and restoration are two calls each. The fork may replace
    // the scheduled child, but cannot consume a blocked notification.
    pub(super) open spec fn notifications<S:SignalKernel,const MUSL:bool>(io:&LinuxSignalIo<S,MUSL>,stage:Stage<Mask,Error>) -> bool {
        stage is Initial || {
            let ready = io.ready().schedule();
            let restore = signals::restore_schedule(io);
            signals::restoring(io) && match stage {
                Stage::Spawned(a,_) => crate::wake::pending_after_spawn(ready,a.start,true),
                Stage::Failed(_) => crate::wake::pending_after_spawn(ready,restore,false),
                Stage::LeaseFailed(_,_) => restore == ready,
                _ => false,
            }
        }
    }

    #[verifier::opaque]
    pub(super) open spec fn signal_reported<S:SignalKernel,const MUSL:bool>(
        stage: Stage<Mask,Error>, prior:&LinuxSignalIo<S,MUSL>, io: &LinuxSignalIo<S,MUSL>, r: Report<Error>, watched:Mask,
    ) -> bool {
        &&& signals::returned_child(prior,io,r.restoration)
        &&& if stage is Initial {
            r.outcome matches CommandResult::SetupFailed(e) && signals::setup_failed(prior,io,watched,e,r.restoration)
        } else {
            &&& io.block@ == (prior.current(),watched)
            &&& signals::saved_pair(io,io.reset@.1,io.reinstall@.1)
            &&& signals::restoration(io,io.reset@.1,io.reinstall@.1) == Some(r.restoration)
            &&& signals::mask_boundary(io)
        }
    }
}

verus! {
    pub(super) open spec fn parent_without_peers(table: inheritance::DescriptorTable,
        peers: (supervision::Peer,supervision::Peer)) -> inheritance::DescriptorTable {
        let table = if let Some((slot,_)) = peers.0 { table.remove(slot as u32) } else { table };
        if let Some((slot,_)) = peers.1 { table.remove(slot as u32) } else { table }
    }

    pub(super) open spec fn registrations<M,E>(
        original:&Program, command:&Program, leased:bool, stage:Stage<M,E>,
    ) -> bool {
        let prior = original.hooks@;
        let now = command.hooks@;
        if stage is Initial || stage is LeaseFailed || !leased { now == prior }
        else { inheritance::appended(prior,now,command.captures().last().owners()) }
    }

    // At command retirement only a successfully installed lease can add
    // a new descriptor. Its owner is in the final file action.
    pub(super) open spec fn placement<M,E>(
        before:inheritance::DescriptorTable, after:inheritance::DescriptorTable,
        original:&Program, command:&Program, lease:Option<Lease>, stage:Stage<M,E>,
    ) -> bool {
        match (stage,lease) {
            (Stage::Initial,_) | (Stage::LeaseFailed(_,_),_) | (_,None) =>
                command.captures() == original.captures() && after == before,
            (_,Some(file)) => {
                let owners = command.captures().last().owners();
                &&& inheritance::lease_capture(file,original.captures(),command.captures())
                &&& inheritance::duplicated_table::<Lease,E>(before,after,&file,Ok(owners[0]))
            },
        }
    }

    pub(super) open spec fn lease_report<K:ForkTimeline>(
        before: &LinuxLaunch<K>, after: &LinuxLaunch<K>, original: &Program, command: &Program,
        lease: Option<&Lease>, report: Report<Error>,
    ) -> bool {
        let stage = after.stage@;
        &&& placement(before.pipes.kernel.table(),after.pipes.kernel.table(),original,command,
            match lease { Some(file) => Some(*file), None => None },stage)
        &&& stage is Initial ==> *command == *original
        &&& stage matches Stage::LeaseFailed(group,error) ==> {
            &&& command.image() == original.image()
            &&& lease matches Some(file) && exists|cut:K|
                #[trigger] crate::native_group::selected(&before.pipes.kernel,&cut,group)
                && parent::lease_denied(&cut,&after.pipes.kernel,file.slot(),error)
            &&& report.result() == Ok(Outcome::LaunchFailed(error))
        }
        &&& stage matches Stage::Spawned(admission,_) ==> {
            let table = last_origin(&after.pipes.kernel)->Some_0.2;
            &&& last_origin(&after.pipes.kernel) matches Some(origin) && origin.0 == (admission.handle,admission.pid)
            &&& inheritance::captured_bindings(command.captures(),table)
            &&& match lease {
                Some(file) => {
                    let copy = command.captures().last().owners()[0];
                    table[copy.slot()] == (inheritance::Descriptor { description: file.description(), close_on_exec: true })
                },
                None => true,
            }
        }
    }

    // The finished child's wait log includes the actual signal setup.
    // Rejection leaves no supervision gap between setup and restoration.
    #[verifier::opaque]
    pub(super) open spec fn signal_history<S:SignalKernel,const MUSL:bool>(
        before:&LinuxSignalIo<S,MUSL>,after:&LinuxSignalIo<S,MUSL>,stage:Stage<Mask,Error>,
    ) -> bool {
        let log = after.chronology();
        let start = before.chronology().len();
        let end = signals::restore_start(after);
        &&& crate::wake::prefix(before.chronology(),log)
        &&& !(stage is Initial) ==> {
            let ready = after.ready().chronology();
            &&& start <= ready.len() <= end < log.len()
            &&& log.take(ready.len() as int) == ready
            &&& log.take(end) == after.reinstall@.0.chronology()
            &&& match stage {
                Stage::Spawned(a,_) => ready.len() == a.first && a.first < end,
                _ => ready.len() == end,
            }
        }
        &&& forall|j:int| start <= j < log.len() && !(#[trigger] log[j] is Mask || log[j] is Action)
            ==> (stage matches Stage::Spawned(a,_) && a.first <= j < end)
    }

    // The final hook must capture the process ID observed before launch
    // and the exact values saved by the caller's signal setup.
    pub(super) open spec fn captured<S:SignalKernel,const MUSL:bool>(setup:ChildSetup, parent:i32, io:&LinuxSignalIo<S,MUSL>) -> bool {
        let (pid,mask,action) = setup.saved();
        &&& pid == parent
        &&& signals::saved_pair(io,mask,action)
    }

    pub(super) open spec fn admitted_streams(admission:supervision::Admission) -> crate::native_pipes::Admitted {
        ((admission.handle,admission.pid),admission.peers)
    }

    pub(super) open spec fn spawn_reply<M,E>(stage:Stage<M,E>) -> Option<Result<crate::native_pipes::Admitted,E>> {
        match stage {
            Stage::Spawned(admission,_) => Some(Ok(admitted_streams(admission))),
            Stage::Failed(e) => Some(Err(e)),
            _ => None,
        }
    }

    pub(super) open spec fn channel_result<K:crate::native_stdio_guard::Linux,M>(
        before:&K,after:&K,stage:Stage<M,K::Error>,
    ) -> bool {
        crate::native_stdio_guard::routed(before,after,match spawn_reply(stage) {
            Some(Ok((child,_))) => Some(Ok(child)),
            Some(Err(error)) => Some(Err(error)),
            None => None,
        })
    }

    // Group and lease operations precede spawn. Supervision can later
    // consume the remaining peers without changing the launch observation.
    #[verifier::opaque]
    pub(super) open spec fn stream_report<K:crate::native_pipes::Linux,M>(
        before:&K,after:&K,choices:crate::native_pipes::Streams,invalid:bool,stage:Stage<M,K::Error>
    ) -> bool {
        spawn_reply(stage) matches Some(reply) ==> exists|entry:K,returned:K|
            #[trigger] crate::native_pipes::stream_setup(&entry,&returned,choices,invalid,reply)
            && (reply is Ok ==> crate::stdio_guard::same_stdio(before.table(),entry.table()))
            && crate::native_commit::retains(before,&entry) && crate::native_commit::retains(&returned,after)
            && crate::native_stdio_guard::same_launches(before,&entry)
            && crate::native_stdio_guard::same_launches(&returned,after)
    }

    // One contract from the caller's command to its final report. The
    // pinned entry adapters supply these same operands at each boundary.
    pub(super) open spec fn session<K:ForkTimeline,S:SignalKernel,const MUSL:bool>(
        before:&K, after:&K, stage:Stage<Mask,Error>, original:&Program, command:&Program,
        leased:bool, prior:&LinuxSignalIo<S,MUSL>, signals:&LinuxSignalIo<S,MUSL>, parent:i32, watched:Mask, report:Report<Error>,
    ) -> bool {
        &&& registrations(original,command,leased,stage)
        &&& reported(stage,watched,Error::ImplicitPipes,report,signals)
        &&& channel_result(before,after,stage)
        &&& stream_report(before,after,original.stdio(),original.rejects_input(),stage)
        &&& original.stdio() == command.stdio()
        &&& command.invocation().0 == original.invocation().0
        &&& stage is Failed || stage is Spawned ==> {
            &&& command.setup matches Some(setup) && captured(setup,parent,signals)
            &&& command.image() == inheritance::supplied_image(original,command,leased)
        }
        &&& stage is Spawned ==> !original.rejects_input()
        &&& stage matches Stage::Spawned(admission,_) ==> admission.target == crate::native_task::Current::target(after)
        &&& crate::native_commit::retains(before,after)
        &&& signals.native is Some
        &&& signal_history(prior,signals,stage) && notifications(signals,stage)
        &&& signal_reported(stage,prior,signals,report,watched)
        &&& stage matches Stage::Failed(error) ==>
            crate::native_stdio_guard::setup_error(before,after,error,original.rejects_input() && command.saw_nul@)
        &&& rejection_mask(before,after,stage,signals)
        &&& stage is Spawned ==> crate::native_stdio_guard::born(before,after)
        &&& crate::native_stdio_guard::born(before,after)
            ==> (parent::forked_image(after) matches Some((image,setup)) && command.setup == Some(setup)
                && last_origin(after)->Some_0.1.0 == command.invocation()
                && image == inheritance::supplied_image(original,command,leased) && captured(setup,parent,signals))
        &&& stage is Spawned ==> (last_channel(after).mask() matches Some(mask)
            && signals.ready().blocked().members() == mask.entry.members())
        &&& group_report(before,after,stage,command.invocation().1)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).stage@ is Initial,
        old(signals).native is Some, watched.members() == crate::native_delivery::watched(),
        LinuxSignalIo::<K::Child,MUSL>::members(*watched).contains(17),
        inheritance::captured_bindings(old(command).captures(),old(io).pipes.kernel.table()),
    ensures lease_report(old(io),final(io),old(command),final(command),lease,r),
        session(&old(io).pipes.kernel,&final(io).pipes.kernel,final(io).stage@,old(command),final(command),
            lease is Some,old(signals),final(signals),parent,*watched,r),
))]
pub(super) fn run<
    #[cfg(verus_keep_ghost)] K: ForkTimeline,
    #[cfg(verus_keep_ghost)] const MUSL: bool,
>(
    #[cfg(verus_keep_ghost)] io: &mut LinuxLaunch<K>,
    command: &mut Program,
    lease: Option<&Lease>,
    #[cfg(verus_keep_ghost)] signals: &mut LinuxSignalIo<K::Child, MUSL>,
    parent: i32,
    watched: &Mask,
) -> Report<Error> {
    let (mask, action) = match with_actor!(signals, signals::block(watched)) {
        Ok(saved) => saved,
        Err((e, restoration)) => {
            proof! {
                reveal(signal_history);
                reveal(signal_reported);
                reveal(stream_report);
                reveal(crate::native_stdio_guard::routed);
            }
            return Report {
                outcome: CommandResult::SetupFailed(e),
                restoration,
            };
        }
    };
    let setup = ChildSetup {
        parent,
        mask,
        action,
    };
    run_blocked(
        #[cfg(verus_keep_ghost)]
        io,
        command,
        lease,
        #[cfg(verus_keep_ghost)]
        signals,
        setup,
        watched,
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(*old(signals))),
    )
}

// An escaping unwind retries the saved pair after retiring any local child.
// Returning supervision uses the same saved pair and keeps both replies.
#[cfg(not(verus_keep_ghost))]
struct RestoreOnUnwind<'a>(&'a ChildSetup);

#[cfg(not(verus_keep_ghost))]
impl Drop for RestoreOnUnwind<'_> {
    fn drop(&mut self) {
        let _ = self.0.restore();
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).stage@ is Initial, watched.members() == crate::native_delivery::watched(),
        LinuxSignalIo::<K::Child,MUSL>::members(*watched).contains(17),
        inheritance::captured_bindings(old(command).captures(),old(io).pipes.kernel.table()),
        signals::prepared(&prior@,old(signals),*watched,setup.saved().1,setup.saved().2),
    ensures lease_report(old(io),final(io),old(command),final(command),lease,r),
        session(&old(io).pipes.kernel,&final(io).pipes.kernel,final(io).stage@,old(command),final(command),
            lease is Some,&prior@,final(signals),setup.saved().0,*watched,r),
))]
#[inline]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn run_blocked<
    #[cfg(verus_keep_ghost)] K: ForkTimeline,
    #[cfg(verus_keep_ghost)] const MUSL: bool,
>(
    #[cfg(verus_keep_ghost)] io: &mut LinuxLaunch<K>,
    command: &mut Program,
    lease: Option<&Lease>,
    #[cfg(verus_keep_ghost)] signals: &mut LinuxSignalIo<K::Child, MUSL>,
    setup: ChildSetup,
    watched: &Mask,
    #[cfg(verus_keep_ghost)] prior: Ghost<LinuxSignalIo<K::Child, MUSL>>,
) -> Report<Error> {
    proof_decl! { let ghost blocked = *signals; }
    #[cfg(not(verus_keep_ghost))]
    let guard = RestoreOnUnwind(&setup);
    #[cfg(all(test, not(verus_keep_ghost)))]
    super::linux::tests::unwind_after_protect();
    let group = with_actor!((&mut io.pipes.kernel), group::choose());
    proof! { old(io).pipes.kernel.descriptor_cut(); io.pipes.kernel.descriptor_cut(); }
    proof_decl! { let ghost selected = io.pipes.kernel; }
    parent::configure(command, group);
    let copy = match lease {
        // A caller hook in the child may rebind even a high source slot.
        Some(file) => match crate::installed_open::duplicate_file(
            file,
            #[cfg(verus_keep_ghost)]
            io.pipes.kernel.lease_trace(),
        ) {
            Ok(copy) => Ok(Some(copy)),
            Err(error) => Err(error),
        },
        None => Ok(None),
    };
    proof_decl! { let ghost attached_actor = io.pipes.kernel; }
    proof! {
        io.pipes.kernel.descriptor_cut();
        if let Some(file) = lease {
            crate::response_stage::slot_number(file);
            assert(crate::response_stage::copied(&selected,&attached_actor,file,
                match copy { Ok(Some(f)) => Ok(f), Err(e) => Err(e), _ => arbitrary() }));
        }
    }
    let started = match copy {
        Ok(owner) => {
            parent::install(command, setup, owner);
            proof! {
                if let Some(file) = lease {
                    inheritance::duplicate_capture::<Error>(
                        old(command).captures(),command.captures().last().owners(),old(io).pipes.kernel.table(),attached_actor.table(),file);
                }
            }
            with_actor!(
                (io, signals, verus_exec_expr!(Ghost(group))),
                parent::spawn(command, watched)
            )
        }
        Err(error) => {
            #[cfg(verus_keep_ghost)]
            let error = Error::Os(error.raw_os_error().unwrap());
            proof! { io.stage = Ghost(Stage::LeaseFailed(group,error)); }
            Err(error)
        }
    };
    proof! {
        crate::native_commit::retain(&selected,&attached_actor,&io.pipes.kernel);
        crate::native_commit::retain(&old(io).pipes.kernel,&selected,&attached_actor);
        if started is Ok {
            inheritance::preserve_captures(command.captures(),attached_actor.table(),last_origin(&io.pipes.kernel)->Some_0.2);
        }
    }
    proof_decl! {
        let ghost started_actor = io.pipes.kernel;
    }
    let outcome = match started {
        Err(error) => CommandResult::LaunchFailed(error),
        Ok(mut child) => {
            let completed = supervision::account(&mut child, group.shared(), pipe_error);
            let stop = with_actor!(
                (io, signals, verus_exec_expr!(Ghost(completed))),
                parent::release(child)
            );
            after_supervision(completed, stop)
        }
    };
    proof_decl! { let ghost before_restoring = *signals; }
    let restoration = setup.restore(
        #[cfg(verus_keep_ghost)]
        signals,
    );
    #[cfg(not(verus_keep_ghost))]
    std::mem::forget(guard);
    proof! {
        crate::native_commit::retain(&selected,&started_actor,&io.pipes.kernel);
        reveal(signals::restoration);
        reveal(LinuxSignalIo::reinstalled);
        reveal(signal_history);
        assert(signal_history(&prior@,signals,io.stage@)) by {
            let log = signals.chronology();
            let end = before_restoring.chronology().len() as int;
            assert(log.take(end) =~= before_restoring.chronology());
            assert(log.take(blocked.chronology().len() as int) =~= blocked.chronology());
        }
        assert(signal_reported(io.stage@,&prior@,signals,Report {outcome,restoration},*watched)) by {
            reveal(signal_reported);
            assert(notifications(signals,io.stage@));
        }
        crate::native_commit::retain(&old(io).pipes.kernel,&selected,&io.pipes.kernel);
        reveal(crate::native_stdio_guard::routed);
        assert(stream_report(&old(io).pipes.kernel,&io.pipes.kernel,old(command).stdio(),old(command).rejects_input(),io.stage@))
            by { reveal(stream_report); }
    }
    Report {
        outcome,
        restoration,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<E> Report<E> {
    /// First failure to restore the original mask or a saved disposition,
    /// including a job-control disposition changed during supervision.
    /// A caller that will continue with its original signal state checks this
    /// independently of the primary command outcome.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures match self.restored() {
        Err(e) => r matches Some(observed) && *observed == e,
        Ok(()) => r is None,
    },))]
    pub fn restoration_error(&self) -> Option<&E> {
        match &self.outcome {
            CommandResult::SupervisionFailed {
                unrestored_stop: Some(stop),
                ..
            } => Some(&stop.error),
            _ => self.restoration.error(),
        }
    }
}

verus! {
    impl<E> Report<E> {
        pub(super) open spec fn result(self) -> Result<Outcome<E>, E> {
            match self.outcome {
                CommandResult::SetupFailed(error) | CommandResult::SupervisionFailed { error, .. } => Err(error),
                CommandResult::LaunchFailed(error) => Ok(Outcome::LaunchFailed(error)),
                CommandResult::Exited(WaitStatus(0)) => match self.restoration.first() {
                    Ok(()) => Ok(Outcome::Exited(WaitStatus(0))),
                    Err(error) => Err(error),
                },
                CommandResult::Exited(status) => Ok(Outcome::Exited(status)),
            }
        }
    }
}
