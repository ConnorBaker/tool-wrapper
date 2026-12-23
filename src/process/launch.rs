//! Supervised launch in the parent, and the hook that returns to exec in the child.

use super::child::WaitStatus;
#[cfg(verus_keep_ghost)]
use super::child::{Outcome, WaitError};
use super::entry::LAUNCH_FAILED;
use super::group;
#[cfg(not(verus_keep_ghost))]
use super::linux::{self as parent, LinuxSignalIo, pipe_error};
use super::reap::{self, ChildCleanup};
use super::signals::{self, SignalIo, SignalRestoration, UnrestoredStop};
use super::supervision;
use crate::inheritance;
#[cfg(verus_keep_ghost)]
use crate::inheritance::{HookTarget, OpenFile, Table};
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
    signals::Mask,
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
pub(super) struct ChildSetup<M, A> {
    parent: i32,
    mask: M,
    action: A,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M, A> ChildSetup<M, A> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(signals).signal_schedule() is Some,
        ensures signals::restored(old(signals),final(signals),self.saved().1,self.saved().2,r),
    ))]
    pub(super) fn restore<S: SignalIo<Mask = M, Child = A>>(
        &self,
        signals: &mut S,
    ) -> SignalRestoration<S::Error> {
        signals::restore(signals, &self.mask, &self.action)
    }
}

verus! {
    impl<M,A> ChildSetup<M,A> {
        pub(super) closed spec fn saved(&self) -> (i32,M,A) {
            (self.parent,self.mask,self.action)
        }
    }
}

pub(super) enum ChildStep {
    Exec,
    Exit(i32),
}

verus! {
    pub(super) open spec fn child_reply<S:SignalIo>(
        setup:&ChildSetup<S::Mask,S::Child>, parent:Result<Option<i32>,S::Error>, io:&S,
    ) -> Option<Result<ChildStep,S::Error>> {
        match parent {
            Err(error) => Some(Err(error)),
            Ok(pid) if pid != Some(setup.saved().0) => Some(Ok(ChildStep::Exit(LAUNCH_FAILED))),
            Ok(_) => match signals::restoration(io,setup.saved().1,setup.saved().2) {
                Some(report) => Some(match report.first() {
                    Ok(()) => Ok(ChildStep::Exec),
                    Err(error) => Err(error),
                }),
                None => None,
            },
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(signals).signal_schedule() is Some,
    ensures child_reply(setup,parent,final(signals)) == Some(r),
        if parent == Ok(Some(setup.saved().0)) {
            signals::restored(old(signals),final(signals),setup.saved().1,setup.saved().2,
                signals::restoration(final(signals),setup.saved().1,setup.saved().2)->Some_0)
        } else { *final(signals) == *old(signals) },
))]
pub(super) fn before_exec<S: SignalIo>(
    parent: Result<Option<i32>, S::Error>,
    signals: &mut S,
    setup: &ChildSetup<S::Mask, S::Child>,
) -> Result<ChildStep, S::Error> {
    if parent? != Some(setup.parent) {
        return Ok(ChildStep::Exit(LAUNCH_FAILED));
    }
    setup.restore(signals).into_result()?;
    Ok(ChildStep::Exec)
}

/// The result of attempting a supervised command, including evidence from cleanup.
#[derive(Debug)]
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

    pub(super) open spec fn reported<S:SignalIo<Error=E>,E:super::child::WaitError>(
        stage: Stage<S::Mask,E>, watched:S::Mask, pipe_error:E, report:Report<E>, io:&S,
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

    pub(super) open spec fn rejection_mask<K:crate::native_stdio_guard::Linux, S:SignalIo<Error=K::Error>>(
        before:&K, after:&K, stage:Stage<S::Mask,K::Error>, io:&S,
    ) -> bool {
        let cut = (io.observations().len() - 2) as int;
        let start = S::mask_cut(io.observations()[cut]).0.members();
        stage is Failed || stage is LeaseFailed ==> {
            &&& signals::ready_mask(io,cut) matches Some(entry) && match stage {
                Stage::Failed(error) => crate::native_stdio_guard::handoff(before,after,Err(error),entry,start),
                _ => start == entry && crate::native_stdio_guard::same_launches(before,after),
            }
        }
    }

    // Setup and restoration are two calls each. The fork may replace
    // the scheduled child, but cannot consume a blocked notification.
    pub(super) open spec fn notifications<S:SignalIo>(io:&S,stage:Stage<S::Mask,S::Error>) -> bool {
        let calls = io.observations();
        stage is Initial || (calls.len() >= 4 && {
            let ready = S::schedule_cut(calls[calls.len()-3]).1;
            let restore = signals::restore_schedule(io);
            signals::restoring(io) && match stage {
                Stage::Spawned(a,_) => crate::wake::pending_after_spawn(ready,a.start,true),
                Stage::Failed(_) => crate::wake::pending_after_spawn(ready,restore,false),
                Stage::LeaseFailed(_,_) => restore == ready,
                _ => false,
            }
        })
    }

    #[verifier::opaque]
    pub(super) open spec fn signal_reported<S: SignalIo>(
        stage: Stage<S::Mask,S::Error>, prior:&S, io: &S, r: Report<S::Error>, watched:S::Mask,
    ) -> bool {
        let steps:nat = match r.restoration {
            SignalRestoration::Unchanged => 1,
            SignalRestoration::Rollback { .. } => 3,
            SignalRestoration::Attempted { .. } => 4,
        };
        &&& io.signal_schedule() is Some
        &&& signals::extended(prior,io,steps)
        &&& signals::entry_mask(io,steps) == prior.child_observation().0
        &&& signal_history(prior,io,stage)
        &&& signals::returned_child(prior,io,r.restoration)
        &&& if stage is Initial {
            r.outcome matches CommandResult::SetupFailed(e) && signals::setup_failed(prior,io,watched,e,r.restoration)
        } else {
            &&& notifications(io,stage)
            &&& signals::restored_from(io,signals::entry_mask(io,2).members())
            &&& exists|mask:S::Mask, action:S::Child| #[trigger] signals::restoration(io, mask, action) == Some(r.restoration)
                && signals::mask_boundary(io, mask) && signals::saved_from(io,mask,watched,4)
                && signals::saved_pair(io,(io.observations().len()-2) as int,mask,action)
        }
    }
}

verus! {
    pub(super) open spec fn parent_without_peers(table: inheritance::DescriptorTable,
        peers: (supervision::Peer,supervision::Peer)) -> inheritance::DescriptorTable {
        let table = if let Some((slot,_)) = peers.0 { table.remove(slot as u32) } else { table };
        if let Some((slot,_)) = peers.1 { table.remove(slot as u32) } else { table }
    }

    pub(super) open spec fn registrations<C:HookTarget,M,E>(
        original:&C, command:&C, leased:bool, stage:Stage<M,E>,
    ) -> bool {
        let prior = original.registrations();
        let now = command.registrations();
        if stage is Initial || stage is LeaseFailed { now == prior }
        else {
            &&& now.len() > 0
            &&& if leased { inheritance::appended::<C>(prior,now.drop_last(),command.captures().last()) }
                else { now.drop_last() == prior }
        }
    }

    // At command retirement only a successfully installed lease can add
    // a new descriptor. Its owner is in the hook before the supervisor.
    pub(super) open spec fn placement<C:HookTarget,M,E>(
        before:inheritance::DescriptorTable, after:inheritance::DescriptorTable,
        original:&C, command:&C, lease:Option<C::File>, stage:Stage<M,E>,
    ) -> bool {
        match (stage,lease) {
            (Stage::Initial,_) | (Stage::LeaseFailed(_,_),_) | (_,None) =>
                command.captures() == original.captures() && after == before,
            (_,Some(file)) => {
                let owners = command.captures().last();
                &&& inheritance::lease_capture(file,original.captures(),command.captures())
                &&& inheritance::duplicated_table::<C::File,E>(before,after,&file,Ok(owners[0]))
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
                    let copy = command.captures().last()[0];
                    table[copy.slot()] == (inheritance::Descriptor { description: file.description(), close_on_exec: true })
                },
                None => true,
            }
        }
    }

    // The finished child's wait log includes the actual signal setup.
    // Rejection leaves no supervision gap between setup and restoration.
    #[verifier::opaque]
    pub(super) open spec fn signal_history<S:SignalIo>(
        before:&S,after:&S,stage:Stage<S::Mask,S::Error>,
    ) -> bool {
        let calls=after.observations();
        let i=before.observations().len() as int;
        let log=after.chronology();
        if stage is Initial { signals::contiguous(before,after) }
        else {
            let end = signals::restore_start(after);
            let ready = match stage { Stage::Spawned(child,_) => child.first as int, _ => end };
            &&& calls.len() == i+4 && before.chronology().len() <= ready <= end < log.len()
            &&& stage is Spawned ==> ready < end
            &&& signals::pair::<S>(calls[i],calls[i+1],before.chronology(),log.take(ready))
            &&& signals::pair::<S>(calls[i+2],calls[i+3],log.take(end),log)
        }
    }

    // Spawn and supervision leave the signal setup trace unchanged.
    proof fn setup_prefix<S:SignalIo>(prior:&S,blocked:&S,before_restore:&S,restored:&S,mask:S::Mask,watched:S::Mask,
        stage:Stage<S::Mask,S::Error>)
        requires signals::extended(prior,blocked,2), signals::extended(blocked,before_restore,0),
            signals::extended(before_restore,restored,2),
            signals::contiguous(prior,blocked), signals::contiguous(before_restore,restored),
            !(stage is Initial), crate::wake::prefix(blocked.chronology(),before_restore.chronology()),
            if let Stage::Spawned(child,_) = stage { child.first == blocked.chronology().len()
                && blocked.chronology().len() < before_restore.chronology().len() }
            else { before_restore.chronology() == blocked.chronology() },
            signals::saved_from(blocked,mask,watched,2),
            signals::entry_mask(blocked,2) == prior.child_observation().0,
        ensures signal_history(prior,restored,stage), signals::extended(prior,restored,4), signals::saved_from(restored,mask,watched,4),
            signals::entry_mask(restored,4) == prior.child_observation().0,
            restored.observations()[restored.observations().len()-3] == blocked.observations().last(),
            signals::ready_mask(restored,(restored.observations().len()-2) as int)
                == signals::ready_mask(blocked,blocked.observations().len() as int),
            signals::restore_start(restored) == before_restore.chronology().len(),
            restored.chronology().take(signals::restore_start(restored)) == before_restore.chronology(),
    {
        reveal(signal_history);
        signals::chain(blocked,before_restore,restored,0,2);
        signals::chain(prior,blocked,restored,2,2);
        let ready = blocked.observations().len() as int;
        assert(restored.observations()[ready-2] == blocked.observations()[ready-2]);
        assert(restored.observations()[ready-1] == blocked.observations()[ready-1]);
        assert(signals::pair::<S>(restored.observations()[ready-2],restored.observations()[ready-1],
            prior.chronology(),blocked.chronology()));
        let end = signals::restore_start(restored);
        assert(restored.chronology().take(end) =~= before_restore.chronology());
        assert(restored.chronology().take(blocked.chronology().len() as int) =~= blocked.chronology());
    }

    // The final hook must capture the process ID observed before launch
    // and the exact values saved by the caller's signal setup.
    pub(super) open spec fn captured<S:SignalIo>(setup:ChildSetup<S::Mask,S::Child>, parent:i32, io:&S) -> bool {
        let (pid,mask,action) = setup.saved();
        &&& pid == parent
        &&& signals::saved_pair(io,(io.observations().len()-2) as int,mask,action)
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
    pub(super) open spec fn session<K:ForkTimeline,S:SignalIo<Mask=Mask,Child=Action,Error=Error>>(
        before:&K, after:&K, stage:Stage<Mask,Error>, original:&Program, command:&Program,
        leased:bool, prior:&S, signals:&S, parent:i32, watched:Mask, report:Report<Error>,
    ) -> bool {
        &&& registrations(original,command,leased,stage)
        &&& reported(stage,watched,Error::ImplicitPipes,report,signals)
        &&& channel_result(before,after,stage)
        &&& stream_report(before,after,original.stdio(),original.rejects_input(),stage)
        &&& original.stdio() == command.stdio()
        &&& command.invocation().0 == original.invocation().0
        &&& stage is Failed || stage is Spawned ==> {
            &&& parent::supervisor(command) matches Some(setup) && captured(setup,parent,signals)
            &&& parent::before_supervisor(command.fork_fields()) == inheritance::supplied_image(original,command,leased)
        }
        &&& stage is Spawned ==> !original.rejects_input()
        &&& stage matches Stage::Spawned(admission,_) ==> admission.target == crate::native_task::Current::target(after)
        &&& crate::native_commit::retains(before,after)
        &&& signal_reported(stage,prior,signals,report,watched)
        &&& stage matches Stage::Failed(error) ==>
            crate::native_stdio_guard::setup_error(before,after,error,original.rejects_input() && command.saw_nul)
        &&& rejection_mask(before,after,stage,signals)
        &&& stage is Spawned ==> crate::native_stdio_guard::born(before,after)
        &&& crate::native_stdio_guard::born(before,after)
            ==> (parent::forked_image(after) matches Some((image,setup)) && parent::supervisor(command) == Some(setup)
                && last_origin(after)->Some_0.1.0 == command.invocation()
                && image == inheritance::supplied_image(original,command,leased) && captured(setup,parent,signals))
        &&& stage is Spawned ==> (last_channel(after).mask() matches Some(mask)
            && signals::ready_mask(signals,(signals.observations().len()-2) as int) == Some(mask.entry.members()))
        &&& group_report(before,after,stage,command.invocation().1)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).stage@ is Initial,
        old(signals).signal_schedule() is Some, watched.members() == crate::native_delivery::watched(),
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
    #[cfg(not(verus_keep_ghost))]
    let signals = &mut LinuxSignalIo;
    let (mask, action) = match signals::block(signals, watched) {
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
struct RestoreOnUnwind<'a>(&'a ChildSetup<Mask, Action>);

#[cfg(not(verus_keep_ghost))]
impl Drop for RestoreOnUnwind<'_> {
    fn drop(&mut self) {
        let _ = self.0.restore(&mut LinuxSignalIo);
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
    setup: ChildSetup<Mask, Action>,
    watched: &Mask,
    #[cfg(verus_keep_ghost)] prior: Ghost<LinuxSignalIo<K::Child, MUSL>>,
) -> Report<Error> {
    proof_decl! { let ghost blocked = *signals; }
    #[cfg(not(verus_keep_ghost))]
    let guard = RestoreOnUnwind(&setup);
    #[cfg(not(verus_keep_ghost))]
    let signals = &mut LinuxSignalIo;
    #[cfg(all(test, not(verus_keep_ghost)))]
    super::linux::tests::unwind_after_protect();
    let group = with_actor!((&mut io.pipes.kernel), group::choose());
    proof! { old(io).pipes.kernel.descriptor_cut(); io.pipes.kernel.descriptor_cut(); }
    proof_decl! { let ghost selected = io.pipes.kernel; }
    parent::configure(command, group);
    let attached = match lease {
        Some(file) => inheritance::attach_lease(
            #[cfg(verus_keep_ghost)]
            &mut io.pipes,
            #[cfg(not(verus_keep_ghost))]
            &mut crate::files::LinuxDescriptors,
            command,
            file,
        ),
        None => Ok(()),
    };
    proof_decl! {
        let ghost attached_actor = io.pipes.kernel;
    }
    proof! {
        if let Some(file) = lease {
            if attached is Ok {
                inheritance::duplicate_capture::<Lease,Error>(
                    old(command).captures(),command.captures().last(),old(io).pipes.kernel.table(),attached_actor.table(),file);
            }
        }
    }
    let started = match attached {
        Ok(()) => {
            parent::install(command, setup);
            with_actor!(
                (io, signals, verus_exec_expr!(Ghost(group))),
                parent::spawn(command, watched)
            )
        }
        Err(error) => {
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
    let restoration = setup.restore(signals);
    #[cfg(not(verus_keep_ghost))]
    std::mem::forget(guard);
    proof! {
        crate::native_commit::retain(&selected,&started_actor,&io.pipes.kernel);
        setup_prefix(&prior@,&blocked,&before_restoring,signals,setup.saved().1,*watched,io.stage@);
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
