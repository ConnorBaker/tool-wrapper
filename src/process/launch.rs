//! Supervised launch in the parent, and the hook that returns to exec in the child.

#[cfg(verus_keep_ghost)]
use super::child::WaitError;
use super::child::{Outcome, WaitStatus};
use super::entry::LAUNCH_FAILED;
use super::group;
use super::reap::{self, ChildCleanup};
use super::signals::{self, SignalIo, SignalRestoration, UnrestoredStop};
use super::supervision::{self, DirectChild};
#[cfg(not(verus_keep_ghost))]
use crate::files::inheritance;
#[cfg(verus_keep_ghost)]
use crate::inheritance;
#[cfg(verus_keep_ghost)]
use crate::staged::OpenFile;
use inheritance::HookTarget;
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
        requires old(signals).phase() == signals::Phase::Ready(self.saved().1,self.saved().2),
        ensures signals::restoration(final(signals).phase(),self.saved().1,self.saved().2) == Some(r),
            r is Attempted, signals::mask_boundary(final(signals),self.saved().1),
            signals::restored_from(final(signals),old(signals).child_observation().0.members()),
            old(signals).signal_schedule() == Some(signals::restore_schedule(final(signals))),
            signals::can_wait(old(signals).child_observation()) ==> signals::restoring(final(signals)),
            signals::restore_action::<S>(old(signals).child_observation().1,final(signals).child_observation().1,self.saved().2,r),
        signals::extended(old(signals),final(signals),2),
        signals::contiguous(old(signals),final(signals)),
        signals::phase_at(final(signals),old(signals).observations().len() as int) == old(signals).phase(),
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
    pub(super) enum ChildPhase<E> {
        BeforeRegistration,
        Registered(Result<(), E>),
        Rechecked(Option<i32>),
    }

    pub(super) open spec fn child_reply<M,A,E>(
        setup: &ChildSetup<M,A>, death: ChildPhase<E>, signals: signals::Phase<M,A,E>,
    ) -> Option<Result<ChildStep,E>> {
        match death {
            ChildPhase::Registered(Err(error)) => Some(Err(error)),
            ChildPhase::Rechecked(pid) if pid != Some(setup.saved().0) =>
                Some(Ok(ChildStep::Exit(LAUNCH_FAILED))),
            ChildPhase::Rechecked(_) => match signals::restoration(signals, setup.saved().1, setup.saved().2) {
                Some(report) => Some(match report.first() {
                    Ok(()) => Ok(ChildStep::Exec),
                    Err(error) => Err(error),
                }),
                None => None,
            },
            _ => None,
        }
    }
}

proof_trait! {
    trait ParentDeath {
        spec {
            spec fn phase(&self) -> ChildPhase<Self::Error>;
            spec fn armed(reply: Result<(),Self::Error>) -> bool;
            spec fn sampled(pid: Option<i32>) -> bool;
        }
        type Error;
        fn arm_kill(&mut self) -> (r: Result<(),Self::Error>) {
            requires old(self).phase() is BeforeRegistration,
            ensures final(self).phase() == ChildPhase::Registered(r), Self::armed(r),
        }
        fn parent(&mut self) -> (pid: Option<i32>) {
            requires old(self).phase() == ChildPhase::Registered(Ok(())),
            ensures final(self).phase() == ChildPhase::Rechecked(pid), Self::sampled(pid),
        }
    }
}

verus! {
    pub(super) open spec fn observed_parent<D:ParentDeath>(death: &D) -> bool {
        match death.phase() {
            ChildPhase::Registered(reply) => reply is Err && D::armed(reply),
            ChildPhase::Rechecked(pid) => D::armed(Ok(())) && D::sampled(pid),
            _ => false,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(death).phase() is BeforeRegistration,
        old(signals).phase() == signals::Phase::Ready(setup.saved().1, setup.saved().2),
    ensures child_reply(setup, final(death).phase(), final(signals).phase()) == Some(r),
        observed_parent(final(death)),
        match final(death).phase() {
            ChildPhase::Rechecked(pid) if pid == Some(setup.saved().0) =>
                signals::mask_boundary(final(signals), setup.saved().1),
            _ => *final(signals) == *old(signals),
        }
))]
pub(super) fn before_exec<D: ParentDeath, S: SignalIo<Error = D::Error>>(
    death: &mut D,
    signals: &mut S,
    setup: &ChildSetup<S::Mask, S::Child>,
) -> Result<ChildStep, D::Error> {
    death.arm_kill()?;
    if death.parent() != Some(setup.parent) {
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
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == command_result(completed, unrestored_stop),))]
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
    pub(super) struct State<M,A,E> {
        pub saved: Option<ChildSetup<M,A>>,
        pub stage: Stage<M,E>,
    }

    pub(super) struct Finished<E> {
        pub(super) completed: reap::Completed<E>,
        pub(super) stop: Option<UnrestoredStop<E>>,
        pub(super) chronology: Seq<crate::wake::Observation>,
        pub(super) schedule: crate::wake::Schedule,
        pub(super) blocked: ISet<i32>,
    }

    pub(super) enum Stage<M,E> {
        Initial,
        Configured(group::Group),
        LeaseFailed(group::Group, E),
        Armed(group::Group),
        Failed(E),
        Spawned(supervision::Admission, M, Option<Finished<E>>),
    }

    impl<E> Report<E> {
        pub open spec fn restored(self) -> Result<(),E> {
            match self.outcome {
                CommandResult::SupervisionFailed { unrestored_stop: Some(stop), .. } => Err(stop.error),
                _ => self.restoration.first(),
            }
        }

    }

    pub(super) open spec fn reported<M,E: super::child::WaitError>(
        stage: Stage<M,E>, watched:M, pipe_error:E, report:Report<E>,
    ) -> bool {
        match stage {
            Stage::Initial => report.outcome is SetupFailed,
            Stage::LeaseFailed(_,error) | Stage::Failed(error) =>
                report.outcome == CommandResult::LaunchFailed(error) && report.restoration is Attempted,
            Stage::Spawned(admission, mask, Some(Finished { completed, stop, chronology, schedule, .. })) => {
                &&& mask == watched && report.restoration is Attempted
                &&& admission.pid > 0
                &&& crate::wake::offered(admission.start)
                &&& crate::wake::may_drain(admission.first,chronology) || crate::wake::undrained(admission.start,schedule)
                &&& report.outcome == command_result(completed, stop)
                &&& supervision::accounted(admission,completed,chronology,schedule,stop)
                &&& match completed {
                    Ok(status) => admission.pipes() == (false,false) && stop is None
                        && super::child::decoded(status.0) == Some(super::child::Child::Exited(status)),
                    Err((error,_)) => admission.pipes() != (false,false) ==> error == pipe_error && stop is None,
                }
            },
            _ => false,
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
                    Stage::Configured(group) | Stage::LeaseFailed(group,_) | Stage::Armed(group) => group == choice,
                    Stage::Spawned(admission,_,_) => admission.group == choice,
                    _ => true,
                }
            }
        }
    }

    pub(super) open spec fn signal_steps<E>(restoration: SignalRestoration<E>) -> nat {
        match restoration {
            SignalRestoration::Unchanged => 1,
            SignalRestoration::Rollback { .. } => 3,
            SignalRestoration::Attempted { .. } => 4,
        }
    }

    pub(super) open spec fn rejection_mask<K:crate::native_stdio_guard::Linux, S:SignalIo<Error=K::Error>>(
        before:&K, after:&K, stage:Stage<S::Mask,K::Error>, io:&S,
    ) -> bool {
        let cut = (io.observations().len() - 2) as int;
        let start = S::mask_cut(io.observations()[cut]).0.members();
        stage is Failed || stage is LeaseFailed ==> {
            &&& signals::restored_from(io,start)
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
                Stage::Spawned(a,_,Some(done)) => crate::wake::pending_after_spawn(ready,a.start,true)
                    && restore == done.schedule,
                Stage::Failed(_) => crate::wake::pending_after_spawn(ready,restore,false),
                Stage::LeaseFailed(_,_) => restore == ready,
                _ => false,
            }
        })
    }

    #[verifier::opaque]
    pub(super) open spec fn signal_reported<S: SignalIo>(
        stage: Stage<S::Mask,S::Error>, io: &S, r: Report<S::Error>, watched:S::Mask,
    ) -> bool {
        if stage is Initial {
            r.outcome matches CommandResult::SetupFailed(e) && match r.restoration {
                SignalRestoration::Unchanged => io.phase() == signals::Phase::BlockFailed(e)
                    && io.observations().len() >= 1 && io.child_observation().0 == signals::entry_mask(io,1),
                SignalRestoration::Rollback { mask } => io.phase() matches signals::Phase::RollbackAttempted(saved, original, rollback)
                    && original == e && rollback == mask && signals::mask_boundary(io, saved)
                    && signals::saved_from(io,saved,watched,3)
                    && signals::restored_from(io,S::mask_cut(io.observations()[(io.observations().len()-3) as int]).1.members())
                    && signals::phase_at(io,(io.observations().len() - 1) as int) == signals::Phase::SetupFailed(saved,e),
                _ => false,
            }
        } else {
            &&& notifications(io,stage)
            &&& stage matches Stage::Spawned(_,_,Some(finished)) ==> signals::restored_from(io,finished.blocked)
            &&& exists|mask:S::Mask, action:S::Child| #[trigger] signals::restoration(io.phase(), mask, action) == Some(r.restoration)
                && signals::mask_boundary(io, mask) && signals::saved_from(io,mask,watched,4)
                && signals::phase_at(io,(io.observations().len() - 2) as int) == signals::Phase::Ready(mask,action)
        }
    }
}

proof_trait! {
    trait Parent {
        spec {
            type Actor: crate::native_group::Observed<Error=Self::Error> + crate::native_pipes::Linux;
            spec fn actor(&self) -> Self::Actor;
            spec fn has_nul(command:&Self::Command) -> bool;
            spec fn streams(command:&Self::Command) -> crate::native_pipes::Streams;
            spec fn before_supervisor(command:&Self::Command) -> <Self::Command as HookTarget>::Image;
            spec fn forked_image(&self) -> Option<(<Self::Command as HookTarget>::Image,ChildSetup<Self::Mask,Self::Action>)>;
            spec fn state(&self) -> State<Self::Mask,Self::Action,Self::Error>;
            spec fn pipe_diagnostic() -> Self::Error;
            spec fn watches(mask: Self::Mask) -> bool;
            spec fn holds(&self, admission: supervision::Admission) -> bool;
            spec fn invoked(&self) -> Option<(int,Option<i32>)>;
            spec fn table(&self) -> inheritance::DescriptorTable;
            spec fn lease_denied(before: &Self::Actor, after: &Self::Actor, slot: u32, error: Self::Error) -> bool;
            spec fn inherited(&self) -> Option<((int,i32),inheritance::DescriptorTable)>;
            spec fn forked_mask(&self) -> Option<ISet<i32>>;
            spec fn supervisor(command: &Self::Command) -> Option<ChildSetup<Self::Mask,Self::Action>>;
        }
        type Mask: Copy;
        type Action: Copy;
        type Child: DirectChild<Error = Self::Error>;
        type Command: HookTarget;
        type Error: super::child::WaitError;
        type Signals: SignalIo<Mask = Self::Mask, Child = Self::Action, Error = Self::Error>;

        fn protect(&mut self, setup: ChildSetup<Self::Mask,Self::Action>) -> (r: ()) {
            requires old(self).state().saved is None, old(self).state().stage is Initial,
            ensures final(self).actor() == old(self).actor(),
                final(self).state() == (State { saved: Some(setup), ..old(self).state() }),
                final(self).table() == old(self).table(), final(self).inherited() == old(self).inherited(),
        }
        fn select_group(&mut self) -> (r: group::Group) {
            requires old(self).state().saved is Some, old(self).state().stage is Initial,
            ensures crate::native_group::selected(&old(self).actor(),&final(self).actor(),r),
                final(self).state() == old(self).state(),
                final(self).table() == old(self).table(), final(self).inherited() == old(self).inherited(),
                r matches group::Group::Shared(pgid) ==> pgid > 0,
        }
        fn configure(&mut self, command: &mut Self::Command, group: group::Group) -> (r: ()) {
            requires old(self).state().saved is Some, old(self).state().stage is Initial,
            ensures crate::native_stdio_guard::same_launches(&old(self).actor(),&final(self).actor()),
                final(command).rejects_input() == old(command).rejects_input(),
                Self::streams(final(command)) == Self::streams(old(command)),
                final(self).actor() == old(self).actor(),
                final(command).invocation() == (old(command).invocation().0,Some(group.configured())),
                final(command).image() == old(command).image(),
                final(command).registrations() == old(command).registrations(),
                final(command).captures() == old(command).captures(),
                final(self).state() == (State { stage: Stage::Configured(group), ..old(self).state() }),
                final(self).table() == old(self).table(), final(self).inherited() == old(self).inherited(),
        }
        fn attach_lease(&mut self, command: &mut Self::Command, file: &<Self::Command as HookTarget>::File)
            -> (r: Result<(),Self::Error>) {
            requires old(self).state().stage is Configured,
            ensures crate::native_stdio_guard::same_launches(&old(self).actor(),&final(self).actor()),
                final(command).rejects_input() == old(command).rejects_input(),
                Self::streams(final(command)) == Self::streams(old(command)),
                crate::native_commit::retains(&old(self).actor(),&final(self).actor()),
                final(self).inherited() == old(self).inherited(),
                final(command).invocation() == old(command).invocation(),
                match r {
                    Ok(()) => final(self).state() == old(self).state()
                        && inheritance::lease_capture(*file,old(command).captures(),final(command).captures())
                        && final(command).image() == inheritance::supplied_image(old(command),final(command),true)
                        && inheritance::appended::<Self::Command>(old(command).registrations(),
                            final(command).registrations(),final(command).captures().last())
                        && inheritance::duplicated_table::<<Self::Command as HookTarget>::File,Self::Error>(
                            old(self).table(),final(self).table(),file,Ok(final(command).captures().last()[0])),
                    Err(error) => *final(command) == *old(command) && final(self).table() == old(self).table()
                        && Self::lease_denied(&old(self).actor(),&final(self).actor(),file.slot(),error)
                        && final(self).state() == (State {
                            stage: Stage::LeaseFailed(old(self).state().stage->Configured_0,error), ..old(self).state()
                        }),
                },
        }
        fn install(&mut self, command: &mut Self::Command, setup: ChildSetup<Self::Mask,Self::Action>) -> (r: ()) {
            requires old(self).state().stage matches Stage::Configured(group)
                    && old(command).invocation().1 == Some(group.configured()),
                old(self).state().saved == Some(setup),
            ensures final(self).actor() == old(self).actor(),
                final(command).rejects_input() == old(command).rejects_input(),
                Self::streams(final(command)) == Self::streams(old(command)),
                final(command).invocation() == old(command).invocation(),
                final(command).captures() == old(command).captures(),
                Self::supervisor(final(command)) == Some(setup), final(self).table() == old(self).table(),
                Self::before_supervisor(final(command)) == old(command).image(),
                final(command).registrations().len() > 0,
                final(command).registrations().drop_last() == old(command).registrations(),
                final(self).state() == (State { stage: Stage::Armed(old(self).state().stage->Configured_0), ..old(self).state() }),
        }
        fn spawn(&mut self, command: &mut Self::Command, watched: &Self::Mask,
            signals: &mut Self::Signals,
        ) -> (r: Result<Self::Child,Self::Error>) {
            requires old(self).state().stage matches Stage::Armed(group)
                    && old(command).invocation().1 == Some(group.configured()),
                old(self).state().saved matches Some(setup) && Self::supervisor(old(command)) == Some(setup)
                    && old(signals).phase() == signals::Phase::Ready(setup.saved().1,setup.saved().2),
                Self::watches(*watched), signals::can_wait(old(signals).child_observation()),
            ensures crate::native_pipes::stream_setup(&old(self).actor(),&final(self).actor(),
                    Self::streams(old(command)),old(command).rejects_input(),match r {
                        Ok(child) => Ok(admitted_streams(child.state().admission)), Err(e) => Err(e) }),
                crate::native_commit::retains(&old(self).actor(),&final(self).actor()),
                Self::streams(final(command)) == Self::streams(old(command)),
                final(command).invocation() == old(command).invocation(),
                final(command).captures() == old(command).captures(),
                final(command).registrations() == old(command).registrations(),
                Self::supervisor(final(command)) == Self::supervisor(old(command)),
                Self::before_supervisor(final(command)) == Self::before_supervisor(old(command)),
                r is Ok ==> !old(command).rejects_input(),
                r is Ok ==> crate::native_stdio_guard::born(&old(self).actor(),&final(self).actor()),
                crate::native_stdio_guard::born(&old(self).actor(),&final(self).actor()) ==> {
                    let setup = old(self).state().saved->Some_0;
                    &&& final(self).forked_image() == Some((Self::before_supervisor(old(command)),setup))
                },
                final(self).state() == (State { stage: match r {
                Ok(child) => Stage::Spawned(child.state().admission, *watched, None),
                Err(e) => Stage::Failed(e),
            }, ..old(self).state() }),
                old(signals).signal_schedule() matches Some(prior) && match r {
                    Ok(child) => crate::wake::pending_after_spawn(prior,child.state().admission.start,true),
                    Err(_) => final(signals).signal_schedule() matches Some(next)
                        && crate::wake::pending_after_spawn(prior,next,false),
                },
                r matches Ok(child) ==> child.state().admission.pid > 0
                    && child.state().admission.group == old(self).state().stage->Armed_0
                    && child.state().admission.sigchld == old(signals).child_observation().1
                    && child.state().admission.target == crate::native_task::Current::target(&final(self).actor())
                    && final(self).invoked() == Some(old(command).invocation())
                    && final(self).holds(child.state().admission)
                    && final(self).forked_mask() == Some(old(signals).child_observation().0.members())
                    && crate::native_stdio_guard::handoff(&old(self).actor(),&final(self).actor(),
                        Ok((child.state().admission.handle,child.state().admission.pid)),
                        old(signals).child_observation().0.members(),child.calling_mask())
                    && parent_without_peers(final(self).table(),child.state().admission.peers) == old(self).table()
                    && (final(self).inherited() matches Some((owner,table))
                        && owner == (child.state().admission.handle,child.state().admission.pid) && inheritance::retains(old(self).table(),table))
                    && child.consistent() && supervision::ready(child.state(),child.chronology())
                    && child.state().admission.start == child.schedule()
                    && child.chronology() == old(signals).chronology()
                    && final(signals).phase() is Supervising
                    && signals::extended(old(signals),final(signals),0)
                    && signals::phase_at(final(signals),final(signals).observations().len() as int) == old(signals).phase(),
                r matches Err(error) ==> final(self).table() == old(self).table()
                    && signals::can_wait(final(signals).child_observation())
                    && final(signals).child_observation().1 == old(signals).child_observation().1
                    && final(signals).chronology() == old(signals).chronology()
                    && crate::native_stdio_guard::setup_error(&old(self).actor(),&final(self).actor(),
                        error,old(command).rejects_input() && Self::has_nul(final(command)))
                    && crate::native_stdio_guard::handoff(&old(self).actor(),&final(self).actor(),Err(error),
                        old(signals).child_observation().0.members(),final(signals).child_observation().0.members())
                    && signals::extended(old(signals),final(signals),0)
                    && final(signals).phase() == old(signals).phase(),
        }
        fn pipe_error() -> (r: Self::Error) {
            ensures r == Self::pipe_diagnostic(), r != Self::Error::os(10),
        }
        fn release_child(
            &mut self, child: Self::Child, signals: &mut Self::Signals,
            #[cfg(verus_keep_ghost)] completed: Ghost<reap::Completed<Self::Error>>,
        ) -> (r: Option<UnrestoredStop<Self::Error>>) {
            requires old(self).state().stage matches Stage::Spawned(admission, _, None) && admission == child.state().admission,
                old(self).state().saved matches Some(setup)
                    && signals::phase_at(old(signals),old(signals).observations().len() as int)
                        == signals::Phase::Ready(setup.saved().1,setup.saved().2),
                old(signals).phase() is Supervising,
                old(self).holds(child.state().admission), child.consistent(),
                child.state().phase.releasable(),
            ensures crate::native_commit::retains(&old(self).actor(),&final(self).actor()),
                crate::native_stdio_guard::same_launches(&old(self).actor(),&final(self).actor()),
                r == child.state().unrestored_stop, final(self).invoked() == old(self).invoked(),
                final(self).forked_image() == old(self).forked_image(),
                signals::extended(old(signals),final(signals),0),
                final(signals).phase() == signals::phase_at(old(signals),old(signals).observations().len() as int),
                final(signals).child_observation().0.members() == child.calling_mask(),
                final(signals).chronology() == child.chronology(),
                final(signals).signal_schedule() == Some(child.schedule()),
                crate::wake::may_drain(child.state().admission.first,child.chronology())
                    || crate::wake::undrained(child.state().admission.start,child.schedule()),
                signals::can_wait(final(signals).child_observation()),
                final(signals).child_observation().1 == child.state().admission.sigchld,
                final(self).inherited() == old(self).inherited(),
                final(self).forked_mask() == old(self).forked_mask(),
                final(self).table() == parent_without_peers(old(self).table(),child.state().admission.peers),
                final(self).state() == (State {
                stage: Stage::Spawned(child.state().admission, old(self).state().stage->Spawned_1,
                    Some(Finished { completed: completed@,
                        stop: r, chronology: child.chronology(), schedule: child.schedule(),
                        blocked: child.calling_mask() })),
                ..old(self).state()
            }),
        }
        fn release(&mut self, signals: &Self::Signals) -> (r: ()) {
            requires old(self).state().saved matches Some(setup) &&
                signals::restoration(signals.phase(), setup.saved().1, setup.saved().2) is Some,
            ensures final(self).actor() == old(self).actor(),
                final(self).invoked() == old(self).invoked(),
                final(self).forked_image() == old(self).forked_image(),
                final(self).inherited() == old(self).inherited(), final(self).table() == old(self).table(),
                final(self).forked_mask() == old(self).forked_mask(),
                final(self).state() == (State { saved: None, ..old(self).state() }),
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

    pub(super) open spec fn lease_report<P: Parent>(
        before: &P, after: &P, original: &P::Command, command: &P::Command,
        lease: Option<&<P::Command as HookTarget>::File>, report: Report<P::Error>,
    ) -> bool {
        let stage = after.state().stage;
        &&& registrations(original,command,lease is Some,stage)
        &&& placement(before.table(),after.table(),original,command,
            match lease { Some(file) => Some(*file), None => None },stage)
        &&& stage is Initial ==> *command == *original
        &&& stage matches Stage::LeaseFailed(group,error) ==> {
            &&& command.image() == original.image()
            &&& lease matches Some(file) && exists|cut:P::Actor|
                #[trigger] crate::native_group::selected(&before.actor(),&cut,group)
                && P::lease_denied(&cut,&after.actor(),file.slot(),error)
            &&& report.result() == Ok(Outcome::LaunchFailed(error))
            &&& after.inherited() == before.inherited()
        }
        &&& stage matches Stage::Spawned(admission,_,_) ==> {
            let table = after.inherited()->Some_0.1;
            &&& after.inherited() matches Some((owner,_)) && owner == (admission.handle,admission.pid)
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
        if stage is Initial { signals::contiguous(before,after) }
        else { exists|ready:Seq<crate::wake::Observation>| {
            let end = match stage { Stage::Spawned(_,_,Some(done)) => done.chronology, _ => ready };
            &&& #[trigger] signals::pair::<S>(calls[i],calls[i+1],before.chronology(),ready)
            &&& crate::wake::prefix(ready,end)
            &&& stage matches Stage::Spawned(child,_,_) ==> child.first == ready.len() && ready.len() < end.len()
            &&& signals::pair::<S>(calls[i+2],calls[i+3],end,after.chronology())
        }}
    }

    // Spawn and supervision leave the signal setup trace unchanged.
    proof fn setup_prefix<S:SignalIo>(prior:&S,blocked:&S,before_restore:&S,restored:&S,mask:S::Mask,watched:S::Mask,
        stage:Stage<S::Mask,S::Error>)
        requires signals::extended(prior,blocked,2), signals::extended(blocked,before_restore,0),
            signals::extended(before_restore,restored,2),
            signals::contiguous(prior,blocked), signals::contiguous(before_restore,restored),
            !(stage is Initial), crate::wake::prefix(blocked.chronology(),before_restore.chronology()),
            stage matches Stage::Spawned(child,_,_) ==> child.first == blocked.chronology().len()
                && blocked.chronology().len() < before_restore.chronology().len(),
            before_restore.chronology() == match stage {
                Stage::Spawned(_,_,Some(done)) => done.chronology, _ => blocked.chronology() },
            signals::saved_from(blocked,mask,watched,2),
            signals::entry_mask(blocked,2) == prior.child_observation().0,
        ensures signal_history(prior,restored,stage), signals::extended(prior,restored,4), signals::saved_from(restored,mask,watched,4),
            signals::entry_mask(restored,4) == prior.child_observation().0,
            restored.observations()[restored.observations().len()-3] == blocked.observations().last(),
            signals::ready_mask(restored,(restored.observations().len()-2) as int)
                == signals::ready_mask(blocked,blocked.observations().len() as int),
    {
        reveal(signal_history);
        signals::chain(blocked,before_restore,restored,0,2);
        signals::chain(prior,blocked,restored,2,2);
        let ready = blocked.observations().len() as int;
        assert(restored.observations()[ready-2] == blocked.observations()[ready-2]);
        assert(restored.observations()[ready-1] == blocked.observations()[ready-1]);
        assert(signals::pair::<S>(restored.observations()[ready-2],restored.observations()[ready-1],
            prior.chronology(),blocked.chronology()));
    }

    // The final hook must capture the process ID observed before launch
    // and the exact values saved by the caller's signal setup.
    pub(super) open spec fn captured<S:SignalIo>(setup:ChildSetup<S::Mask,S::Child>, parent:i32, io:&S) -> bool {
        let (pid,mask,action) = setup.saved();
        &&& pid == parent
        &&& signals::phase_at(io,(io.observations().len()-2) as int) == signals::Phase::Ready(mask,action)
    }

    pub(super) open spec fn admitted_streams(admission:supervision::Admission) -> crate::native_pipes::Admitted {
        ((admission.handle,admission.pid),admission.peers)
    }

    pub(super) open spec fn spawn_reply<M,E>(stage:Stage<M,E>) -> Option<Result<crate::native_pipes::Admitted,E>> {
        match stage {
            Stage::Spawned(admission,_,_) => Some(Ok(admitted_streams(admission))),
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

    proof fn frame_route<K:crate::native_stdio_guard::Linux,M>(
        before:&K, start:&K, spawned:&K, after:&K, stage:Stage<M,K::Error>,
    )
        requires crate::native_stdio_guard::same_launches(before,start),
            crate::native_stdio_guard::same_launches(spawned,after),
            if spawn_reply(stage) is Some { channel_result(start,spawned,stage) }
            else { crate::native_stdio_guard::same_launches(start,spawned) },
        ensures channel_result(before,after,stage),
    {
        reveal(crate::native_stdio_guard::routed);
    }

    // Group and lease operations precede spawn. Supervision can later
    // consume the remaining peers without changing the launch observation.
    pub(super) closed spec fn stream_report<K:crate::native_pipes::Linux,M>(
        before:&K,after:&K,choices:crate::native_pipes::Streams,invalid:bool,stage:Stage<M,K::Error>
    ) -> bool {
        spawn_reply(stage) matches Some(reply) ==> exists|entry:K,returned:K|
            #[trigger] crate::native_pipes::stream_setup(&entry,&returned,choices,invalid,reply)
            && crate::native_commit::retains(before,&entry) && crate::native_commit::retains(&returned,after)
            && crate::native_stdio_guard::same_launches(before,&entry)
            && crate::native_stdio_guard::same_launches(&returned,after)
    }

    // One contract from the caller's command to its final report. The
    // pinned entry adapters supply these same operands at each boundary.
    pub(super) open spec fn session<P:Parent>(
        before:&P, after:&P, original:&P::Command, command:&P::Command,
        lease:Option<&<P::Command as HookTarget>::File>, prior:&P::Signals, signals:&P::Signals,
        parent:i32, watched:P::Mask, report:Report<P::Error>,
    ) -> bool {
        let stage = after.state().stage;
        &&& after.state().saved is None
        &&& reported(stage,watched,P::pipe_diagnostic(),report)
        &&& channel_result(&before.actor(),&after.actor(),stage)
        &&& stream_report(&before.actor(),&after.actor(),P::streams(original),original.rejects_input(),stage)
        &&& P::streams(original) == P::streams(command)
        &&& command.invocation().0 == original.invocation().0
        &&& stage is Failed || stage is Spawned ==> {
            &&& P::supervisor(command) matches Some(setup) && captured(setup,parent,signals)
            &&& P::before_supervisor(command) == inheritance::supplied_image(original,command,lease is Some)
        }
        &&& stage is Spawned ==> !original.rejects_input()
        &&& stage matches Stage::Spawned(admission,_,_) ==>
            after.invoked() == Some((original.invocation().0,Some(admission.group.configured())))
                && admission.target == crate::native_task::Current::target(&after.actor())
        &&& lease_report(before,after,original,command,lease,report)
        &&& crate::native_commit::retains(&before.actor(),&after.actor())
        &&& signal_reported(stage,signals,report,watched)
        &&& signal_history(prior,signals,stage)
        &&& signals::returned_child(prior,signals,report.restoration)
        &&& stage matches Stage::Failed(error) ==>
            crate::native_stdio_guard::setup_error(&before.actor(),&after.actor(),error,original.rejects_input() && P::has_nul(command))
        &&& rejection_mask(&before.actor(),&after.actor(),stage,signals)
        &&& signals::extended(prior,signals,signal_steps(report.restoration))
        &&& signals::entry_mask(signals,signal_steps(report.restoration)) == prior.child_observation().0
        &&& stage is Spawned ==> crate::native_stdio_guard::born(&before.actor(),&after.actor())
        &&& crate::native_stdio_guard::born(&before.actor(),&after.actor())
            ==> (after.forked_image() matches Some((image,setup)) && P::supervisor(command) == Some(setup)
                && image == inheritance::supplied_image(original,command,lease is Some) && captured(setup,parent,signals))
        &&& stage is Spawned ==> after.forked_mask()
            == signals::ready_mask(signals,(signals.observations().len()-2) as int)
        &&& group_report(&before.actor(),&after.actor(),stage,command.invocation().1)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).state() == (State { saved: None, stage: Stage::Initial }),
        old(signals).phase() == signals::Phase::Setup(*watched), P::watches(*watched),
        P::Signals::members(*watched).contains(17),
        inheritance::captured_bindings(old(command).captures(),old(io).table()),
    ensures session(old(io),final(io),old(command),final(command),lease,old(signals),final(signals),parent,*watched,r),
))]
pub(super) fn run<P: Parent>(
    io: &mut P,
    command: &mut P::Command,
    lease: Option<&<P::Command as HookTarget>::File>,
    signals: &mut P::Signals,
    parent: i32,
    watched: &P::Mask,
) -> Report<P::Error> {
    let (mask, action) = match signals::block(signals, watched) {
        Ok(saved) => saved,
        Err((e, restoration)) => {
            proof! {
                reveal(signal_history);
                reveal(signal_reported);
                frame_route(&io.actor(),&io.actor(),&io.actor(),&io.actor(),io.state().stage);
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
        io,
        command,
        lease,
        signals,
        setup,
        watched,
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(*old(signals))),
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).state() == (State { saved: None, stage: Stage::Initial }), P::watches(*watched),
        P::Signals::members(*watched).contains(17),
        inheritance::captured_bindings(old(command).captures(),old(io).table()),
        signals::prepared(&prior@,old(signals),*watched,setup.saved().1,setup.saved().2),
    ensures session(old(io),final(io),old(command),final(command),lease,&prior@,final(signals),setup.saved().0,*watched,r),
))]
#[inline]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(60))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn run_blocked<P: Parent>(
    io: &mut P,
    command: &mut P::Command,
    lease: Option<&<P::Command as HookTarget>::File>,
    signals: &mut P::Signals,
    setup: ChildSetup<P::Mask, P::Action>,
    watched: &P::Mask,
    #[cfg(verus_keep_ghost)] prior: Ghost<P::Signals>,
) -> Report<P::Error> {
    proof! { reveal(signal_reported); }
    proof_decl! { let ghost blocked = *signals; }
    io.protect(setup);
    let group = io.select_group();
    proof_decl! { let ghost selected = io.actor(); }
    io.configure(command, group);
    let attached = match lease {
        Some(file) => io.attach_lease(command, file),
        None => Ok(()),
    };
    proof_decl! {
        let ghost attached_table = io.table();
        let ghost attached_actor = io.actor();
    }
    proof! {
        if let Some(file) = lease {
            if attached is Ok {
                inheritance::duplicate_capture::<<P::Command as HookTarget>::File,P::Error>(
                    old(command).captures(),command.captures().last(),old(io).table(),attached_table,file);
            }
        }
    }
    let started = match attached {
        Ok(()) => {
            io.install(command, setup);
            io.spawn(command, watched, signals)
        }
        Err(error) => Err(error),
    };
    proof! {
        crate::native_commit::retain(&selected,&attached_actor,&io.actor());
        crate::native_commit::retain(&old(io).actor(),&selected,&attached_actor);
        if started is Ok {
            assert(!old(command).rejects_input());
            inheritance::preserve_captures(command.captures(),attached_table,io.inherited()->Some_0.1);
        }
    }
    proof_decl! {
        let ghost started_actor = io.actor();
        let ghost started_stage = io.state().stage;
    }
    proof! {
        assert(spawn_reply(started_stage) is Some ==> channel_result(&attached_actor,&started_actor,started_stage));
    }
    let outcome = match started {
        Err(error) => CommandResult::LaunchFailed(error),
        Ok(mut child) => {
            let completed = supervision::account(&mut child, group.shared(), P::pipe_error);
            let stop = io.release_child(
                child,
                signals,
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(completed)),
            );
            after_supervision(completed, stop)
        }
    };
    proof_decl! { let ghost before_restoring = *signals; }
    let restoration = setup.restore(signals);
    proof! {
        crate::native_commit::retain(&selected,&started_actor,&io.actor());
        setup_prefix(&prior@,&blocked,&before_restoring,signals,setup.saved().1,*watched,io.state().stage);
        assert(notifications(signals,io.state().stage));
    }
    io.release(signals);
    proof! {
        crate::native_commit::retain(&old(io).actor(),&selected,&io.actor());
        if let Some(reply) = spawn_reply(io.state().stage) {
            assert(crate::native_pipes::stream_setup(&attached_actor,&started_actor,P::streams(old(command)),old(command).rejects_input(),reply));
            assert(crate::native_commit::retains(&old(io).actor(),&attached_actor));
            assert(crate::native_commit::retains(&started_actor,&io.actor()));
            assert(crate::native_stdio_guard::same_launches(&old(io).actor(),&attached_actor));
            assert(crate::native_stdio_guard::same_launches(&started_actor,&io.actor()));
        }
        frame_route(&old(io).actor(),&attached_actor,&started_actor,&io.actor(),io.state().stage);
        assert(stream_report(&old(io).actor(),&io.actor(),P::streams(old(command)),old(command).rejects_input(),io.state().stage));
        assert(group_report(&old(io).actor(),&io.actor(),io.state().stage,command.invocation().1));
        assert(signals::restoration(signals.phase(), setup.saved().1, setup.saved().2) == Some(restoration));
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

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(result), open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == self.result(), (r == Ok(Outcome::Exited(WaitStatus(0)))) ==
            (self.outcome == CommandResult::Exited(WaitStatus(0)) && self.restored() is Ok),
    ))]
    pub(super) fn project(self) -> Result<Outcome<E>, E> {
        match self.outcome {
            CommandResult::SetupFailed(error) | CommandResult::SupervisionFailed { error, .. } => {
                Err(error)
            }
            CommandResult::LaunchFailed(error) => Ok(Outcome::LaunchFailed(error)),
            CommandResult::Exited(WaitStatus(0)) => match self.restoration.into_result() {
                Ok(()) => Ok(Outcome::Exited(WaitStatus(0))),
                Err(error) => Err(error),
            },
            CommandResult::Exited(status) => Ok(Outcome::Exited(status)),
        }
    }
}
