//! Supervised launch in the parent, and the hook that returns to exec in the child.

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
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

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
        signals::extended(old(signals),final(signals),2),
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
        }
        type Error;
        fn arm_kill(&mut self) -> (r: Result<(),Self::Error>) {
            requires old(self).phase() is BeforeRegistration,
            ensures final(self).phase() == ChildPhase::Registered(r),
        }
        fn parent(&mut self) -> (pid: Option<i32>) {
            requires old(self).phase() == ChildPhase::Registered(Ok(())),
            ensures final(self).phase() == ChildPhase::Rechecked(pid),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(death).phase() is BeforeRegistration,
        old(signals).phase() == signals::Phase::Ready(setup.saved().1, setup.saved().2),
    ensures child_reply(setup, final(death).phase(), final(signals).phase()) == Some(r),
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
        pub(super) blocked: ISet<i32>,
    }

    pub(super) enum Stage<M,E> {
        Initial,
        Configured(group::Group),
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

    pub(super) open spec fn reported<M,E>(
        stage: Stage<M,E>, watched:M, pipe_error:E, report:Report<E>,
    ) -> bool {
        match stage {
            Stage::Initial => report.outcome is SetupFailed,
            Stage::Configured(_) => report.outcome is LaunchFailed && report.restoration is Attempted,
            Stage::Failed(error) => report.outcome == CommandResult::LaunchFailed(error) && report.restoration is Attempted,
            Stage::Spawned(admission, mask, Some(Finished { completed, stop, chronology, .. })) => {
                &&& mask == watched && report.restoration is Attempted
                &&& admission.pid > 0
                &&& report.outcome == command_result(completed, stop)
                &&& supervision::completed_wait(admission,completed,supervision::completed_attempt(completed,chronology))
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
                    Stage::Configured(group) | Stage::Armed(group) => group == choice,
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

    pub(super) open spec fn signal_reported<S: SignalIo>(
        stage: Stage<S::Mask,S::Error>, io: &S, r: Report<S::Error>,
    ) -> bool {
        if stage is Initial {
            r.outcome matches CommandResult::SetupFailed(e) && match r.restoration {
                SignalRestoration::Unchanged => io.phase() == signals::Phase::BlockFailed(e),
                SignalRestoration::Rollback { mask } => io.phase() matches signals::Phase::RollbackAttempted(saved, original, rollback)
                    && original == e && rollback == mask && signals::mask_boundary(io, saved)
                    && signals::phase_at(io,(io.observations().len() - 1) as int) == signals::Phase::SetupFailed(saved,e),
                _ => false,
            }
        } else {
            &&& stage matches Stage::Spawned(_,_,Some(finished)) ==> signals::restored_from(io,finished.blocked)
            &&& exists|mask:S::Mask, action:S::Child| #[trigger] signals::restoration(io.phase(), mask, action) == Some(r.restoration)
                && signals::mask_boundary(io, mask)
                && signals::phase_at(io,(io.observations().len() - 2) as int) == signals::Phase::Ready(mask,action)
        }
    }
}

proof_trait! {
    trait Parent {
        spec {
            type Actor: crate::native_group::Observed;
            spec fn actor(&self) -> Self::Actor;
            spec fn before_supervisor(command:&Self::Command) -> <Self::Command as HookTarget>::Image;
            spec fn forked_image(&self) -> Option<<Self::Command as HookTarget>::Image>;
            spec fn state(&self) -> State<Self::Mask,Self::Action,Self::Error>;
            spec fn pipe_diagnostic() -> Self::Error;
            spec fn watches(mask: Self::Mask) -> bool;
            spec fn holds(&self, admission: supervision::Admission) -> bool;
            spec fn invoked(&self) -> Option<(int,Option<i32>)>;
            spec fn table(&self) -> inheritance::DescriptorTable;
            spec fn inherited(&self) -> Option<((int,i32),inheritance::DescriptorTable)>;
            spec fn forked_mask(&self) -> Option<ISet<i32>>;
            spec fn registered(command: &Self::Command, setup: ChildSetup<Self::Mask,Self::Action>) -> bool;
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
            ensures crate::native_commit::retains(&old(self).actor(),&final(self).actor()),
                final(command).invocation() == (old(command).invocation().0,Some(group.configured())),
                final(command).image() == old(command).image(),
                final(command).captures() == old(command).captures(),
                final(self).state() == (State { stage: Stage::Configured(group), ..old(self).state() }),
                final(self).table() == old(self).table(), final(self).inherited() == old(self).inherited(),
        }
        fn attach_lease(&mut self, command: &mut Self::Command, file: &<Self::Command as HookTarget>::File)
            -> (r: Result<(),Self::Error>) {
            requires old(self).state().stage is Configured,
            ensures crate::native_commit::retains(&old(self).actor(),&final(self).actor()),
                final(self).state() == old(self).state(), final(self).inherited() == old(self).inherited(),
                final(command).invocation() == old(command).invocation(),
                match r {
                    Ok(()) => inheritance::lease_capture(*file,old(command).captures(),final(command).captures())
                        && final(command).image() == inheritance::supplied_image(old(command),final(command),true)
                        && final(command).lease_hook(0) == Some(final(command).captures().last())
                        && inheritance::duplicated_table::<<Self::Command as HookTarget>::File,Self::Error>(
                            old(self).table(),final(self).table(),file,Ok(*final(command).captures().last()[0])),
                    Err(_) => *final(command) == *old(command) && final(self).table() == old(self).table(),
                },
        }
        fn install(&mut self, command: &mut Self::Command, setup: ChildSetup<Self::Mask,Self::Action>) -> (r: ()) {
            requires old(self).state().stage matches Stage::Configured(group)
                    && old(command).invocation().1 == Some(group.configured()),
                old(self).state().saved == Some(setup),
            ensures crate::native_commit::retains(&old(self).actor(),&final(self).actor()),
                final(command).invocation() == old(command).invocation(),
                final(command).captures() == old(command).captures(),
                Self::registered(final(command),setup), final(self).table() == old(self).table(),
                Self::before_supervisor(final(command)) == old(command).image(),
                final(command).lease_hook(1) == old(command).lease_hook(0),
                final(self).state() == (State { stage: Stage::Armed(old(self).state().stage->Configured_0), ..old(self).state() }),
        }
        fn spawn(&mut self, command: &mut Self::Command, watched: &Self::Mask,
            signals: &mut Self::Signals,
        ) -> (r: Result<Self::Child,Self::Error>) {
            requires old(self).state().stage matches Stage::Armed(group)
                    && old(command).invocation().1 == Some(group.configured()),
                old(self).state().saved matches Some(setup) && Self::registered(old(command),setup)
                    && old(signals).phase() == signals::Phase::Ready(setup.saved().1,setup.saved().2),
                Self::watches(*watched), signals::can_wait(old(signals).child_observation()),
            ensures crate::native_commit::retains(&old(self).actor(),&final(self).actor()),
                final(command).invocation() == old(command).invocation(),
                final(command).captures() == old(command).captures(),
                final(command).lease_hook(1) == old(command).lease_hook(1),
                final(self).state() == (State { stage: match r {
                Ok(child) => Stage::Spawned(child.state().admission, *watched, None),
                Err(e) => Stage::Failed(e),
            }, ..old(self).state() }),
                r matches Ok(child) ==> child.state().admission.pid > 0
                    && child.state().admission.group == old(self).state().stage->Armed_0
                    && final(self).invoked() == Some(old(command).invocation())
                    && final(self).forked_image() == Some(Self::before_supervisor(old(command)))
                    && final(self).holds(child.state().admission)
                    && final(self).forked_mask() == Some(old(signals).child_observation().0.members())
                    && parent_without_peers(final(self).table(),child.state().admission.peers) == old(self).table()
                    && (final(self).inherited() matches Some((owner,table))
                        && owner == (child.state().admission.handle,child.state().admission.pid) && inheritance::retains(old(self).table(),table))
                    && child.consistent() && supervision::ready(child.state())
                    && final(signals).phase() is Supervising
                    && signals::extended(old(signals),final(signals),0)
                    && signals::phase_at(final(signals),final(signals).observations().len() as int) == old(signals).phase(),
                r is Err ==> final(self).table() == old(self).table()
                    && signals::extended(old(signals),final(signals),0)
                    && final(signals).phase() == old(signals).phase(),
        }
        fn pipe_error() -> (r: Self::Error) {
            ensures r == Self::pipe_diagnostic(), !Self::Child::lost(r),
        }
        fn release_child(&mut self, child: Self::Child, signals: &mut Self::Signals) -> (r: Option<UnrestoredStop<Self::Error>>) {
            requires old(self).state().stage matches Stage::Spawned(admission, _, None) && admission == child.state().admission,
                old(self).state().saved matches Some(setup)
                    && signals::phase_at(old(signals),old(signals).observations().len() as int)
                        == signals::Phase::Ready(setup.saved().1,setup.saved().2),
                old(signals).phase() is Supervising,
                old(self).holds(child.state().admission), child.consistent(),
                reap::completed::<Self::Child>(child.state().phase) is Some,
                supervision::completed_wait(child.state().admission,
                    reap::completed::<Self::Child>(child.state().phase)->Some_0,
                    supervision::completed_attempt(reap::completed::<Self::Child>(child.state().phase)->Some_0,
                        child.chronology())),
            ensures crate::native_commit::retains(&old(self).actor(),&final(self).actor()),
                r == child.state().unrestored_stop, final(self).invoked() == old(self).invoked(),
                final(self).forked_image() == old(self).forked_image(),
                signals::extended(old(signals),final(signals),0),
                final(signals).phase() == signals::phase_at(old(signals),old(signals).observations().len() as int),
                final(signals).child_observation().0.members() == child.calling_mask(),
                final(self).inherited() == old(self).inherited(),
                final(self).forked_mask() == old(self).forked_mask(),
                final(self).table() == parent_without_peers(old(self).table(),child.state().admission.peers),
                final(self).state() == (State {
                stage: Stage::Spawned(child.state().admission, old(self).state().stage->Spawned_1,
                    Some(Finished { completed: reap::completed::<Self::Child>(child.state().phase)->Some_0,
                        stop: r, chronology: child.chronology(), blocked: child.calling_mask() })),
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

    pub(super) open spec fn lease_report<P: Parent>(
        before: &P, after: &P, original: &P::Command, command: &P::Command,
        lease: Option<&<P::Command as HookTarget>::File>, report: Report<P::Error>,
    ) -> bool {
        let stage = after.state().stage;
        &&& match stage {
            Stage::Initial => *command == *original && after.table() == before.table(),
            Stage::Configured(_) => {
                &&& command.captures() == original.captures()
                &&& lease is Some && report.outcome is LaunchFailed
                &&& after.table() == before.table() && after.inherited() == before.inherited()
            },
            _ => match lease {
                Some(file) => {
                    let owners = command.captures().last();
                    &&& inheritance::lease_capture(*file,original.captures(),command.captures())
                    &&& command.lease_hook(1) == Some(owners)
                    &&& inheritance::duplicated_table::<<P::Command as HookTarget>::File,P::Error>(
                        before.table(),after.table(),file,Ok(*owners[0]))
                },
                None => command.captures() == original.captures() && after.table() == before.table(),
            },
        }
        &&& stage matches Stage::Spawned(admission,_,_) ==> {
            let table = after.inherited()->Some_0.1;
            &&& after.forked_image() == Some(inheritance::supplied_image(original,command,lease is Some))
            &&& after.inherited() matches Some((owner,_)) && owner == (admission.handle,admission.pid)
            &&& inheritance::captured_bindings(command.captures(),table)
            &&& match lease {
                Some(file) => {
                    let copy = *command.captures().last()[0];
                    table[copy.slot()] == (inheritance::Descriptor { description: file.description(), close_on_exec: true })
                },
                None => true,
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).state() == (State { saved: None, stage: Stage::Initial }),
        old(signals).phase() == signals::Phase::Setup(*watched), P::watches(*watched),
        P::Signals::members(*watched).contains(17),
        inheritance::captured_bindings(old(command).captures(),old(io).table()),
    ensures final(io).state().saved is None, reported(final(io).state().stage,*watched,P::pipe_diagnostic(),r),
        final(command).invocation().0 == old(command).invocation().0,
        final(io).state().stage matches Stage::Spawned(admission,_,_) ==>
            final(io).invoked() == Some((old(command).invocation().0,Some(admission.group.configured()))),
        lease_report(old(io),final(io),old(command),final(command),lease,r),
        crate::native_commit::retains(&old(io).actor(),&final(io).actor()),
        signal_reported(final(io).state().stage,final(signals),r),
        signals::extended(old(signals),final(signals),signal_steps(r.restoration)),
        final(io).state().stage is Spawned ==> final(io).forked_mask()
            == signals::ready_mask(final(signals),(final(signals).observations().len()-2) as int),
        group_report(&old(io).actor(),&final(io).actor(),final(io).state().stage,final(command).invocation().1),
))]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(30))]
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
    proof_decl! { let ghost blocked = *signals; }
    io.protect(setup);
    let group = io.select_group();
    proof_decl! { let ghost selected = io.actor(); }
    io.configure(command, group);
    proof_decl! { let ghost configured = io.actor(); }
    let attached = match lease {
        Some(file) => io.attach_lease(command, file),
        None => Ok(()),
    };
    proof_decl! {
        let ghost attached_table = io.table();
        let ghost attached_actor = io.actor();
    }
    proof! {
        crate::native_commit::retain(&selected,&configured,&attached_actor);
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
            proof_decl! { let ghost armed = io.actor(); }
            let spawned = io.spawn(command, watched, signals);
            proof! { crate::native_commit::retain(&attached_actor,&armed,&io.actor()); }
            spawned
        }
        Err(error) => Err(error),
    };
    proof! {
        crate::native_commit::retain(&selected,&attached_actor,&io.actor());
        if started is Ok {
            inheritance::preserve_captures(command.captures(),attached_table,io.inherited()->Some_0.1);
        }
    }
    proof_decl! { let ghost started_actor = io.actor(); }
    let outcome = match started {
        Err(error) => CommandResult::LaunchFailed(error),
        Ok(mut child) => {
            let completed = supervision::account(&mut child, group.shared(), P::pipe_error);
            let stop = io.release_child(child, signals);
            after_supervision(completed, stop)
        }
    };
    proof_decl! { let ghost before_restoring = *signals; }
    let restoration = setup.restore(signals);
    proof! {
        crate::native_commit::retain(&selected,&started_actor,&io.actor());
        signals::chain(&blocked,&before_restoring,signals,0,2);
        signals::chain(old(signals),&blocked,signals,2,2);
        let ready = blocked.observations().len() as int;
        assert(signals.observations()[ready-2] == blocked.observations()[ready-2]);
    }
    io.release(signals);
    proof! {
        crate::native_commit::retain(&old(io).actor(),&selected,&io.actor());
        assert(group_report(&old(io).actor(),&io.actor(),io.state().stage,command.invocation().1));
        assert(signals::restoration(signals.phase(), mask, action) == Some(restoration));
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
