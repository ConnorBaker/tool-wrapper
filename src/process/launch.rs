//! Supervised launch in the parent, and the hook that returns to exec in the child.

use super::child::{Outcome, WaitStatus};
use super::entry::LAUNCH_FAILED;
use super::group::Group;
use super::reap::{self, ChildCleanup, DirectChild};
use super::signals::{self, SignalIo, SignalRestoration, UnrestoredStop};
use super::supervision::Supervision;
#[cfg(verus_keep_ghost)]
use super::{identity, supervision};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// The installed closure takes ownership of the saved state. Only this module
// constructs or interprets the child's copy.
pub(super) struct ChildSetup<M, A> {
    parent: i32,
    mask: M,
    action: A,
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
    ensures match final(death).phase() {
        ChildPhase::Registered(Err(e)) => r == Err(e) && *final(signals) == *old(signals),
        ChildPhase::Rechecked(pid) if pid != Some(setup.saved().0) =>
            r == Ok(ChildStep::Exit(LAUNCH_FAILED)) && *final(signals) == *old(signals),
        ChildPhase::Rechecked(_) => signals::mask_boundary(final(signals), setup.saved().1) && match signals::restoration(final(signals).phase(), setup.saved().1, setup.saved().2) {
            Some(report) => match report.first() { Ok(()) => r == Ok(ChildStep::Exec), Err(e) => r == Err(e) },
            None => false,
        },
        _ => false,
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
    signals::restore(signals, &setup.mask, &setup.action).into_result()?;
    Ok(ChildStep::Exec)
}

pub(super) struct OutputPipes {
    pub stdout: bool,
    pub stderr: bool,
}

/// A command's primary outcome and the independent effects on its caller.
#[derive(Debug)]
pub struct Report<S, E> {
    /// Signal setup or supervision error, launch failure, or the direct child's status.
    pub outcome: Result<Outcome<S, E>, E>,
    /// A saved job-control signal disposition which the supervisor could not reinstall.
    pub unrestored_stop: Option<UnrestoredStop<E>>,
    /// Evidence from direct-child cleanup after fatal supervision, including
    /// any recovered terminal status. Other command outcomes require no cleanup.
    pub cleanup: Option<ChildCleanup<S, E>>,
    /// Each attempted restoration retains its own I/O result.
    pub restoration: SignalRestoration<E>,
}

verus! {
    pub(super) enum Event<M,A,C,S,E> {
        Saved(M,A),
        Group(Group),
        Configured(i32),
        Lease(Result<(),E>),
        Installed(i32,M,A),
        Spawned(Result<C,E>),
        Watching(C,M,OutputPipes,E),
        Finished(C,Seq<supervision::Access<C,S>>,Seq<supervision::Access<C,S>>,Result<S,E>,Option<ChildCleanup<S,E>>,Option<UnrestoredStop<E>>),
        Released(SignalRestoration<E>),
    }

    pub(crate) open spec fn cleanup_observed<M,A,C,E>(events: Seq<Event<M,A,C,WaitStatus,E>>) -> Option<ChildCleanup<WaitStatus,E>> {
        if events.len() > 7 {
            match events[7] { Event::Finished(_,_,_,_,cleanup,_) => cleanup, _ => None }
        } else { None }
    }

    pub(crate) open spec fn stop_observed<M,A,C,E>(events: Seq<Event<M,A,C,WaitStatus,E>>) -> Option<UnrestoredStop<E>> {
        if events.len() > 7 {
            match events[7] { Event::Finished(_,_,_,_,_,stop) => stop, _ => None }
        } else { None }
    }

    impl<S,E> Report<S,E> {
        pub open spec fn restored(self) -> Result<(),E> {
            match self.unrestored_stop { Some(stop) => Err(stop.error), None => self.restoration.first() }
        }
    }

    // A zero wait word authorizes success only if the caller's signal state was restored.
    // Every already-failing outcome retains its original status or error.
    impl<E> Report<WaitStatus,E> {
        pub(crate) open spec fn result(self) -> Result<Outcome<WaitStatus,E>,E> {
            if self.outcome == Ok(Outcome::Exited(WaitStatus(0))) && self.restored() is Err {
                Err(self.restored()->Err_0)
            } else { self.outcome }
        }
    }

    // The configuration argument and forwarding policy come from one group decision.
    // The mask given to the waiter is the watched mask. The child hook gets the
    // original mask and SIGCHLD action, copied from the parent before spawn.
    pub(super) open spec fn attempted<M,A,C,E>(
        events: Seq<Event<M,A,C,WaitStatus,E>>, parent: i32, watched: M,
        mask: M, action: A, result: Result<Outcome<WaitStatus,E>,E>,
    ) -> bool {
        &&& events.len() >= 4 && events[0] == Event::Saved(mask, action)
        &&& events[1] matches Event::Group(group) && {
            &&& events[2] == Event::Configured(match group { Group::Shared(pid) => pid, Group::ChildLed => 0 })
            &&& match events[3] {
                Event::Lease(Err(e)) => events.len() == 4 && result == Ok(Outcome::LaunchFailed(e)),
                Event::Lease(Ok(())) => {
                    &&& events.len() >= 6 && events[4] == Event::Installed(parent, mask, action)
                    &&& match events[5] {
                        Event::Spawned(Err(e)) => events.len() == 6 && result == Ok(Outcome::LaunchFailed(e)),
                        Event::Spawned(Ok(pid)) => events.len() == 8 &&
                            (events[6] matches Event::Watching(child, mask, pipes, pipe_error) &&
                            child == pid && mask == watched &&
                            match events[7] {
                                Event::Finished(target, seen, cleaned, r, observation, stop) => {
                                    let terminal = match r { Ok(s) => Some(s), Err(_) => None };
                                    &&& (observation is Some) == (r is Err)
                                    &&& (observation matches Some(ChildCleanup::Reaped(_))) == reap::terminal(cleaned,0)
                                    &&& stop is Some ==> r is Err
                                    &&& r matches Ok(s) ==> super::child::decoded(s.0) == Some(super::child::Child::Exited(s)) && cleaned.len() == 0
                                    &&& if pipes.stdout || pipes.stderr { seen.len() == 0 && r == Err(pipe_error) } else { seen.len() > 0 }
                                    &&& target == pid
                                    &&& supervision::addressed(seen, pid, group is Shared, terminal)
                                    &&& identity::owned_accesses(seen, cleaned, pid, group is Shared)
                                    &&& result == match r { Ok(s) => Ok(Outcome::Exited(s)), Err(e) => Err(e) }
                                },
                                _ => false,
                            }),
                        _ => false,
                    }
                },
                _ => false,
            }
        }
    }
}

proof_trait! {
    trait Parent {
        spec {
            spec fn events(&self) -> Seq<Event<Self::Mask,Self::Action,i32,WaitStatus,Self::Error>>;
            spec fn pipe_diagnostic() -> Self::Error;
        }
        type Mask: Copy;
        type Action: Copy;
        type Child: DirectChild<Error = Self::Error>;
        type Waiter: Supervision<Error = Self::Error, Child = Self::Child>;
        type Error: super::child::WaitError;

        fn protect(&mut self, mask: &Self::Mask, action: &Self::Action) -> (r: ()) {
            ensures final(self).events() == old(self).events().push(Event::Saved(*mask,*action)),
        }
        fn group(&mut self) -> (group: Group) {
            ensures final(self).events() == old(self).events().push(Event::Group(group)),
        }
        fn configure(&mut self, pgid: i32) -> (r: ()) {
            ensures final(self).events() == old(self).events().push(Event::Configured(pgid)),
        }
        fn attach_lease(&mut self) -> (r: Result<(),Self::Error>) {
            ensures final(self).events() == old(self).events().push(Event::Lease(r)),
        }
        fn install(&mut self, setup: ChildSetup<Self::Mask,Self::Action>) -> (r: ()) {
            ensures final(self).events() == old(self).events().push(Event::Installed(setup.saved().0,setup.saved().1,setup.saved().2)),
        }
        fn spawn(&mut self) -> (r: Result<Self::Child,Self::Error>) {
            ensures final(self).events() == old(self).events().push(Event::Spawned(match r {
                Ok(child) => Ok(child.identity()), Err(e) => Err(e),
            })), r matches Ok(child) ==> child.actions().len() == 0,
        }
        fn prepare_wait(&mut self, child: &mut Self::Child, watched: &Self::Mask)
            -> (r: (Self::Waiter, OutputPipes)) {
            ensures final(child).identity() == old(child).identity(), final(child).actions() == old(child).actions(),
                final(self).events() == old(self).events().push(Event::Watching(old(child).identity(),*watched,r.1,Self::pipe_diagnostic())),
                supervision::ready_to_supervise(&r.0),
        }
        fn pipe_error() -> (r: Self::Error) { ensures r == Self::pipe_diagnostic(), }
        fn release_child(&mut self, child: Self::Child, waiter: Self::Waiter, result: &Result<WaitStatus,Self::Error>) -> (r: Option<UnrestoredStop<Self::Error>>) {
            ensures r == waiter.state().unrestored_stop, final(self).events() == old(self).events().push(Event::Finished(child.identity(),waiter.state().accesses,child.actions(),*result,reap::account(&child,*result),r)),
        }
        fn release(&mut self, signals: &impl SignalIo<Mask = Self::Mask, Child = Self::Action, Error = Self::Error>) -> (r: ()) {
            requires old(self).events().len() > 0,
                old(self).events()[0] matches Event::Saved(mask, action) &&
                    signals::restoration(signals.phase(), mask, action) is Some,
            ensures old(self).events()[0] matches Event::Saved(mask, action) &&
                final(self).events() == old(self).events().push(
                    Event::Released(signals::restoration(signals.phase(), mask, action)->Some_0)),
        }
    }
}

type Attempt<E> = (
    Result<Outcome<WaitStatus, E>, E>,
    Option<ChildCleanup<WaitStatus, E>>,
    Option<UnrestoredStop<E>>,
);

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).events() == seq![Event::Saved(*mask,*action)],
    ensures attempted(final(io).events(), parent, *watched, *mask, *action, r.0), r.1 == cleanup_observed(final(io).events()), r.2 == stop_observed(final(io).events()),
))]
fn attempt<P: Parent>(
    io: &mut P,
    parent: i32,
    watched: &P::Mask,
    mask: &P::Mask,
    action: &P::Action,
) -> Attempt<P::Error> {
    let group = io.group();
    io.configure(group.argument());
    if let Err(error) = io.attach_lease() {
        return (Ok(Outcome::LaunchFailed(error)), None, None);
    }
    io.install(ChildSetup {
        parent,
        mask: *mask,
        action: *action,
    });
    match io.spawn() {
        Ok(mut child) => {
            let (mut waiter, pipes) = io.prepare_wait(&mut child, watched);
            let rejection = if pipes.stdout || pipes.stderr {
                Some(P::pipe_error())
            } else {
                None
            };
            let (result, cleanup) = reap::run(&mut waiter, &mut child, group.shared(), rejection);
            proof! { assert(child.actions().skip(0) =~= child.actions()); }
            let stop = io.release_child(child, waiter, &result);
            (
                match result {
                    Ok(s) => Ok(Outcome::Exited(s)),
                    Err(e) => Err(e),
                },
                cleanup,
                stop,
            )
        }
        Err(error) => (Ok(Outcome::LaunchFailed(error)), None, None),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).events().len() == 0, old(signals).phase() == signals::Phase::Setup(*watched),
    ensures r.cleanup == cleanup_observed(final(io).events()), r.unrestored_stop == stop_observed(final(io).events()),
        if final(io).events().len() == 0 {
        r.outcome matches Err(e) && match r.restoration {
            SignalRestoration::Unchanged => final(signals).phase() == signals::Phase::BlockFailed(e),
            SignalRestoration::Rollback { mask } => final(signals).phase() matches signals::Phase::RollbackAttempted(saved, original, rollback)
                && original == e && rollback == mask && signals::mask_boundary(final(signals), saved),
            _ => false,
        }
    } else {
        let events = final(io).events();
        &&& events[0] matches Event::Saved(mask,action) && {
            &&& signals::restoration(final(signals).phase(), mask, action) == Some(r.restoration)
            &&& events.last() == Event::Released(r.restoration) && r.restoration is Attempted
            &&& attempted(events.drop_last(), parent, *watched, mask, action, r.outcome)
            &&& signals::mask_boundary(final(signals), mask)
        }
    },
))]
pub(super) fn run<P: Parent, S: SignalIo<Mask = P::Mask, Child = P::Action, Error = P::Error>>(
    io: &mut P,
    signals: &mut S,
    parent: i32,
    watched: &P::Mask,
) -> Report<WaitStatus, P::Error> {
    let (mask, action) = match signals::block(signals, watched) {
        Ok(saved) => saved,
        Err((e, restoration)) => {
            return Report {
                outcome: Err(e),
                cleanup: None,
                unrestored_stop: None,
                restoration,
            };
        }
    };
    io.protect(&mask, &action);
    proof! { assert(io.events() =~= seq![Event::Saved(mask, action)]); }
    let (outcome, cleanup, unrestored_stop) = attempt(io, parent, watched, &mask, &action);
    let restoration = signals::restore(signals, &mask, &action);
    io.release(signals);
    Report {
        outcome,
        cleanup,
        unrestored_stop,
        restoration,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S, E> Report<S, E> {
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
        if let Some(stop) = &self.unrestored_stop {
            return Some(&stop.error);
        }
        self.restoration.error()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
        r == if zero && self.restored() is Err { Err(self.restored()->Err_0) } else { self.outcome },
    ))]
    pub(super) fn project_status(self, zero: bool) -> Result<Outcome<S, E>, E> {
        if zero {
            if let Some(stop) = self.unrestored_stop {
                return Err(stop.error);
            }
            self.restoration.into_result()?;
        }
        self.outcome
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<E> Report<WaitStatus, E> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.result(),))]
    pub(super) fn project(self) -> Result<Outcome<WaitStatus, E>, E> {
        let zero = matches!(&self.outcome, Ok(Outcome::Exited(WaitStatus(0))));
        self.project_status(zero)
    }
}
