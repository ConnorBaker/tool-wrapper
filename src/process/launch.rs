//! Supervised launch in the parent, and the hook that returns to exec in the child.

use super::child::{Outcome, WaitStatus};
use super::entry::LAUNCH_FAILED;
use super::group::Group;
use super::reap::{self, DirectChild};
use super::signals::{self, SignalIo};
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
            Some(Ok(())) => r == Ok(ChildStep::Exec),
            Some(Err(e)) => r == Err(e),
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
    signals::restore(signals, &setup.mask, &setup.action)?;
    Ok(ChildStep::Exec)
}

pub(super) struct OutputPipes {
    pub stdout: bool,
    pub stderr: bool,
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
        Finished(C,Seq<supervision::Access<C,S>>,Seq<supervision::Access<C,S>>,Result<S,E>),
        Released,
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
                                Event::Finished(target, seen, cleaned, r) => {
                                    let terminal = match r { Ok(s) => Some(s), Err(_) => None };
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
        fn release_child(&mut self, child: Self::Child, waiter: Self::Waiter, result: &Result<WaitStatus,Self::Error>) -> (r: ()) {
            ensures final(self).events() == old(self).events().push(Event::Finished(child.identity(),waiter.state().accesses,child.actions(),*result)),
        }
        fn release(&mut self, signals: &impl SignalIo<Mask = Self::Mask, Child = Self::Action>) -> (r: ()) {
            requires old(self).events().len() > 0,
                old(self).events()[0] matches Event::Saved(mask, action) &&
                    signals::restoration(signals.phase(), mask, action) is Some,
            ensures final(self).events() == old(self).events().push(Event::Released),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).events() == seq![Event::Saved(*mask,*action)],
    ensures attempted(final(io).events(), parent, *watched, *mask, *action, r),
))]
fn attempt<P: Parent>(
    io: &mut P,
    parent: i32,
    watched: &P::Mask,
    mask: &P::Mask,
    action: &P::Action,
) -> Result<Outcome<WaitStatus, P::Error>, P::Error> {
    let group = io.group();
    io.configure(group.argument());
    if let Err(error) = io.attach_lease() {
        return Ok(Outcome::LaunchFailed(error));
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
            let result = reap::run(&mut waiter, &mut child, group.shared(), rejection);
            proof! { assert(child.actions().skip(0) =~= child.actions()); }
            io.release_child(child, waiter, &result);
            Ok(Outcome::Exited(result?))
        }
        Err(error) => Ok(Outcome::LaunchFailed(error)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).events().len() == 0, old(signals).phase() == signals::Phase::Setup(*watched),
    ensures if final(io).events().len() == 0 {
        r matches Err(e) && (final(signals).phase() == signals::Phase::BlockFailed(e)
            || (final(signals).phase() matches signals::Phase::RollbackAttempted(saved, original, _) &&
                original == e && signals::mask_boundary(final(signals), saved)))
    } else {
        let events = final(io).events();
        &&& events[0] matches Event::Saved(mask,action) && {
            &&& attempted(events.drop_last(), parent, *watched, mask, action, r)
            &&& signals::restoration(final(signals).phase(), mask, action) is Some
            &&& signals::mask_boundary(final(signals), mask)
        }
        &&& events.last() == Event::Released
    },
))]
pub(super) fn run<P: Parent, S: SignalIo<Mask = P::Mask, Child = P::Action, Error = P::Error>>(
    io: &mut P,
    signals: &mut S,
    parent: i32,
    watched: &P::Mask,
) -> Result<Outcome<WaitStatus, P::Error>, P::Error> {
    let (mask, action) = signals::block(signals, watched)?;
    io.protect(&mask, &action);
    proof! { assert(io.events() =~= seq![Event::Saved(mask, action)]); }
    let outcome = attempt(io, parent, watched, &mask, &action);
    let _ = signals::restore(signals, &mask, &action);
    io.release(signals);
    outcome
}
