//! Save and restore the signal state shared by the supervisor and its child.

#[cfg(verus_keep_ghost)]
use vstd::{iset::ISet, prelude::*};

verus! {
    #[derive(Clone, Copy)]
    pub(crate) struct Mask {
        pub(crate) word: u64,
    }

    impl Mask {
        pub(crate) open spec fn members(&self) -> ISet<i32> {
            ISet::new(|n: i32| 1 <= n <= 64 && (self.word & (1u64 << ((n - 1) as u32))) != 0)
        }

        pub(crate) proof fn empty(self)
            requires self.word == 0,
            ensures self.members() =~= ISet::<i32>::empty(),
        {
            assert forall|n:i32| !#[trigger] self.members().contains(n) by {
                let bit = (n - 1) as u32;
                assert((0u64 & (1u64 << bit)) == 0) by (bit_vector);
            }
        }
    }

#[derive(Clone, Copy)]
pub(crate) enum Restorer {
    Absent, Unspecified, Address(usize), GnuRt, Musl, MuslRt,
}

#[derive(Clone, Copy)]
pub(crate) struct KernelAction {
    pub(crate) handler: usize,
    pub(crate) flags: u64,
    pub(crate) restorer: Restorer,
    pub(crate) mask: Mask,
}


pub(crate) trait SignalState {
    spec fn blocked(&self) -> Mask;
    spec fn disposition(&self, signal:i32) -> KernelAction;
}

pub(crate) open spec fn child_observation<S: SignalState + ?Sized>(state: &S) -> (Mask, KernelAction) {
    (state.blocked(),state.disposition(17))
}

pub(crate) open spec fn can_wait(observed: (Mask, KernelAction)) -> bool {
    observed.0.members().contains(17) && observed.1.handler == 0 && observed.1.flags & 3u64 == 0
}
}

/// Failed restoration of a job-control signal disposition during supervision.
#[derive(Debug)]
pub struct UnrestoredStop<E> {
    /// Signal whose temporary disposition may remain installed.
    pub signal: i32,
    /// Error from reinstalling the saved disposition.
    pub error: E,
}

/// Operations attempted to put the supervisor's signal state back as it was.
#[derive(Debug)]
pub enum SignalRestoration<E> {
    /// Blocking the watched set failed before the caller state changed.
    Unchanged,
    /// Setting up SIGCHLD failed after blocking. Only the mask needed restoration.
    Rollback {
        /// Restoring the saved mask after setup failed.
        mask: Result<(), E>,
    },
    /// Both calls returned, in disposition-then-mask order.
    Attempted {
        /// Reinstalling the original SIGCHLD disposition.
        disposition: Result<(), E>,
        /// Reinstalling the thread's original signal mask.
        mask: Result<(), E>,
    },
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<E> SignalRestoration<E> {
    /// First failed restoration in syscall order, if any.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures match self.first() {
        Err(e) => r matches Some(observed) && *observed == e,
        Ok(()) => r is None,
    },))]
    pub fn error(&self) -> Option<&E> {
        match self {
            Self::Unchanged => None,
            Self::Attempted {
                disposition: Err(e),
                ..
            } => Some(e),
            Self::Rollback { mask } | Self::Attempted { mask, .. } => mask.as_ref().err(),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(first), open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == self.first(),
            self matches SignalRestoration::Attempted { disposition: Err(error), .. } ==> r == Err(error),
    ))]
    /// Return the first failed restoration in syscall order.
    ///
    /// # Errors
    /// Returns the disposition error first, then the mask error.
    pub fn into_result(self) -> Result<(), E> {
        match self {
            Self::Unchanged => Ok(()),
            Self::Rollback { mask } => mask,
            Self::Attempted {
                disposition: Err(error),
                ..
            } => Err(error),
            Self::Attempted { mask, .. } => mask,
        }
    }
}

verus! {
    // One successful SIG_SETMASK observation. Linux samples these sets at the
    // mask change, after the disposition restore. Handlers may run before
    // userspace regains control; the sample does not predict their return.
    pub(super) struct MaskChange {
        pub pending: ISet<i32>,
        pub before: ISet<i32>,
        pub after: ISet<i32>,
    }

    pub(super) open spec fn newly_eligible(change: MaskChange) -> ISet<i32> {
        change.pending.difference(change.after).difference(change.pending.difference(change.before))
    }

    pub(super) enum Phase<Mask, Child, Error> {
        Setup(Mask),
        BlockFailed(Error),
        Blocked(Mask),
        SetupFailed(Mask, Error),
        // The parent saved this pair before spawn. The child inherits a copy.
        Ready(Mask, Child),
        Supervising,
        RollbackAttempted(Mask, Error, Result<(),Error>),
        ChildRestoreAttempted(Mask, Child, Result<(), Error>),
        RestoreAttempted(Mask, Child, Result<(), Error>, Result<(), Error>),
    }
}

// Each signal operation contributes one semantic call. Sharing this
// clause avoids a circular dependency on the trait being specified.
#[cfg(verus_keep_ghost)]
#[allow(unused_macros)] // Erased on the second Verus pass.
macro_rules! one_call {
    ($io:ident) => {
        verus_proof_expr!({
            let before = old($io);
            let after = &*final($io);
            let event = after.observations().last();
            &&& before.observations().is_prefix_of(after.observations())
            &&& after.observations().len() == before.observations().len()+1
            &&& after.starting_phase() == before.starting_phase()
            &&& Self::replay(before.starting_phase(),before.observations()) == before.phase()
            &&& Self::mask_cut(event) == (before.child_observation().0,after.child_observation().0)
            &&& before.signal_schedule() == Some(Self::schedule_cut(event).0)
            &&& after.signal_schedule() == Some(Self::schedule_cut(event).1)
            &&& Self::recorded(event,before.chronology(),after.chronology())
        })
    };
}

proof_trait! {
    trait SignalIo {
        spec {
            type Event;
            spec fn chronology(&self) -> Seq<Observation>;
            spec fn recorded(event:Self::Event,prior:Seq<Observation>,log:Seq<Observation>) -> bool;
            spec fn observations(&self) -> Seq<Self::Event>;
            spec fn starting_phase(&self) -> Phase<Self::Mask, Self::Child, Self::Error>;
            spec fn replay(start:Phase<Self::Mask,Self::Child,Self::Error>, events:Seq<Self::Event>)
                -> Phase<Self::Mask,Self::Child,Self::Error>;
            spec fn phase(&self) -> Phase<Self::Mask, Self::Child, Self::Error>;
            // Effective mask bits, as interpreted by the calling thread's ABI.
            spec fn members(mask: Self::Mask) -> ISet<i32>;
            spec fn restorable(entry:Mask) -> ISet<i32>;
            spec fn saved_child(prior:KernelAction) -> Self::Child;
            spec fn installed_child(action:Self::Child) -> KernelAction;
            spec fn default_disposition() -> KernelAction;
            spec fn mask_effect(event:Self::Event) -> Option<MaskChange>;
            spec fn mask_cut(event:Self::Event) -> (Mask,Mask);
            spec fn signal_schedule(&self) -> Option<Schedule>;
            spec fn schedule_cut(event:Self::Event) -> (Schedule,Schedule);
            spec fn child_observation(&self) -> (Mask, KernelAction);
        }

        type Mask;
        type Child;
        type Error;

        fn block(&mut self, watched: &Self::Mask) -> (result: Result<Self::Mask, Self::Error>) {
            requires old(self).phase() == Phase::Setup(*watched),
            ensures one_call!(self),
                final(self).phase() == match result {
                Ok(mask) => Phase::Blocked(mask),
                Err(error) => Phase::BlockFailed(error),
            },
                final(self).child_observation().1 == old(self).child_observation().1,
                result is Err ==> final(self).child_observation().0 == old(self).child_observation().0,
                result matches Ok(saved) ==> Self::members(saved) == Self::restorable(old(self).child_observation().0),
                result is Ok ==> final(self).child_observation().0.members() =~=
                    old(self).child_observation().0.members().union(Self::members(*watched)),
                result is Ok ==> (Self::mask_effect(final(self).observations().last()) matches Some(change)
                    && change.after == final(self).child_observation().0.members()),
        }

        fn default_child(&mut self) -> (result: Result<Self::Child, Self::Error>) {
            requires old(self).phase() is Blocked,
            ensures one_call!(self),
                final(self).phase() == match result {
                Ok(child) => Phase::Ready(old(self).phase()->Blocked_0, child),
                Err(error) => Phase::SetupFailed(old(self).phase()->Blocked_0, error),
            },
                final(self).child_observation().0 == old(self).child_observation().0,
                match result {
                    Ok(saved) => saved == Self::saved_child(old(self).child_observation().1)
                        && final(self).child_observation().1 == Self::default_disposition(),
                    Err(_) => final(self).child_observation().1 == old(self).child_observation().1,
                },
                result is Ok ==> final(self).child_observation().1.handler == 0
                    && final(self).child_observation().1.flags & 3u64 == 0,
        }

        fn restore_child(&mut self, child: &Self::Child) -> (result: Result<(), Self::Error>) {
            requires old(self).phase() matches Phase::Ready(_, saved) && saved == *child,
            ensures one_call!(self),
                can_wait(old(self).child_observation()) ==> final(self).chronology().len() >= 1
                    && wake::at_action(old(self).signal_schedule()->Some_0,final(self).chronology().last()),
                final(self).child_observation().1 == if result is Ok {
                    Self::installed_child(*child)
                } else { old(self).child_observation().1 },
                final(self).phase() == Phase::ChildRestoreAttempted(old(self).phase()->Ready_0, *child, result),
        }

        fn restore_mask(&mut self, mask: &Self::Mask) -> (result: Result<(), Self::Error>) {
            requires match old(self).phase() {
                Phase::SetupFailed(saved, _) | Phase::ChildRestoreAttempted(saved, _, _) => saved == *mask,
                _ => false,
            },
            ensures one_call!(self),
                final(self).chronology() == old(self).chronology().push(final(self).chronology().last()),
                Self::mask_effect(final(self).observations().last()) matches Some(change) ==>
                    change.after == Self::members(*mask) && change.after == final(self).child_observation().0.members(),
                Self::mask_effect(final(self).observations().last()) is Some <==> result is Ok,
                final(self).child_observation().1 == old(self).child_observation().1,
                result is Err ==> final(self).child_observation().0 == old(self).child_observation().0,
                final(self).phase() == match old(self).phase() {
                Phase::SetupFailed(saved, error) => Phase::RollbackAttempted(saved, error, result),
                Phase::ChildRestoreAttempted(mask, saved, child) => Phase::RestoreAttempted(mask, saved, child, result),
                _ => old(self).phase(),
            },
        }
    }
}

verus! {
    // Each pair of libc operations must explain consecutive native
    // observations. There may be multiple raw requests in one operation.
    pub(super) open spec fn pair<S:SignalIo>(
        a:S::Event, b:S::Event, prior:Seq<Observation>, log:Seq<Observation>,
    ) -> bool {
        exists|mid:Seq<Observation>| #[trigger] S::recorded(a,prior,mid) && S::recorded(b,mid,log)
    }

    pub(super) open spec fn contiguous<S:SignalIo>(before:&S,after:&S) -> bool {
        let i=before.observations().len() as int;
        let calls=after.observations();
        let prior=before.chronology();
        let log=after.chronology();
        if calls.len() == i+1 { S::recorded(calls[i],prior,log) }
        else if calls.len() == i+2 { pair::<S>(calls[i],calls[i+1],prior,log) }
        else { calls.len() == i+3 && exists|mid:Seq<Observation>|
            #[trigger] pair::<S>(calls[i],calls[i+1],prior,mid) && S::recorded(calls[i+2],mid,log) }
    }

    pub(super) open spec fn phase_at<S: SignalIo>(io:&S, cut:int) -> Phase<S::Mask,S::Child,S::Error> {
        S::replay(io.starting_phase(),io.observations().take(cut))
    }

    pub(super) open spec fn extended<S: SignalIo>(before:&S, after:&S, count:nat) -> bool {
        &&& before.observations().is_prefix_of(after.observations())
        &&& after.observations().len() == before.observations().len() + count
        &&& after.starting_phase() == before.starting_phase()
    }

    pub(super) proof fn chain<S: SignalIo>(before:&S, cut:&S, after:&S, left:nat, right:nat)
        requires extended(before,cut,left), extended(cut,after,right),
        ensures extended(before,after,left+right),
    {
        assert(after.observations().take(before.observations().len() as int) =~= before.observations());
    }

    // Index relative to the start of this setup, even when the log has a prefix.
    pub(super) open spec fn entry_mask<S:SignalIo>(io:&S, count:nat) -> Mask {
        S::mask_cut(io.observations()[(io.observations().len()-count) as int]).0
    }

    pub(super) open spec fn saved_from<S:SignalIo>(io:&S, saved:S::Mask, watched:S::Mask, count:nat) -> bool {
        let at = (io.observations().len()-count) as int;
        let block = S::mask_cut(io.observations()[at]);
        let install = S::mask_cut(io.observations()[at+1]);
        &&& 2 <= count <= io.observations().len()
        &&& S::members(saved) == S::restorable(block.0)
        &&& block.1.members() == block.0.members().union(S::members(watched))
        &&& block.1 == install.0 && install.1 == install.0
        &&& ready_mask(io,at+2) == Some(block.1.members())
    }

    pub(super) open spec fn ready_mask<S: SignalIo>(io:&S, cut:int) -> Option<ISet<i32>> {
        if 2 <= cut <= io.observations().len() {
            match S::mask_effect(io.observations()[cut-2]) {
                Some(effect) => Some(effect.after),
                None => None,
            }
        } else { None }
    }

    pub(super) open spec fn restore_schedule<S:SignalIo>(io:&S) -> Schedule {
        S::schedule_cut(io.observations()[io.observations().len()-2]).0
    }

    pub(super) open spec fn restoring<S:SignalIo>(io:&S) -> bool {
        let log = io.chronology();
        log.len() >= 2 && wake::at_action(restore_schedule(io),log[log.len()-2])
    }

    pub(super) open spec fn restored_from<S:SignalIo>(io:&S, start:ISet<i32>) -> bool {
        let end = io.observations().len() as int;
        let action = S::mask_cut(io.observations()[end-2]);
        let mask = S::mask_cut(io.observations()[end-1]);
        &&& end >= 2
        &&& action.0.members() == start
        &&& action.1 == mask.0
        &&& mask.1 == io.child_observation().0
    }

    pub(super) open spec fn restoration<M, A, E>(phase: Phase<M,A,E>, mask: M, action: A) -> Option<SignalRestoration<E>> {
        match phase {
            Phase::RestoreAttempted(m, a, disposition, mask_result) if m == mask && a == action =>
                Some(SignalRestoration::Attempted { disposition, mask: mask_result }),
            _ => None,
        }
    }

    pub(super) open spec fn restore_action<S:SignalIo>(
        before:KernelAction, after:KernelAction, saved:S::Child, result:SignalRestoration<S::Error>,
    ) -> bool {
        result matches SignalRestoration::Attempted { disposition, .. }
            && after == if disposition is Ok { S::installed_child(saved) } else { before }
    }

    // Only the disposition call can replace SIGCHLD. The later mask result
    // cannot undo its effect. Libc may normalize both the saved and installed forms.
    pub(super) open spec fn returned_child<S:SignalIo>(prior:&S, io:&S, result:SignalRestoration<S::Error>) -> bool {
        let original = prior.child_observation().1;
        let final_action = io.child_observation().1;
        match result {
            SignalRestoration::Unchanged | SignalRestoration::Rollback { .. } => final_action == original,
            SignalRestoration::Attempted { .. } => {
                let saved = S::saved_child(original);
                &&& io.phase() matches Phase::RestoreAttempted(_,action,_,_) && action == saved
                &&& restore_action::<S>(S::default_disposition(),final_action,saved,result)
            },
        }
    }

    pub(super) open spec fn mask_boundary<S: SignalIo>(io: &S, saved: S::Mask) -> bool {
        let set = S::members(saved);
        let cut = S::mask_cut(io.observations().last());
        let result = match io.phase() {
            Phase::RestoreAttempted(mask, _, _, result) if mask == saved => Some(result),
            Phase::RollbackAttempted(mask, _, result) if mask == saved => Some(result),
            _ => None,
        };
        &&& result is Some
        &&& cut.1 == io.child_observation().0
        &&& match S::mask_effect(io.observations().last()) {
            None => result->Some_0 is Err && cut.1 == cut.0,
            Some(change) => result->Some_0 is Ok && change.after == set && cut.1.members() == set &&
                forall|signal: i32| #[trigger] newly_eligible(change).contains(signal) ==
                    (change.pending.contains(signal) && change.before.contains(signal) && !set.contains(signal)),
        }
    }
}

type SetupResult<M, A, E> = Result<(M, A), (E, SignalRestoration<E>)>;

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(io).phase() == Phase::Setup(*watched),
    ensures contiguous(old(io),final(io)),
        entry_mask(final(io),(final(io).observations().len()-old(io).observations().len()) as nat) == old(io).child_observation().0,
        match result {
        Ok((mask, child)) => extended(old(io),final(io),2) && final(io).phase() == Phase::Ready(mask, child)
            && final(io).child_observation().0.members() =~=
                old(io).child_observation().0.members().union(S::members(*watched))
            && child == S::saved_child(old(io).child_observation().1)
            && final(io).child_observation().1 == S::default_disposition()
            && final(io).child_observation().1.handler == 0
            && final(io).child_observation().1.flags & 3u64 == 0
            && saved_from(final(io),mask,*watched,2)
            && final(io).signal_schedule() == Some(S::schedule_cut(final(io).observations().last()).1)
            && ready_mask(final(io),final(io).observations().len() as int) == Some(final(io).child_observation().0.members()),
        Err((error, SignalRestoration::Unchanged)) => extended(old(io),final(io),1)
            && final(io).phase() == Phase::BlockFailed(error)
            && final(io).child_observation() == old(io).child_observation(),
        Err((error, SignalRestoration::Rollback { mask })) =>
            final(io).child_observation().1 == old(io).child_observation().1
            && extended(old(io),final(io),3) && (final(io).phase() matches Phase::RollbackAttempted(saved, original, rollback) &&
                original == error && rollback == mask && mask_boundary(final(io), saved)
                && saved_from(final(io),saved,*watched,3)
                && restored_from(final(io),S::mask_cut(final(io).observations()[(final(io).observations().len()-3) as int]).1.members())
                && phase_at(final(io),(final(io).observations().len() - 1) as int) == Phase::SetupFailed(saved,error)),
        _ => false,
    },
))]
pub(super) fn block<S: SignalIo>(
    io: &mut S,
    watched: &S::Mask,
) -> SetupResult<S::Mask, S::Child, S::Error> {
    let mask = match io.block(watched) {
        Ok(mask) => mask,
        Err(error) => return Err((error, SignalRestoration::Unchanged)),
    };
    proof_decl! { let ghost blocked = *io; }
    let installed = io.default_child();
    proof! {
        chain(old(io),&blocked,io,1,1);
        let end = io.observations().len() as int;
        assert(io.observations()[end-2] == blocked.observations().last());
        assert(pair::<S>(io.observations()[end-2],io.observations()[end-1],old(io).chronology(),io.chronology()));
    }
    match installed {
        Ok(child) => Ok((mask, child)),
        Err(error) => {
            proof_decl! { let ghost failed = *io; }
            let mask = io.restore_mask(&mask);
            proof! {
                chain(old(io),&failed,io,2,1);
                let end = io.observations().len() as int;
                assert(io.observations()[end-3] == blocked.observations().last());
                assert(io.observations()[end-2] == failed.observations().last());
            }
            Err((error, SignalRestoration::Rollback { mask }))
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(io).phase() == Phase::Ready(*mask, *child),
    ensures contiguous(old(io),final(io)),
        restored_from(final(io),old(io).child_observation().0.members()),
        old(io).signal_schedule() == Some(restore_schedule(final(io))),
        can_wait(old(io).child_observation()) ==> restoring(final(io)),
        restore_action::<S>(old(io).child_observation().1,final(io).child_observation().1,*child,result),
        mask_boundary(final(io), *mask), restoration(final(io).phase(), *mask, *child) == Some(result),
        extended(old(io),final(io),2),
        phase_at(final(io),old(io).observations().len() as int) == old(io).phase(),
))]
pub(super) fn restore<S: SignalIo>(
    io: &mut S,
    mask: &S::Mask,
    child: &S::Child,
) -> SignalRestoration<S::Error> {
    let disposition = io.restore_child(child);
    proof_decl! { let ghost restored = *io; }
    let mask = io.restore_mask(mask);
    proof! {
        chain(old(io),&restored,io,1,1);
        let action = restored.observations().len() - 1;
        assert(io.observations()[action as int] == restored.observations()[action as int]);
    }
    SignalRestoration::Attempted { disposition, mask }
}

// One suspension uses a single signal and its singleton mask throughout.
verus! {
    pub(super) enum StopPhase<Action, Error> {
        Ready,
        InstallFailed(Error),
        Installed(Action),
        Raised(Action, Result<(), Error>),
        Unblocked(Action, Result<(), Error>),
        Reblocked(Action, Result<(), Error>, Result<(), Error>),
        Restored(Result<(), Error>, Result<(), Error>, Result<(), Error>),
    }

    pub(super) open spec fn stop_mask<A,E>(
        phase: StopPhase<A,E>, signal: i32, before: Mask, after: Mask,
    ) -> bool {
        match phase {
            StopPhase::InstallFailed(_) => after == before,
            StopPhase::Restored(stopped, reblocked, _) =>
                after.members().contains(signal) ==
                    (reblocked is Ok || (stopped is Err && before.members().contains(signal))),
            _ => false,
        }
    }

    pub(super) open spec fn stop_action(event: Observation, signal: i32, save: bool) -> bool {
        event matches Observation::Action(call,_,_) && call.signal == signal && call.collect == save
    }

    pub(super) open spec fn stop_mask_call(prior: Seq<Observation>, log: Seq<Observation>, how: i32, signal: i32) -> bool {
        &&& log == prior.push(log.last())
        &&& log.last() matches Observation::Mask(call,_,_) && call.how == how
            && !call.copy_previous && call.bytes == 8 && call.input.members() == ISet::<i32>::empty().insert(signal)
    }

    // musl may request this additional unblock before a disposition
    // change. The disposition has its own result.
    pub(super) open spec fn private_unmask() -> Mask { Mask { word:0x300000000u64 } }

    pub(super) open spec fn stop_restore(prior: Seq<Observation>, log: Seq<Observation>, signal: i32) -> bool {
        let action = log.last();
        let unmask = log[prior.len() as int];
        &&& stop_action(action,signal,false)
        &&& (log == prior.push(action) || {
            &&& unmask matches Observation::Mask(call,_,_)
            &&& call.how == 1 && call.input == private_unmask()
            &&& log == prior.push(unmask).push(action)
        })
    }

    pub(super) open spec fn stop_tail<A>(installed: Seq<Observation>, queued: Seq<Observation>, eligible: Seq<Observation>,
        reblocked: Seq<Observation>, log: Seq<Observation>, signal: i32, phase: StopPhase<A,i32>) -> bool {
        let stopped = phase->Restored_0;
        &&& phase is Restored
        &&& ((crate::native_stop::stop_queue(installed,queued,signal,Ok(())) && stop_mask_call(queued,eligible,1,signal)
                && stopped == crate::native_stop::unit(eligible.last()->Mask_1))
            || (stopped is Err && crate::native_stop::stop_queue(installed,queued,signal,stopped) && eligible == queued))
        &&& stop_mask_call(eligible,reblocked,0,signal)
        &&& phase->Restored_1 == crate::native_stop::unit(reblocked.last()->Mask_1)
        &&& stop_restore(reblocked,log,signal)
        &&& phase->Restored_2 == crate::native_stop::unit(log.last()->Action_1)
    }

    pub(super) open spec fn stop_history<A>(prior: Seq<Observation>, log: Seq<Observation>, signal: i32,
        phase: StopPhase<A,i32>) -> bool {
        let first = log[prior.len() as int];
        let installed = prior.push(first);
        &&& wake::prefix(prior,log)
        &&& prior.len() < log.len()
        &&& stop_action(first,signal,true)
        &&& if first->Action_1 < 0 { log == installed && phase == StopPhase::InstallFailed((-first->Action_1) as i32) }
        else { exists|queued:Seq<Observation>,eligible:Seq<Observation>,reblocked:Seq<Observation>|
            #[trigger] stop_tail(installed,queued,eligible,reblocked,log,signal,phase) }
    }

    // Queueing a stop to this thread contributes no child poll,
    // synchronous signal receipt or forwarding attempt to the caller's log.
    pub(super) proof fn stop_events<A>(prior: Seq<Observation>, log: Seq<Observation>,
        signal: i32, phase: StopPhase<A,i32>)
        requires stop_history(prior,log,signal,phase),
        ensures forall|i:int| prior.len() <= i < log.len() ==>
            !(#[trigger] log[i] is Wait || log[i] is Receive || log[i] is Kill),
            forall|i:int| prior.len()<i<log.len() ==> (#[trigger] log[i] matches Observation::Action(c,_,_) ==> !c.collect),
            forall|i:int| prior.len() <= i < log.len() ==> (#[trigger] log[i] matches Observation::ReadErrno(e)
                ==> prior.len()<i && 0<e<=4095 && (log[i-1] matches Observation::StopSyscall(c) && c.raw == -e)),
    {}
}

#[cfg(verus_keep_ghost)]
use super::wake::{self, Observation, Schedule};

proof_trait! {
    trait StopIo {
        spec {
            spec fn phase(&self) -> StopPhase<Self::Action, i32>;
            spec fn schedule(&self) -> Schedule;
            spec fn chronology(&self) -> Seq<Observation>;
            spec fn owner(&self) -> (int,i32);
            spec fn connected(&self) -> bool;
            spec fn child_signal(&self) -> (bool,KernelAction);
            spec fn stop_signal(&self) -> i32;
            spec fn mask(&self) -> Mask;
        }

        type Action;

        fn install_default(&mut self) -> (result: Result<Self::Action, i32>) {
            requires old(self).connected(), old(self).phase() is Ready,
            ensures final(self).connected(), wake::undrained(old(self).schedule(),final(self).schedule()),
                final(self).owner() == old(self).owner(), final(self).child_signal() == old(self).child_signal(),
                wake::prefix(old(self).chronology(),final(self).chronology()),
                final(self).chronology() == old(self).chronology().push(final(self).chronology().last()),
                stop_action(final(self).chronology().last(),old(self).stop_signal(),true),
                result is Err <==> final(self).chronology().last()->Action_1 < 0,
                result matches Err(errno) ==> crate::native_stop::unit(final(self).chronology().last()->Action_1) == Err(errno),
                final(self).stop_signal() == old(self).stop_signal(),
                final(self).mask() == old(self).mask(),
                final(self).phase() == match result {
                Ok(saved) => StopPhase::Installed(saved),
                Err(error) => StopPhase::InstallFailed(error),
            },
        }

        fn raise(&mut self) -> (result: Result<(), i32>) {
            requires old(self).connected(), old(self).phase() is Installed,
            ensures final(self).connected(), wake::undrained(old(self).schedule(),final(self).schedule()),
                final(self).owner() == old(self).owner(), final(self).child_signal() == old(self).child_signal(),
                wake::prefix(old(self).chronology(),final(self).chronology()),
                crate::native_stop::stop_queue(old(self).chronology(),final(self).chronology(),old(self).stop_signal(),result),
                final(self).stop_signal() == old(self).stop_signal(),
                final(self).mask() == old(self).mask(),
                final(self).phase() == StopPhase::Raised(old(self).phase()->Installed_0, result),
        }

        fn unblock(&mut self) -> (result: Result<(), i32>) {
            requires old(self).connected(), old(self).phase() matches StopPhase::Raised(_, Ok(())),
            ensures final(self).connected(), wake::undrained(old(self).schedule(),final(self).schedule()),
                final(self).owner() == old(self).owner(), final(self).child_signal() == old(self).child_signal(),
                wake::prefix(old(self).chronology(),final(self).chronology()),
                stop_mask_call(old(self).chronology(),final(self).chronology(),1,old(self).stop_signal()),
                result == crate::native_stop::unit(final(self).chronology().last()->Mask_1),
                final(self).stop_signal() == old(self).stop_signal(),
                result is Ok ==> final(self).mask().members() =~=
                    old(self).mask().members().remove(old(self).stop_signal()),
                result is Err ==> final(self).mask() == old(self).mask(),
                final(self).phase() == StopPhase::Unblocked(old(self).phase()->Raised_0, result),
        }

        fn reblock(&mut self) -> (result: Result<(), i32>) {
            requires old(self).connected(), old(self).phase() matches StopPhase::Raised(_, Err(_)) || old(self).phase() is Unblocked,
            ensures final(self).connected(), wake::undrained(old(self).schedule(),final(self).schedule()),
                final(self).owner() == old(self).owner(), final(self).child_signal() == old(self).child_signal(),
                wake::prefix(old(self).chronology(),final(self).chronology()),
                stop_mask_call(old(self).chronology(),final(self).chronology(),0,old(self).stop_signal()),
                result == crate::native_stop::unit(final(self).chronology().last()->Mask_1),
                final(self).stop_signal() == old(self).stop_signal(),
                result is Ok ==> final(self).mask().members() =~=
                    old(self).mask().members().insert(old(self).stop_signal()),
                result is Err ==> final(self).mask() == old(self).mask(),
                match old(self).phase() {
                StopPhase::Raised(saved, stopped) | StopPhase::Unblocked(saved, stopped) =>
                    final(self).phase() == StopPhase::Reblocked(saved, stopped, result),
                _ => false,
            },
        }

        fn restore(&mut self, action: &Self::Action) -> (result: Result<(), i32>) {
            requires old(self).connected(), old(self).phase() matches StopPhase::Reblocked(saved, _, _) && saved == *action,
            ensures final(self).connected(), wake::undrained(old(self).schedule(),final(self).schedule()),
                final(self).owner() == old(self).owner(), final(self).child_signal() == old(self).child_signal(),
                wake::prefix(old(self).chronology(),final(self).chronology()),
                stop_restore(old(self).chronology(),final(self).chronology(),old(self).stop_signal()),
                result == crate::native_stop::unit(final(self).chronology().last()->Action_1),
                final(self).stop_signal() == old(self).stop_signal(),
                final(self).mask().members().contains(final(self).stop_signal()) ==
                    old(self).mask().members().contains(old(self).stop_signal()),
                final(self).phase() == StopPhase::Restored(old(self).phase()->Reblocked_1,
                old(self).phase()->Reblocked_2, result),
        }
    }
}

verus! {
    proof fn stop_prefix<S: StopIo>(a: &S, b: &S, c: &S)
        requires wake::undrained(a.schedule(),b.schedule()),wake::undrained(b.schedule(),c.schedule()),
            wake::prefix(a.chronology(),b.chronology()),wake::prefix(b.chronology(),c.chronology()),
        ensures wake::undrained(a.schedule(),c.schedule()),wake::prefix(a.chronology(),c.chronology()),
    {
        wake::undrained_chain(a.schedule(),b.schedule(),c.schedule());
        wake::prefix_transitive(a.chronology(),b.chronology(),c.chronology());
    }
}

pub(super) enum StopFailure<E> {
    Operation(E),
    Disposition { earlier: Option<E>, restore: E },
}

verus! {
    pub(super) open spec fn stop_outcome(driver: Result<(), StopFailure<i32>>) -> Result<(), i32> {
        match driver {
            Ok(()) => Ok(()),
            Err(StopFailure::Operation(error)) => Err(error),
            Err(StopFailure::Disposition { earlier, restore }) =>
                Err(match earlier { Some(error) => error, None => restore }),
        }
    }

    pub(super) open spec fn stop_unrestored(
        driver: Result<(), StopFailure<i32>>, signal: i32,
    ) -> Option<UnrestoredStop<i32>> {
        match driver {
            Err(StopFailure::Disposition { restore, .. }) => Some(UnrestoredStop { signal, error: restore }),
            _ => None,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (stop_outcome(driver), stop_unrestored(driver,signal)),
))]
pub(super) fn report_stop(
    driver: Result<(), StopFailure<i32>>,
    signal: i32,
) -> (Result<(), i32>, Option<UnrestoredStop<i32>>) {
    match driver {
        Ok(()) => (Ok(()), None),
        Err(StopFailure::Operation(error)) => (Err(error), None),
        Err(StopFailure::Disposition { earlier, restore }) => (
            Err(earlier.unwrap_or(restore)),
            Some(UnrestoredStop {
                signal,
                error: restore,
            }),
        ),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(stop_report), open))]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == stop_report(operation, restored),
        result is Ok <==> operation is Ok && restored is Ok,
        restored matches Err(error) ==> result matches Err(StopFailure::Disposition { earlier, restore })
            && restore == error && earlier == match operation { Err(e) => Some(e), _ => None },
))]
pub(super) fn stop_result<E>(
    operation: Result<(), E>,
    restored: Result<(), E>,
) -> Result<(), StopFailure<E>> {
    match (operation, restored) {
        (Err(earlier), Err(restore)) => Err(StopFailure::Disposition {
            earlier: Some(earlier),
            restore,
        }),
        (Ok(()), Err(restore)) => Err(StopFailure::Disposition {
            earlier: None,
            restore,
        }),
        (Err(error), Ok(())) => Err(StopFailure::Operation(error)),
        (Ok(()), Ok(())) => Ok(()),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(io).connected(), old(io).phase() is Ready,
    ensures final(io).connected(), wake::undrained(old(io).schedule(),final(io).schedule()),
        final(io).owner() == old(io).owner(), final(io).child_signal() == old(io).child_signal(),
        stop_history(old(io).chronology(),final(io).chronology(),old(io).stop_signal(),final(io).phase()),
        final(io).stop_signal() == old(io).stop_signal(),
        stop_mask(final(io).phase(), old(io).stop_signal(), old(io).mask(), final(io).mask()),
        match final(io).phase() {
        StopPhase::InstallFailed(e) => result == Err(StopFailure::Operation(e)),
        StopPhase::Restored(stopped, blocked, restored) => {
            let operation = match stopped { Ok(()) => blocked, Err(e) => Err(e) };
            result == stop_report(operation, restored)
        },
        _ => false,
    },
))]
pub(super) fn suspend<S: StopIo>(io: &mut S) -> Result<(), StopFailure<i32>> {
    let saved = match io.install_default() {
        Ok(saved) => saved,
        Err(e) => return Err(StopFailure::Operation(e)),
    };
    proof_decl! { let ghost installed = *io; }
    let raised = io.raise();
    proof_decl! { let ghost queued = *io; }
    let stopped = match raised {
        Ok(()) => {
            let result = io.unblock();
            proof! { stop_prefix(&installed,&queued,io); }
            result
        }
        Err(error) => Err(error),
    };
    proof_decl! { let ghost before_reblock = *io; }
    let operation = stopped.and(io.reblock());
    proof! { stop_prefix(&installed,&before_reblock,io); }
    proof_decl! { let ghost before_restore = *io; }
    let restored = io.restore(&saved);
    proof! {
        stop_prefix(&installed,&before_restore,io);
        stop_prefix(old(io),&installed,io);
        let first = old(io).chronology().len() as int;
        assert(io.chronology()[first] == installed.chronology()[first]);
        assert(stop_tail(installed.chronology(),queued.chronology(),before_reblock.chronology(),
            before_restore.chronology(),io.chronology(),old(io).stop_signal(),io.phase()));
    }
    stop_result(operation, restored)
}
