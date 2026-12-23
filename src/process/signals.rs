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
#[cfg_attr(kani, derive(PartialEq, Eq, kani::Arbitrary))]
pub struct UnrestoredStop<E> {
    /// Signal whose temporary disposition may remain installed.
    pub signal: i32,
    /// Error from reinstalling the saved disposition.
    pub error: E,
}

/// Operations attempted to put the supervisor's signal state back as it was.
#[derive(Debug)]
#[cfg_attr(kani, derive(PartialEq, Eq, kani::Arbitrary))]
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

}

#[cfg(verus_keep_ghost)]
use crate::native_signals::LinuxSignalIo as native;
#[cfg(verus_keep_ghost)]
use crate::{
    native_signals::{Action, LinuxSignalIo, status},
    native_wait::Error,
    raw_sigaction::Kernel as SignalKernel,
};
#[cfg(not(verus_keep_ghost))]
use {
    super::linux as native,
    libc::{sigaction as Action, sigset_t as Mask},
    std::io::Error,
};

verus! {
    pub(super) open spec fn restore_schedule<S:SignalKernel,const MUSL:bool>(io:&LinuxSignalIo<S,MUSL>) -> Schedule {
        io.reinstall@.0.schedule()
    }

    pub(super) open spec fn restore_start<S:SignalKernel,const MUSL:bool>(io:&LinuxSignalIo<S,MUSL>) -> int {
        io.reinstall@.0.chronology().len() as int
    }

    pub(super) open spec fn restoring<S:SignalKernel,const MUSL:bool>(io:&LinuxSignalIo<S,MUSL>) -> bool {
        let log = io.chronology();
        log.len() >= 2 && wake::at_action(restore_schedule(io),log[log.len()-2])
    }

    pub(super) open spec fn saved_pair<S:SignalKernel,const MUSL:bool>(io:&LinuxSignalIo<S,MUSL>, mask:Mask, action:Action) -> bool {
        let entry = io.block@.0;
        &&& LinuxSignalIo::<S,MUSL>::blocked(entry,io.install@.0,io.block@.1,Ok(mask))
        &&& io.defaulted(Ok(action))
    }

    #[verifier::opaque]
    pub(super) open spec fn restoration<S:SignalKernel,const MUSL:bool>(io:&LinuxSignalIo<S,MUSL>, mask:Mask, action:Action) -> Option<SignalRestoration<Error>> {
        let disposition = status(io.reset@.0.chronology().last()->Action_1);
        let result = status(io.chronology().last()->Mask_1);
        if io.reinstall@.1 == action && io.reset@.1 == mask
            && io.reinstalled(io.reset@.0,disposition) && io.unmasked(result) {
            Some(SignalRestoration::Attempted { disposition, mask:result })
        } else { None }
    }

    // Only the disposition call can replace SIGCHLD. The later mask result
    // cannot undo its effect. Libc may normalize both the saved and installed forms.
    pub(super) open spec fn returned_child<S:SignalKernel,const MUSL:bool>(prior:&LinuxSignalIo<S,MUSL>, io:&LinuxSignalIo<S,MUSL>, result:SignalRestoration<Error>) -> bool {
        let original = prior.child_observation().1;
        let final_action = io.child_observation().1;
        match result {
            SignalRestoration::Unchanged | SignalRestoration::Rollback { .. } => final_action == original,
            SignalRestoration::Attempted { disposition, .. } => {
                let saved = LinuxSignalIo::<S,MUSL>::saved_child(original);
                &&& io.reinstall@.1 == saved
                &&& final_action == if disposition is Ok { LinuxSignalIo::<S,MUSL>::installed_child(saved) }
                    else { LinuxSignalIo::<S,MUSL>::default_disposition() }
            },
        }
    }

    pub(super) open spec fn mask_boundary<S:SignalKernel,const MUSL:bool>(io:&LinuxSignalIo<S,MUSL>) -> bool {
        let set = LinuxSignalIo::<S,MUSL>::members(io.reset@.1);
        let step = io.chronology().last();
        let change = MaskChange {
            pending:step->Mask_2.signals,before:io.reset@.0.blocked().members(),after:io.child_observation().0.members(),
        };
        step matches Observation::Mask(_,0,_) ==> change.after == set &&
            forall|signal: i32| #[trigger] newly_eligible(change).contains(signal) ==
                (change.pending.contains(signal) && change.before.contains(signal) && !set.contains(signal))
    }
}

type SetupResult = Result<(Mask, Action), (Error, SignalRestoration<Error>)>;

verus! {
    pub(super) open spec fn prepared<S:SignalKernel,const MUSL:bool>(before:&LinuxSignalIo<S,MUSL>,after:&LinuxSignalIo<S,MUSL>,watched:Mask,mask:Mask,child:Action)->bool {
        &&& after.block@ == (before.current(),watched)
        &&& saved_pair(after,mask,child)
        &&& after.ready() == after.current() && after.native is Some
    }

    pub(super) open spec fn setup_failed<S:SignalKernel,const MUSL:bool>(
        before:&LinuxSignalIo<S,MUSL>, after:&LinuxSignalIo<S,MUSL>, watched:Mask, error:Error, r:SignalRestoration<Error>,
    ) -> bool {
        &&& after.block@ == (before.current(),watched)
        &&& match r {
            SignalRestoration::Unchanged => LinuxSignalIo::<S,MUSL>::blocked(before.current(),after.current(),watched,Err(error)),
            SignalRestoration::Rollback { mask } => {
                &&& LinuxSignalIo::<S,MUSL>::blocked(before.current(),after.install@.0,watched,Ok(after.reset@.1))
                &&& after.defaulted(Err(error)) && after.reset@.0 == after.ready()
                &&& after.unmasked(mask) && mask_boundary(after)
            },
            _ => false,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(io).native is Some,
    ensures final(io).native is Some,
        match result {
            Ok((mask, child)) => prepared(old(io),final(io),*watched,mask,child),
            Err((error, r)) => setup_failed(old(io),final(io),*watched,error,r),
        },
))]
pub(super) fn block<
    #[cfg(verus_keep_ghost)] S: SignalKernel,
    #[cfg(verus_keep_ghost)] const MUSL: bool,
>(
    #[cfg(verus_keep_ghost)] io: &mut LinuxSignalIo<S, MUSL>,
    watched: &Mask,
) -> SetupResult {
    let mask = match with_actor!(io, native::block(watched)) {
        Ok(mask) => mask,
        Err(error) => return Err((error, SignalRestoration::Unchanged)),
    };
    match with_actor!(io, native::default_child()) {
        Ok(child) => Ok((mask, child)),
        Err(error) => {
            let mask = with_actor!(io, native::restore_mask(&mask));
            Err((error, SignalRestoration::Rollback { mask }))
        }
    }
}

verus! {
    pub(super) open spec fn restored<S:SignalKernel,const MUSL:bool>(
        before:&LinuxSignalIo<S,MUSL>, after:&LinuxSignalIo<S,MUSL>, mask:Mask, child:Action, report:SignalRestoration<Error>,
    ) -> bool {
        &&& before.same_setup(after) && after.reinstall@.0 == before.current()
        &&& can_wait(before.child_observation()) ==> restoring(after)
        &&& restoration(after,mask,child) == Some(report) && mask_boundary(after)
        &&& after.native is Some
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(io).native is Some,
    ensures restored(old(io),final(io),*mask,*child,result),
        result.first() matches Err(e) ==> e is Os,
))]
pub(super) fn restore<
    #[cfg(verus_keep_ghost)] S: SignalKernel,
    #[cfg(verus_keep_ghost)] const MUSL: bool,
>(
    #[cfg(verus_keep_ghost)] io: &mut LinuxSignalIo<S, MUSL>,
    mask: &Mask,
    child: &Action,
) -> SignalRestoration<Error> {
    proof! { reveal(restoration); reveal(LinuxSignalIo::reinstalled); }
    let disposition = with_actor!(io, native::restore_child(child));
    let mask = with_actor!(io, native::restore_mask(mask));
    SignalRestoration::Attempted { disposition, mask }
}

// One suspension uses a single signal and its singleton mask throughout.
verus! {
    pub(super) enum StopReport {
        InstallFailed(i32),
        Restored(Result<(),i32>,Result<(),i32>,Result<(),i32>),
    }

    pub(super) open spec fn stop_mask(
        phase: StopReport, signal: i32, before: Mask, after: Mask,
    ) -> bool {
        match phase {
            StopReport::InstallFailed(_) => after == before,
            StopReport::Restored(stopped, reblocked, _) =>
                after.members().contains(signal) ==
                    (reblocked is Ok || (stopped is Err && before.members().contains(signal))),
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

    pub(super) open spec fn stop_tail(installed: Seq<Observation>, queued: Seq<Observation>, eligible: Seq<Observation>,
        reblocked: Seq<Observation>, log: Seq<Observation>, signal: i32, phase: StopReport) -> bool {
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

    pub(super) open spec fn stop_history(prior: Seq<Observation>, log: Seq<Observation>, signal: i32,
        phase: StopReport) -> bool {
        let first = log[prior.len() as int];
        let installed = prior.push(first);
        &&& wake::prefix(prior,log)
        &&& prior.len() < log.len()
        &&& stop_action(first,signal,true)
        &&& if first->Action_1 < 0 { log == installed && phase == StopReport::InstallFailed((-first->Action_1) as i32) }
        else { exists|queued:Seq<Observation>,eligible:Seq<Observation>,reblocked:Seq<Observation>|
            #[trigger] stop_tail(installed,queued,eligible,reblocked,log,signal,phase) }
    }

    // Queueing a stop to this thread contributes no child poll,
    // synchronous signal receipt or forwarding attempt to the caller's log.
    pub(super) proof fn stop_events(prior: Seq<Observation>, log: Seq<Observation>,
        signal: i32, phase: StopReport)
        requires stop_history(prior,log,signal,phase),
        ensures forall|i:int| prior.len() <= i < log.len() ==> match #[trigger] log[i] {
            Observation::StopSyscall(_) | Observation::Mask(..) => true,
            Observation::Action(c,_,_) => c.signal == signal && c.collect == (i == prior.len()),
            Observation::ReadErrno(e) => prior.len() < i && 0 < e <= 4095
                && (log[i-1] matches Observation::StopSyscall(c) && c.raw == -e),
            _ => false,
        },
    {}
}

#[cfg(not(verus_keep_ghost))]
use super::linux::{self as calls, singleton};
#[cfg(verus_keep_ghost)]
use super::wake::{self, Observation, Schedule, Scheduled, Timeline};
#[cfg(verus_keep_ghost)]
use crate::native_stop::{self, Kernel as calls, singleton};

verus! {
    proof fn stop_prefix<K:calls>(a:&K,b:&K,c:&K)
        requires wake::undisturbed(a,b),wake::undisturbed(b,c),
            wake::prefix(a.chronology(),b.chronology()),wake::prefix(b.chronology(),c.chronology()),
        ensures wake::undisturbed(a,c),wake::prefix(a.chronology(),c.chronology()),
    {}
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == native_stop::first(native_stop::first(stopped,blocked),restored),
))]
fn stop_result(
    stopped: Result<(), i32>,
    blocked: Result<(), i32>,
    restored: Result<(), i32>,
) -> Result<(), i32> {
    stopped.and(blocked).and(restored)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires native_stop::catchable_stop(signal), wake::guarded(old(io)),
    ensures wake::undisturbed(old(io),final(io)),
        exists|report| #[trigger] stop_history(old(io).chronology(),final(io).chronology(),signal,report)
            && stop_mask(report,signal,old(io).blocked(),final(io).blocked())
            && native_stop::reports(report,signal,*old(unrestored),*final(unrestored),result),
        forall|i:int| old(io).chronology().len() <= i < final(io).chronology().len() ==>
            !(#[trigger] final(io).chronology()[i] is Wait),
        *old(unrestored) is None ==> (*final(unrestored) matches Some(stop) ==> result is Err && stop.signal==signal),
))]
pub(super) fn suspend<#[cfg(verus_keep_ghost)] K: calls>(
    #[cfg(verus_keep_ghost)] io: &mut K,
    signal: i32,
    unrestored: &mut Option<UnrestoredStop<i32>>,
) -> Result<(), i32> {
    let only = singleton(signal);
    let installation = with_actor!(io, calls::save_and_default(signal));
    proof! {
        wake::prefix_push(old(io).chronology(),io.chronology().last());
        if let Err(e)=installation {
            assert(stop_history(old(io).chronology(),io.chronology(),signal,StopReport::InstallFailed(e)));
        }
    }
    let saved = installation?;
    proof_decl! { let ghost installed = *io; }
    let raised = with_actor!(io, calls::queue_stop_on_thread(signal));
    proof_decl! { let ghost queued = *io; }
    let stopped = match raised {
        Ok(()) => with_actor!(io, calls::set_stop_mask(&only, false)),
        Err(e) => Err(e),
    };
    proof! { stop_prefix(&installed,&queued,io); }
    proof_decl! { let ghost eligible = *io; }
    let blocked = with_actor!(io, calls::set_stop_mask(&only, true));
    proof! { stop_prefix(&installed,&eligible,io); }
    proof_decl! { let ghost reblocked = *io; }
    let restored = with_actor!(io, calls::restore_stop_action(signal, &saved));
    proof! {
        stop_prefix(&installed,&reblocked,io);
        stop_prefix(old(io),&installed,io);
        let first = old(io).chronology().len() as int;
        let report=StopReport::Restored(stopped,blocked,restored);
        assert(io.chronology()[first] == installed.chronology()[first]);
        assert(stop_tail(installed.chronology(),queued.chronology(),eligible.chronology(),
            reblocked.chronology(),io.chronology(),signal,report));
        assert(stop_history(old(io).chronology(),io.chronology(),signal,report));
        stop_events(old(io).chronology(),io.chronology(),signal,report);
    }
    if let Err(error) = restored {
        *unrestored = Some(UnrestoredStop { signal, error });
    }
    stop_result(stopped, blocked, restored)
}
