//! Supervise a child using the observations and effects supplied by the OS.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use super::child::{self, Child, WaitError, WaitStatus};
use super::reap;
#[cfg(verus_keep_ghost)]
use super::reap::ChildCleanup;
#[cfg(verus_keep_ghost)]
use super::signals::UnrestoredStop;
use super::wake::Notice;
#[cfg(verus_keep_ghost)]
use super::wake::{self, Observation};
#[cfg(verus_keep_ghost)]
use crate::{job, primary, routing};

pub(super) enum SignalKind {
    Stop(i32),
    Continue,
    InterruptOrQuit,
    Other,
}

pub(super) struct Delivery<Signal> {
    pub(super) signal: Signal,
    pub(super) kind: SignalKind,
    pub(super) from_kernel: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S> Delivery<S> {
    /// Linux sends terminal key signals and background-I/O stops to the job
    /// group. A tty hangup can send HUP and CONT to the session leader alone.
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(tty_group_signal), open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.tty_group_signal(),))]
    pub(super) fn kernel_tty_group_signal(&self) -> bool {
        self.from_kernel && matches!(self.kind, SignalKind::Stop(_) | SignalKind::InterruptOrQuit)
    }
}

/// The same Linux ABI numbers drive the blocked set and the receive policy.
pub(super) struct WatchedSignals {
    pub(super) child: i32,
    pub(super) cont: i32,
    pub(super) stop: [i32; 3],
    pub(super) interrupt_quit: [i32; 2],
    pub(super) ordinary: [i32; 4],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl WatchedSignals {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r@ == self.ordinary@ + self.interrupt_quit@ + self.stop@ + seq![self.cont, self.child],
    ))]
    pub(super) fn members(&self) -> [i32; 11] {
        let [hup, term, usr1, usr2] = self.ordinary;
        let [interrupt, quit] = self.interrupt_quit;
        let [tstp, ttin, ttou] = self.stop;
        [
            hup, term, usr1, usr2, interrupt, quit, tstp, ttin, ttou, self.cont, self.child,
        ]
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(classified), open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == self.classified(raw, signal, from_kernel),
    ))]
    pub(super) fn classify<S>(
        &self,
        raw: i32,
        signal: S,
        from_kernel: bool,
    ) -> Notice<Delivery<S>> {
        if raw == self.child {
            Notice::ChildChanged
        } else {
            let kind = if self.stop.contains(&raw) {
                Some(SignalKind::Stop(raw))
            } else if raw == self.cont {
                Some(SignalKind::Continue)
            } else if self.interrupt_quit.contains(&raw) {
                Some(SignalKind::InterruptOrQuit)
            } else if self.ordinary.contains(&raw) {
                Some(SignalKind::Other)
            } else {
                None
            };
            match kind {
                Some(kind) => Notice::Signal(Delivery {
                    signal,
                    kind,
                    from_kernel,
                }),
                None => Notice::Retry,
            }
        }
    }
}

/// Address the session's child or the group established at spawn.
#[derive(Clone, Copy)]
pub(super) enum Target {
    Process,
    Group,
}

verus! {
    pub(super) enum Phase<E> {
        Initial,
        Polled,
        Forwarded,
        Failed(E),
        Reaped(WaitStatus),
        Terminate(E),
        FinalWait(E),
        Cleaned(E, ChildCleanup<E>),
    }

    impl<E> Phase<E> {
        pub(super) open spec fn supervising(self) -> bool {
            self is Initial || self is Polled || self is Forwarded
        }

        pub(super) open spec fn outcome(self, result: Result<WaitStatus,E>) -> bool {
            match result { Ok(status) => self == Self::Reaped(status), Err(error) => self == Self::Failed(error) }
        }
    }

    // A peer owns an open description at a slot. The descriptor table owns its flags.
    pub(super) type Peer = Option<(i32, int)>;

    pub(super) struct Admission {
        // The owned handle's identity survives a consuming wait and PID reuse.
        pub handle: int,
        // Index immediately after signal setup, before this child is polled.
        pub first: nat,
        pub start: wake::Schedule,
        pub pid: i32,
        pub group: super::group::Group,
        pub target: crate::native_fcntl::Target,
        pub peers: (Peer, Peer),
        // This parent disposition is stable through wait, forwarding, stop and cleanup.
        pub sigchld: super::signals::KernelAction,
    }

    impl Admission {
        pub(super) open spec fn pipes(&self) -> (bool,bool) {
            (self.peers.0 is Some, self.peers.1 is Some)
        }
    }

    pub(super) struct Observations<S, E> {
        pub admission: Admission,
        pub phase: Phase<E>,
        // Whether a nonterminal poll followed this receipt.
        pub pending: Option<(Delivery<S>, bool)>,
        pub job: JobControl,
        pub suspended: Option<i32>,
        pub unrestored_stop: Option<super::signals::UnrestoredStop<E>>,
    }

    impl<S,E> Observations<S,E> {
        pub(super) open spec fn permits_cleanup(self, primary: E) -> bool {
            (self.phase is Initial && self.admission.pipes() != (false,false)) || self.phase == Phase::Failed(primary)
        }
    }

    pub(super) open spec fn from_os<T,E: WaitError>(result: Result<T,i32>) -> Result<T,E> {
        match result { Ok(value) => Ok(value), Err(errno) => Err(E::os(errno)) }
    }

    pub(super) open spec fn stop_error<E: WaitError>(stop: Option<UnrestoredStop<i32>>) -> Option<UnrestoredStop<E>> {
        match stop {
            Some(stop) => Some(UnrestoredStop { signal: stop.signal, error: E::os(stop.error) }),
            None => None,
        }
    }

    pub(super) open spec fn observed_wait<E: WaitError>(admission: Admission, log: Seq<Observation>,
        flags: u32, result: Result<Child,E>,
    ) -> bool {
        &&& log.len() > 0
        &&& log.last() matches Observation::Wait(attempt)
            && attempt.owner == (admission.handle,admission.pid) && attempt.flags == flags
            && child::interpreted(admission.pid,from_os(crate::native_wait::receipt(attempt))) == result
            && (result matches Ok(Child::Exited(status)) ==>
                crate::native_wait::consumed(attempt,(admission.handle,admission.pid),flags,status))
    }

    pub(super) open spec fn observed_suspend<E: WaitError>(
        admission: Admission, prior: Seq<Observation>, log: Seq<Observation>,
        signal: i32, result: Result<(),E>, stop: Option<UnrestoredStop<E>>,
    ) -> bool {
        &&& owned_poll(prior,prior.len()-1,admission)
        &&& witnessed_suspension(prior,admission,signal)
        &&& exists|phase: super::signals::StopPhase<crate::native_stop::Action,i32>, raw: Result<(),i32>,
            restore: Option<UnrestoredStop<i32>>| {
            &&& super::signals::stop_history(prior,log,signal,phase)
            &&& #[trigger] crate::native_stop::reports(phase,signal,None,restore,raw)
            &&& result == from_os(raw) && stop == stop_error(restore)
        }
    }

    // All other entries in the supervision prefix belong to a complete
    // suspension, including any intermediate mask or action changes.
    pub(super) open spec fn ordinary(event: Observation) -> bool {
        event is Wait || event is Kill || event is Receive || event is ReadErrno
    }

    pub(super) open spec fn outside_stop(prior: Seq<Observation>, log: Seq<Observation>) -> bool {
        forall|i:int| prior.len() <= i < log.len() ==> ordinary(#[trigger] log[i])
    }

    pub(super) open spec fn returned_at<E: WaitError>(a: Admission, log: Seq<Observation>, i:int,
        before: Seq<Observation>, after: Seq<Observation>, signal:i32,
    ) -> bool {
        &&& before.len() <= i < after.len() < log.len()
        &&& wake::prefix(after,log) && log[after.len() as int] is Receive
        &&& observed_suspend::<E>(a,before,after,signal,Ok(()),None)
    }

    #[verifier::opaque]
    pub(super) open spec fn returned_stops<E: WaitError>(a: Admission, log: Seq<Observation>) -> bool {
        forall|i:int| a.first <= i < log.len() && !ordinary(#[trigger] log[i]) ==>
            exists|before:Seq<Observation>,after:Seq<Observation>,signal:i32|
                #[trigger] returned_at::<E>(a,log,i,before,after,signal)
    }

    proof fn extend_stops<E: WaitError>(a: Admission, prior: Seq<Observation>, stopped: Seq<Observation>,
        log: Seq<Observation>, request: Option<i32>,
    )
        requires returned_stops::<E>(a,prior), wake::prefix(prior,stopped), wake::prefix(stopped,log),
            outside_stop(stopped,log),
            match request {
                None => stopped == prior,
                Some(signal) => observed_suspend::<E>(a,prior,stopped,signal,Ok(()),None)
                    && stopped.len() < log.len() && log[stopped.len() as int] is Receive,
            },
        ensures returned_stops::<E>(a,log),
    {
        reveal(returned_stops);
        wake::prefix_transitive(prior,stopped,log);
        assert forall|i:int| a.first <= i < log.len() && !ordinary(#[trigger] log[i]) implies
            exists|before:Seq<Observation>,after:Seq<Observation>,signal:i32|
                #[trigger] returned_at::<E>(a,log,i,before,after,signal) by {
            if i < prior.len() {
                assert(prior[i] == log[i]);
                let (p,q,s) = choose|p:Seq<Observation>,q:Seq<Observation>,s:i32|
                    #[trigger] returned_at::<E>(a,prior,i,p,q,s);
                wake::prefix_transitive(q,prior,log);
                assert(log[q.len() as int] == prior[q.len() as int]);
                assert(returned_at::<E>(a,log,i,p,q,s));
            } else {
                assert(returned_at::<E>(a,log,i,prior,stopped,request->Some_0));
            }
        }
    }

    pub(super) open spec fn received<E: WaitError>(log: Seq<Observation>,
        result: Result<Notice<Delivery<i32>>,E>,
    ) -> bool {
        let calls = crate::native_delivery::signal_calls(log);
        &&& calls.len() > 0
        &&& calls.last() matches Observation::Receive(attempt)
            && from_os(crate::native_delivery::notice(attempt)) == result
            && crate::native_delivery::trailing_errno(log)
    }

    // The fatal operation is the last one before cleanup starts.
    pub(super) open spec fn primary<E: WaitError>(admission: Admission, log: Seq<Observation>,
        error: E, stop: Option<UnrestoredStop<E>>,
    ) -> bool {
        ||| stop is None && returned_stops::<E>(admission,log)
            && observed_wait(admission,log,crate::native_wait::FLAGS,Err(error))
        ||| {
            &&& exists|at:int| #[trigger] owned_poll(log,at,admission)
            &&& ((stop is None && returned_stops::<E>(admission,log) && received(log,Err(error)))
                || (exists|prior: Seq<Observation>, signal: i32| returned_stops::<E>(admission,prior)
                    && #[trigger] observed_suspend(admission,prior,log,signal,Err(error),stop)))
        }
    }

    #[verifier::opaque]
    pub(super) open spec fn failure<E: WaitError>(admission: Admission, error: E, report: ChildCleanup<E>,
        log: Seq<Observation>, stop: Option<UnrestoredStop<E>>,
    ) -> bool {
        exists|cut: Seq<Observation>| #[trigger] reap::cleanup(admission,cut,log,error,report)
            && primary::failed(admission,cut,error,stop)
    }

    pub(super) open spec fn accounted<E: WaitError>(admission: Admission, completed: reap::Completed<E>,
        log: Seq<Observation>, end: wake::Schedule, stop: Option<UnrestoredStop<E>>,
    ) -> bool {
        &&& crate::native_wait::timed(admission.first,log,admission.start,end)
        &&& match completed {
            Ok(status) => observed_wait::<E>(admission,log,crate::native_wait::FLAGS,Ok(Child::Exited(status)))
                && crate::native_wait::reaped_at(log,end,status) && returned_stops::<E>(admission,log)
                && primary::history(admission,log),
            Err((error,report)) => failure(admission,error,report,log,stop)
                && reap::reported_wait(log,end,report),
        }
    }

    pub(super) open spec fn owned_poll(log: Seq<wake::Observation>, at: int, owner: Admission) -> bool {
        &&& owner.first <= at < log.len()
        &&& log[at] matches wake::Observation::Wait(wait)
            && wait.owner == (owner.handle,owner.pid) && wait.flags == crate::native_wait::FLAGS
            && (wait.raw == 0 || (wait.raw == owner.pid && (wait.status matches Some(word)
                && (child::decoded(word) matches Some(state) && !(state is Exited)))))
    }

    pub(super) enum Slot { Stop, Request }

    // A continued wait forgets both observations. A receipt of SIGCONT
    // forgets the request but the child may still be stopped at the repoll.
    pub(super) open spec fn replaces(event: Observation, slot: Slot) -> bool {
        match event {
            Observation::Wait(w) => w.flags == crate::native_wait::FLAGS && w.raw > 0 && (w.status matches Some(word)
                && (child::decoded(word) matches Some(status)
                    && (status is Continued || (slot is Stop && status is Stopped)))),
            Observation::Action(call,_,_) => slot is Request && call.collect,
            Observation::Receive(r) => slot is Request && match crate::native_delivery::kind(r.raw as i32) {
                SignalKind::Continue | SignalKind::Stop(_) => true, _ => false,
            },
            _ => false,
        }
    }

    pub(super) open spec fn current(log: Seq<Observation>, at: int, slot: Slot) -> bool {
        forall|i:int| at < i < log.len() ==> !replaces(#[trigger] log[i],slot)
    }

    proof fn retain_current(before: Seq<Observation>, after: Seq<Observation>, at: int, slot: Slot)
        requires wake::prefix(before,after), 0 <= at < before.len(), current(before,at,slot),
            current(after,before.len()-1,slot),
        ensures current(after,at,slot),
    {
        assert forall|i:int| at < i < after.len() implies !replaces(#[trigger] after[i],slot) by {
            if i < before.len() { assert(before[i] == after[i]); }
        }
    }

    pub(super) open spec fn observed_stop(log: Seq<wake::Observation>, at: int, owner: Admission, signal: i32) -> bool {
        &&& owned_poll(log,at,owner) && current(log,at,Slot::Stop)
        &&& log[at] matches wake::Observation::Wait(wait)
            && wait.raw == owner.pid && (wait.status matches Some(word)
                && child::decoded(word) == Some(Child::Stopped(signal)))
    }

    pub(super) open spec fn stop_request(log: Seq<wake::Observation>, after: int, at: int, signal: i32) -> bool {
        &&& 0 <= after < at < log.len() && current(log,at,Slot::Request)
        &&& log[at] matches wake::Observation::Receive(receipt)
            && receipt.raw == signal && receipt.code is Some
            && (crate::native_delivery::notice(receipt) matches Ok(Notice::Signal(delivery))
                && delivery.kind == SignalKind::Stop(signal))
    }

    pub(super) open spec fn stopped(log: Seq<Observation>, owner: Admission, signal: i32) -> bool {
        exists|at:int| #[trigger] observed_stop(log,at,owner,signal)
    }

    pub(super) open spec fn requested(log: Seq<Observation>, owner: Admission, signal: i32) -> bool {
        exists|poll:int,at:int| #[trigger] owned_poll(log,poll,owner)
            && #[trigger] stop_request(log,poll,at,signal)
    }

    /// Stop and request can arrive in either order within this admission.
    pub(super) open spec fn job_receipts<S,E>(state: Observations<S,E>, log: Seq<wake::Observation>) -> bool {
        let owner = state.admission;
        &&& owner.first <= log.len()
        &&& (state.phase is Polled || state.phase is Forwarded) ==>
            exists|at:int| #[trigger] owned_poll(log,at,owner)
        &&& state.job.stopped_by matches Some(signal) ==> stopped(log,owner,signal)
        &&& state.job.requested matches Some(signal) ==> requested(log,owner,signal)
    }

    pub(super) open spec fn witnessed_suspension(log: Seq<wake::Observation>, admission: Admission, signal: i32) -> bool {
        stopped(log,admission,signal) && requested(log,admission,signal)
    }

    pub(super) proof fn retain_job_receipts<S,E>(
        state: Observations<S,E>, before: Seq<wake::Observation>, after: Seq<wake::Observation>,
    )
        requires job_receipts(state,before), wake::prefix(before,after),
        ensures
            wake::may_drain(state.admission.first,before) || wake::may_drain(before.len(),after)
                ==> wake::may_drain(state.admission.first,after),
            (state.phase is Polled || state.phase is Forwarded) ==>
                exists|at:int| #[trigger] owned_poll(after,at,state.admission),
            current(after,before.len()-1,Slot::Stop) ==>
                (state.job.stopped_by matches Some(signal) ==> stopped(after,state.admission,signal)),
            current(after,before.len()-1,Slot::Request) ==>
                (state.job.requested matches Some(signal) ==> requested(after,state.admission,signal)),
    {
        let owner = state.admission;
        reveal(wake::may_drain);
        if wake::may_drain(owner.first,before) {
            let i = choose|i:int| owner.first <= i < before.len() && wake::possible_dequeue(#[trigger] before[i]);
            assert(before[i] == after[i]);
        }
        if state.phase is Polled || state.phase is Forwarded {
            let i = choose|at:int| #[trigger] owned_poll(before,at,owner);
            assert(before[i] == after[i]);
            assert(owned_poll(after,i,owner));
        }
        if state.job.stopped_by is Some && current(after,before.len()-1,Slot::Stop) {
            let signal = state.job.stopped_by->Some_0;
            let i = choose|at:int| #[trigger] observed_stop(before,at,owner,signal);
            assert(before[i] == after[i]);
            retain_current(before,after,i,Slot::Stop);
            assert(observed_stop(after,i,owner,signal));
        }
        if state.job.requested is Some && current(after,before.len()-1,Slot::Request) {
            let signal = state.job.requested->Some_0;
            let (i,j) = choose|poll:int,at:int| #[trigger] owned_poll(before,poll,owner)
                && #[trigger] stop_request(before,poll,at,signal);
            assert(before[i] == after[i] && before[j] == after[j]);
            retain_current(before,after,j,Slot::Request);
            assert(owned_poll(after,i,owner) && stop_request(after,i,j,signal));
        }
    }

    pub(super) open spec fn address(shared: bool) -> Target {
        if shared { Target::Process } else { Target::Group }
    }

    pub(super) open spec fn after_poll<S,E>(old: Observations<S,E>, result: Result<Child,E>) -> Observations<S,E> {
        Observations {
            phase: match result {
                Ok(Child::Exited(status)) => Phase::Reaped(status),
                Err(error) => Phase::Failed(error),
                _ => Phase::Polled,
            },
            pending: match old.pending { Some((d,_)) => Some((d,true)), None => None },
            job: match result { Ok(state) => old.job.observed(state).0, Err(_) => old.job },
            suspended: None, ..old
        }
    }

    pub(super) open spec fn polled<S,E>(old: Observations<S,E>, new: Observations<S,E>, before: wake::Schedule,
        after: wake::Schedule, result: Result<Child,E>) -> bool {
        new == after_poll(old,result) && wait_timing(before, after, result)
    }

    pub(super) open spec fn after_receive<S,E>(old: Observations<S,E>, result: Result<Notice<Delivery<S>>,E>)
        -> Observations<S,E> {
        Observations {
            job: {
                let prior = old.job.matched().0;
                match result { Ok(Notice::Signal(d)) => prior.requested_by(&d.kind), _ => prior }
            },
            pending: match result { Ok(Notice::Signal(d)) => Some((d,false)), _ => None },
            phase: match result { Err(e) => Phase::Failed(e), _ => Phase::Polled }, ..old
        }
    }

    pub(super) open spec fn wait_timing<E>(before: wake::Schedule, after: wake::Schedule, result: Result<Child,E>) -> bool {
        &&& wake::undrained(before, after)
        &&& match result {
            Ok(Child::Exited(status)) => after.now >= before.waitable_at && status == before.terminal,
            Err(_) => true,
            _ => before.now < before.waitable_at && before.now < after.now,
        }
    }

    pub(super) open spec fn ready<S,E>(state: Observations<S,E>, log: Seq<Observation>) -> bool {
        state.phase is Initial && state.admission.pid>0 && state.admission.first == log.len()
            && state.unrestored_stop is None && state.pending is None
            && state.job.stopped_by is None && state.job.requested is None
    }
}

proof_trait! {
    trait DirectChild {
        spec {
            spec fn state(&self) -> Observations<Self::Signal, Self::Error>;
            spec fn consistent(&self) -> bool;
            spec fn schedule(&self) -> wake::Schedule;
            spec fn chronology(&self) -> Seq<wake::Observation>;
            spec fn calling_mask(&self) -> ISet<i32>;
            spec fn signal_number(signal: Self::Signal) -> i32;
            proof fn observed_job(&self)
                requires self.consistent(),
                ensures job_receipts(self.state(),self.chronology()),
                    crate::native_wait::timed(self.state().admission.first,self.chronology(),self.state().admission.start,self.schedule());
            spec fn lost(error: Self::Error) -> bool;
            spec fn gone(error: Self::Error) -> bool;
        }

        type Signal;
        type Error: WaitError;

        fn pid(&self) -> (id: i32) { requires self.consistent(), ensures id == self.state().admission.pid, }

        fn has_output_pipes(&self) -> (r: bool) { requires self.consistent(), ensures r == (self.state().admission.pipes() != (false,false)), }

        fn wait_raw(&mut self) -> (observed: Result<Option<(i32,i32)>, Self::Error>) {
            requires old(self).consistent(), old(self).state().phase.supervising(),
            ensures final(self).consistent(), wake::prefix(old(self).chronology(),final(self).chronology()),
                old(self).chronology().len() < final(self).chronology().len(), final(self).chronology().last() is Wait,
                crate::native_wait::complete(old(self).chronology(),final(self).chronology(),
                    (old(self).state().admission.handle,old(self).state().admission.pid),crate::native_wait::FLAGS),
                observed == from_os(crate::native_wait::receipt(crate::native_wait::last_wait(final(self).chronology()))),
                child::interpreted(old(self).state().admission.pid, observed) matches Ok(c) && !(c is Exited) ==>
                    owned_poll(final(self).chronology(),final(self).chronology().len()-1,old(self).state().admission),
                outside_stop(old(self).chronology(),final(self).chronology()),
                observed_wait(old(self).state().admission,final(self).chronology(),crate::native_wait::FLAGS,
                    child::interpreted(old(self).state().admission.pid,observed)),
                polled(old(self).state(), final(self).state(), old(self).schedule(), final(self).schedule(),
                    child::interpreted(old(self).state().admission.pid, observed)),
                child::interpreted(old(self).state().admission.pid, observed) matches Ok(Child::Exited(status)) ==>
                    crate::native_wait::reaped_at(final(self).chronology(),final(self).schedule(),status),
        }

        fn suspend(&mut self, signal: i32) -> (result: Result<(), Self::Error>) {
            requires old(self).consistent(), old(self).state().phase is Polled, old(self).state().suspended is None,
                old(self).state().job.matched().1 == Some(signal),
                owned_poll(old(self).chronology(),old(self).chronology().len()-1,old(self).state().admission),
                witnessed_suspension(old(self).chronology(),old(self).state().admission,signal),
            ensures final(self).consistent(),
                wake::prefix(old(self).chronology(),final(self).chronology()),
                current(final(self).chronology(),old(self).chronology().len()-1,Slot::Stop),
                observed_suspend(old(self).state().admission,old(self).chronology(),final(self).chronology(),
                    signal,result,final(self).state().unrestored_stop),
                final(self).state().unrestored_stop matches Some(stop) ==> result is Err && stop.signal == signal,
                final(self).state() == (Observations { suspended: Some(signal),
                    job: old(self).state().job.matched().0,
                    unrestored_stop: final(self).state().unrestored_stop,
                    phase: match result { Err(e) => Phase::Failed(e), _ => Phase::Polled }, ..old(self).state() }),
                wake::undrained(old(self).schedule(), final(self).schedule()),
        }

        fn receive(&mut self) -> (result: Result<Notice<Delivery<Self::Signal>>, Self::Error>) {
            requires old(self).consistent(), old(self).state().phase is Polled, wake::offered(old(self).schedule()),
                match old(self).state().suspended {
                    None => old(self).state().job.matched().1 is None,
                    Some(signal) => old(self).state().job.stopped_by == Some(signal)
                        && old(self).state().job.requested is None,
                },
            ensures final(self).consistent(), wake::prefix(old(self).chronology(),final(self).chronology()),
                outside_stop(old(self).chronology(),final(self).chronology()),
                old(self).chronology().len() < final(self).chronology().len(),
                final(self).chronology()[old(self).chronology().len() as int] is Receive,
                ({
                    let notice=match result {
                        Err(error) => Err(error),
                        Ok(Notice::Signal(d)) => Ok(Notice::Signal(Delivery {
                            signal: Self::signal_number(d.signal), kind: d.kind, from_kernel: d.from_kernel,
                        })),
                        Ok(Notice::ChildChanged) => Ok(Notice::ChildChanged),
                        Ok(Notice::Retry) => Ok(Notice::Retry),
                    };
                    &&& received(final(self).chronology(),notice)
                    &&& routing::arrival(old(self).chronology(),final(self).chronology(),old(self).state().admission.target,
                        match notice { Ok(Notice::Signal(d))=>Some(d), _=>None })
                }),
                result matches Ok(Notice::Signal(_)) ==> final(self).chronology().len() > old(self).chronology().len()
                    && final(self).chronology().last() is Receive,
                final(self).state() == after_receive(old(self).state(),result),
                match result {
                    Ok(Notice::ChildChanged) => wake::consumed(old(self).schedule(), final(self).schedule()),
                    Ok(_) => wake::undrained(old(self).schedule(), final(self).schedule()),
                    Err(_) => wake::advances(old(self).schedule(), final(self).schedule()),
                },
        }

        fn forward(&mut self, target: Target, delivery: Delivery<Self::Signal>) -> (_result: ()) {
            requires old(self).consistent(), old(self).state().phase is Polled, target == address(old(self).state().admission.group is Shared),
                old(self).state().pending matches Some((seen, repolled)) && seen == delivery
                    && (target is Process ==> !delivery.tty_group_signal() && (delivery.kind is Continue ==> repolled)),
            ensures final(self).consistent(), wake::prefix(old(self).chronology(),final(self).chronology()),
                match crate::native_forward::address(old(self).state().admission.pid,target) {
                    Some(pid) => crate::native_forward::attempted(final(self).chronology(),old(self).chronology(),
                        pid, Self::signal_number(delivery.signal)),
                    None => final(self).chronology() == old(self).chronology(),
                },
                final(self).state() == (Observations { pending: None, phase: Phase::Forwarded, ..old(self).state() }),
                wake::undrained(old(self).schedule(), final(self).schedule()),
        }

        fn lost_child(error: &Self::Error) -> (lost: bool) {
            ensures lost == Self::lost(*error), lost == (*error == Self::Error::os(10)),
        }
        fn no_such_process(error: &Self::Error) -> (gone: bool) {
            ensures gone == Self::gone(*error), gone == (*error == Self::Error::os(3)),
        }
        fn poll(&mut self, error: &Self::Error) -> (r: Result<Option<WaitStatus>, Self::Error>) {
            requires old(self).consistent(), old(self).state().permits_cleanup(*error), !Self::lost(*error),
            ensures final(self).consistent(), wake::undrained(old(self).schedule(),final(self).schedule()),
                wake::prefix(old(self).chronology(),final(self).chronology()),
                final(self).chronology() == old(self).chronology().push(final(self).chronology().last()),
                reap::probe_result(old(self).state().admission,final(self).chronology(),r),
                r matches Err(e) ==> crate::native_wait::failed_at(final(self).chronology(),final(self).schedule(),e),
                r matches Ok(Some(status)) ==> crate::native_wait::reaped_at(
                    final(self).chronology(),final(self).schedule(),status),
                final(self).state() == (Observations {
                phase: match reap::probed(r) {
                    Some(report) => Phase::Cleaned(*error, report), None => Phase::Terminate(*error),
                }, ..old(self).state()
            }),
        }
        fn terminate(&mut self) -> (r: Result<(), Self::Error>) {
            requires old(self).consistent(), old(self).state().phase is Terminate,
            ensures final(self).consistent(), wake::undrained(old(self).schedule(),final(self).schedule()),
                wake::prefix(old(self).chronology(),final(self).chronology()),
                crate::native_forward::attempted(final(self).chronology(),old(self).chronology(),old(self).state().admission.pid,9),
                r == from_os(crate::native_forward::reply(final(self).chronology().last()->Kill_0.raw)),
                final(self).state() == (Observations {
                phase: {
                    let primary = old(self).state().phase->Terminate_0;
                    match r {
                        Err(e) if !Self::gone(e) => Phase::Cleaned(primary, ChildCleanup::KillFailed(e)),
                        _ => Phase::FinalWait(primary),
                    }
                }, ..old(self).state()
            }),
        }
        fn reap(&mut self) -> (r: Result<WaitStatus,Self::Error>) {
            requires old(self).consistent(), old(self).state().phase is FinalWait,
            ensures final(self).consistent(), wake::undrained(old(self).schedule(),final(self).schedule()),
                wake::prefix(old(self).chronology(),final(self).chronology()),
                final(self).chronology().len() > old(self).chronology().len(),
                crate::native_wait::reaping(old(self).chronology(),final(self).chronology(),
                    (old(self).state().admission.handle,old(self).state().admission.pid)),
                observed_wait(old(self).state().admission,final(self).chronology(),0,
                    match r { Ok(status) => Ok(Child::Exited(status)), Err(error) => Err(error) }),
                r matches Err(e) ==> crate::native_wait::failed_at(final(self).chronology(),final(self).schedule(),e),
                r matches Ok(status) ==> crate::native_wait::reaped_at(
                    final(self).chronology(),final(self).schedule(),status),
                final(self).state() == (Observations {
                phase: Phase::Cleaned(old(self).state().phase->FinalWait_0, reap::waited(r)), ..old(self).state()
            }),
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct JobControl {
    pub stopped_by: Option<i32>,
    pub requested: Option<i32>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl JobControl {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(observed), open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == self.observed(child),
            child matches Child::Stopped(signal) ==> r.0.stopped_by == Some(signal),
            child is Continued ==> r.0.stopped_by is None && r.0.requested is None,
    ))]
    pub(super) fn observe(self, child: Child) -> (Self, Option<WaitStatus>) {
        match child {
            Child::Stopped(signal) => (
                Self {
                    stopped_by: Some(signal),
                    ..self
                },
                None,
            ),
            Child::Continued => (
                Self {
                    stopped_by: None,
                    requested: None,
                },
                None,
            ),
            Child::Exited(status) => (self, Some(status)),
            Child::Unchanged => (self, None),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(matched), open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == self.matched(),
            r.1 == if self.stopped_by == self.requested { self.requested } else { None },
            r.0.stopped_by == self.stopped_by,
            r.0.requested == if self.stopped_by is Some { None } else { self.requested },
    ))]
    pub(super) fn matching_stop(self) -> (Self, Option<i32>) {
        match (self.stopped_by, self.requested) {
            (Some(stopped), Some(requested)) => (
                Self {
                    requested: None,
                    ..self
                },
                if stopped == requested {
                    Some(requested)
                } else {
                    None
                },
            ),
            _ => (self, None),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(requested_by), open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == self.requested_by(kind),
            *kind matches SignalKind::Stop(signal) ==> r.requested == Some(signal),
            *kind is Continue ==> r.requested is None,
    ))]
    pub(super) fn request(self, kind: &SignalKind) -> Self {
        let requested = match kind {
            SignalKind::Stop(signal) => Some(*signal),
            SignalKind::Continue => None,
            _ => self.requested,
        };
        Self { requested, ..self }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).consistent(), old(io).state().phase.supervising(),
    ensures final(io).consistent(), wake::prefix(old(io).chronology(),final(io).chronology()),
        old(io).chronology().len() < final(io).chronology().len(), final(io).chronology().last() is Wait,
        crate::native_wait::complete(old(io).chronology(),final(io).chronology(),
            (old(io).state().admission.handle,old(io).state().admission.pid),crate::native_wait::FLAGS),
        observed_wait(old(io).state().admission,final(io).chronology(),crate::native_wait::FLAGS,r),
        outside_stop(old(io).chronology(),final(io).chronology()),
        r matches Ok(c) && !(c is Exited) ==> owned_poll(
            final(io).chronology(),final(io).chronology().len()-1,old(io).state().admission),
        polled(old(io).state(), final(io).state(), old(io).schedule(), final(io).schedule(), r),
        r matches Ok(Child::Exited(status)) ==> child::decoded(status.0) == Some(Child::Exited(status))
            && crate::native_wait::reaped_at(final(io).chronology(),final(io).schedule(),status),
))]
fn poll_child<S: DirectChild>(io: &mut S) -> Result<Child, S::Error> {
    let pid = io.pid();
    child::poll(pid, io.wait_raw())
}

// A shared CONT needs one fresh child observation. In particular a
// kernel CONT may target the session leader alone, even for a running job.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(effects).consistent(), old(effects).state().phase is Polled,
        old(effects).state().pending==Some((delivery,false)),
        primary::live(old(effects).state().admission,old(effects).chronology()),
        old(effects).state().admission.pid>0,
        (old(effects).state().admission.group is Shared)==shared_group,
        old(effects).state().admission.first<old(effects).chronology().len(),
        old(effects).state().job==*old(job),
        delivery.kind is Continue ==> old(job).requested is None,
        old(job).stopped_by is None ==> !routing::resting(old(effects).state().admission,old(effects).chronology()),
        routing::seen(old(effects).chronology().last(),Delivery {
            signal:S::signal_number(delivery.signal),kind:delivery.kind,from_kernel:delivery.from_kernel,
        }),
    ensures final(effects).consistent(), wake::advances(old(effects).schedule(),final(effects).schedule()),
        final(effects).state().admission==old(effects).state().admission,
        final(effects).state().unrestored_stop==old(effects).state().unrestored_stop,
        wake::prefix(old(effects).chronology(),final(effects).chronology()),
        outside_stop(old(effects).chronology(),final(effects).chronology()),
        primary::sequence(old(effects).state().admission,final(effects).chronology()),
        r==Ok(None) ==> primary::live(old(effects).state().admission,final(effects).chronology())
            && final(job).requested==old(job).requested,
        routing::exchange(old(effects).state().admission,old(effects).chronology(),final(effects).chronology()),
        ({
            let state=final(effects).state();
            let log=final(effects).chronology();
            match r {
                Ok(None) => state.phase.supervising() && state.job==*final(job)
                    && (state.job.stopped_by is None ==> !routing::resting(state.admission,log)),
                Ok(Some(status)) => state.phase==Phase::Reaped(status)
                    && observed_wait::<S::Error>(state.admission,log,crate::native_wait::FLAGS,Ok(Child::Exited(status)))
                    && child::decoded(status.0)==Some(Child::Exited(status))
                    && crate::native_wait::reaped_at(log,final(effects).schedule(),status),
                Err(e) => state.phase==Phase::Failed(e)
                    && observed_wait(state.admission,log,crate::native_wait::FLAGS,Err(e)),
            }
        }),
))]
fn relay<S: DirectChild>(
    effects: &mut S,
    shared_group: bool,
    delivery: Delivery<S::Signal>,
    job: &mut JobControl,
) -> Result<Option<WaitStatus>, S::Error> {
    proof_decl! {
        let ghost owner = effects.state().admission;
        let ghost received = effects.chronology();
    }
    if shared_group && matches!(delivery.kind, SignalKind::Continue) {
        let polled = poll_child(effects);
        proof! {
            let checked=effects.chronology();
            routing::polled(owner,received,checked,polled);
            if polled is Err || polled matches Ok(Child::Exited(_)) {
                assert(routing::interval(owner,received,checked,checked));
            }
        }
        let (observed, exited) = job.observe(polled?);
        *job = observed;
        if exited.is_some() || (!delivery.from_kernel && job.stopped_by.is_none()) {
            proof! { assert(routing::interval(owner,received,effects.chronology(),effects.chronology())); }
            return Ok(exited);
        }
        proof! {
            effects.observed_job();
            if let Some(s)=job.stopped_by { routing::stopped(owner,effects.chronology(),s); }
        }
    }
    proof_decl! { let ghost checked = effects.chronology(); }
    if !shared_group || !delivery.kernel_tty_group_signal() {
        let target = if shared_group {
            Target::Process
        } else {
            Target::Group
        };
        effects.forward(target, delivery);
        proof! {
            wake::prefix_transitive(received,checked,effects.chronology());
            routing::unchanged(owner,checked,effects.chronology());
            if received!=checked { job::repoll(owner,received,checked); }
            primary::between(owner,checked,effects.chronology());
        }
    }
    proof! { assert(routing::interval(owner,received,checked,effects.chronology())); }
    Ok(None)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(effects).consistent(), ready(old(effects).state(),old(effects).chronology()),
        (old(effects).state().admission.group is Shared) == shared_group,
        old(effects).state().admission.pipes() == (false,false),
    ensures final(effects).consistent(), final(effects).state().phase.outcome(result),
        final(effects).state().admission == old(effects).state().admission,
        wake::prefix(old(effects).chronology(),final(effects).chronology()),
        old(effects).chronology().len() < final(effects).chronology().len(),
        wake::advances(old(effects).schedule(), final(effects).schedule()),
        primary::history(final(effects).state().admission,final(effects).chronology()),
        result matches Err(error) ==> primary(final(effects).state().admission,final(effects).chronology(),
            error,final(effects).state().unrestored_stop),
        result matches Ok(status) ==> observed_wait::<S::Error>(final(effects).state().admission,
            final(effects).chronology(),crate::native_wait::FLAGS,Ok(Child::Exited(status)))
            && child::decoded(status.0) == Some(Child::Exited(status))
            && crate::native_wait::reaped_at(final(effects).chronology(),final(effects).schedule(),status)
            && final(effects).state().unrestored_stop is None
            && returned_stops::<S::Error>(final(effects).state().admission,final(effects).chronology()),
))]
pub(super) fn supervise<S: DirectChild>(
    effects: &mut S,
    shared_group: bool,
) -> Result<WaitStatus, S::Error> {
    let mut job = JobControl {
        stopped_by: None,
        requested: None,
    };
    proof_decl! { let ghost owner = effects.state().admission; }
    proof! {
        routing::empty(owner,effects.chronology());
        primary::begin(owner,effects.chronology());
        job::initial(owner,effects.chronology());
        reveal(returned_stops);
        assert(returned_stops::<S::Error>(effects.state().admission,effects.chronology()));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant effects.consistent(), owner==effects.state().admission, owner.pid>0,
            routing::routed(owner,effects.chronology()), primary::live(owner,effects.chronology()),
            primary::poll_due(owner,effects.chronology()),
            job::reflects(owner,effects.chronology(),job.requested),
            job.stopped_by is None ==> !routing::resting(owner,effects.chronology()),
            returned_stops::<S::Error>(effects.state().admission,effects.chronology()),
            effects.state().admission == old(effects).state().admission,
            wake::prefix(old(effects).chronology(),effects.chronology()),
            wake::advances(old(effects).schedule(), effects.schedule()),
            (effects.state().admission.group is Shared) == shared_group,
            effects.state().phase.supervising(), effects.state().unrestored_stop is None, job == effects.state().job,
        decreases effects.schedule().to_exit(),
    ))]
    loop {
        proof_decl! { let ghost before_poll = effects.schedule(); let ghost before_wait = effects.chronology(); }
        let polled = poll_child(effects);
        proof! {
            routing::polled(owner,before_wait,effects.chronology(),polled);
            wake::prefix_transitive(old(effects).chronology(),before_wait,effects.chronology());
            extend_stops::<S::Error>(effects.state().admission,before_wait,before_wait,effects.chronology(),None);
        }
        proof_decl! { let ghost at_poll = job; }
        let (observed, exited) = job.observe(polled?);
        job = observed;
        if let Some(status) = exited {
            return Ok(status);
        }
        proof_decl! { let ghost after_poll = effects.schedule(); let ghost active = effects.state(); }
        proof! {
            effects.observed_job();
            job::decision::<S::Error>(owner,before_wait,effects.chronology(),at_poll,polled->Ok_0);
        }
        // A stop signal and the child's wait status can arrive in either order.
        let (matched, stop) = job.matching_stop();
        job = matched;
        proof_decl! { let ghost before_stop = effects.chronology(); }
        if let Some(signal) = stop {
            let suspended = effects.suspend(signal);
            proof! {
                routing::suspension(owner,before_stop,effects.chronology(),signal,suspended,effects.state().unrestored_stop);
                retain_job_receipts(active,before_stop,effects.chronology());
                wake::prefix_transitive(old(effects).chronology(),before_stop,effects.chronology());
            }
            suspended?;
        }
        proof! { wake::poll_to_receive(before_poll, after_poll, effects.schedule()); effects.observed_job(); }
        proof_decl! { let ghost before_receive = effects.chronology(); let ghost waiting = effects.state(); }
        let receipt = effects.receive();
        proof! {
            routing::unchanged(owner,before_receive,effects.chronology());
            primary::received(owner,before_receive,effects.chronology());
            if !(receipt matches Ok(Notice::Signal(_))) {
                routing::silent(owner,before_receive,effects.chronology());
                job::notified(owner,before_stop,before_receive,effects.chronology(),effects.chronology(),job,None);
            }
            retain_job_receipts(waiting,before_receive,effects.chronology());
            extend_stops::<S::Error>(active.admission,before_stop,before_receive,effects.chronology(),stop);
            wake::prefix_transitive(old(effects).chronology(),before_receive,effects.chronology());
        }
        let Notice::Signal(delivery) = receipt? else {
            continue;
        };
        proof_decl! {
            let ghost received = effects.chronology();
            let ghost prior_job = job;
            let ghost message = Delivery { signal:S::signal_number(delivery.signal),
                kind:delivery.kind, from_kernel:delivery.from_kernel };
        }
        job = job.request(&delivery.kind);
        let dispatched = relay(effects, shared_group, delivery, &mut job);
        proof! {
            wake::prefix_transitive(old(effects).chronology(),received,effects.chronology());
            extend_stops::<S::Error>(owner,received,received,effects.chronology(),None);
            routing::dispatch(owner,before_receive,received,effects.chronology());
            job::notified(owner,before_stop,before_receive,received,effects.chronology(),prior_job,Some(message));
        }
        if let Some(status) = dispatched? {
            return Ok(status);
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(child).consistent(), ready(old(child).state(),old(child).chronology()),
        (old(child).state().admission.group is Shared) == shared,
        pipe_error.requires(()),
        forall|e: S::Error| #[trigger] pipe_error.ensures((),e) ==> !S::lost(e),
    ensures final(child).consistent(), wake::advances(old(child).schedule(), final(child).schedule()),
        reap::completed::<S>(final(child).state().phase) == Some(r),
        accounted(final(child).state().admission,r,final(child).chronology(),
            final(child).schedule(),final(child).state().unrestored_stop),
        final(child).state().admission == old(child).state().admission,
        wake::prefix(old(child).chronology(),final(child).chronology()),
        old(child).chronology().len() < final(child).chronology().len(),
        r matches Ok(status) ==> old(child).state().admission.pipes() == (false,false)
            && status == old(child).schedule().terminal
            && child::decoded(status.0) == Some(Child::Exited(status))
            && final(child).state().unrestored_stop is None,
        r matches Err((_, ChildCleanup::Reaped(status))) ==> status == old(child).schedule().terminal
            && final(child).schedule().now >= old(child).schedule().waitable_at,
        old(child).state().admission.pipes() != (false,false) ==> (r matches Err((error, _))
            && pipe_error.ensures((),error) && final(child).state().unrestored_stop is None),
))]
pub(super) fn account<S: DirectChild>(
    child: &mut S,
    shared: bool,
    pipe_error: impl FnOnce() -> S::Error,
) -> reap::Completed<S::Error> {
    let result = if child.has_output_pipes() {
        Err(pipe_error())
    } else {
        supervise(child, shared)
    };
    proof! { child.observed_job(); }
    match result {
        Ok(status) => Ok(status),
        Err(error) => {
            proof_decl! { let ghost before_cleanup = child.chronology(); }
            let cleanup = reap::finish(child, &error);
            proof! {
                child.observed_job();
                wake::prefix_transitive(old(child).chronology(),before_cleanup,child.chronology());
                reveal(failure);
            }
            Err((error, cleanup))
        }
    }
}
