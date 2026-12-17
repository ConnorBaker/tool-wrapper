//! Supervise a child using the observations and effects supplied by the OS.

use core::ops::ControlFlow;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::child;
use super::child::{Child, WaitError, WaitStatus};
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
    pub(super) enum Phase {
        Initial,
        Polled,
        Forwarded,
        Failed,
        Lost,
        Reaped,
        Terminate,
        FinalWait,
        Cleaned,
    }

    impl Phase {
        pub(super) open spec fn supervising(self) -> bool {
            self is Initial || self is Polled || self is Forwarded
        }

        pub(super) open spec fn releasable(self) -> bool {
            self is Reaped || self is Lost || self is Cleaned
        }

        pub(super) open spec fn failed<E: WaitError>(error:E) -> Self {
            if error == E::os(10) { Self::Lost } else { Self::Failed }
        }

        pub(super) open spec fn outcome<E: WaitError>(self, result: Result<WaitStatus,E>) -> bool {
            match result { Ok(_) => self is Reaped, Err(error) => self == Self::failed(error) }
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
        pub phase: Phase,
        // Whether a nonterminal poll followed this receipt.
        pub pending: Option<(Delivery<S>, bool)>,
        pub unrestored_stop: Option<super::signals::UnrestoredStop<E>>,
    }

    impl<S,E> Observations<S,E> {
        pub(super) open spec fn permits_probe(self) -> bool {
            self.phase is Failed || (self.phase is Initial && self.admission.pipes() != (false,false))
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

    // A terminal receipt pins the raw word to this owner and sampling interval.
    pub(super) open spec fn returned_wait<E: WaitError>(admission: Admission, log: Seq<Observation>,
        end: wake::Schedule, flags: u32, result: Result<Child,E>,
    ) -> bool {
        &&& observed_wait(admission,log,flags,result)
        &&& result matches Ok(Child::Exited(status)) ==> crate::native_wait::reaped_at(log,end,status)
    }

    pub(super) open spec fn observed_suspend<E: WaitError>(
        admission: Admission, prior: Seq<Observation>, log: Seq<Observation>,
        signal: i32, result: Result<(),E>, stop: Option<UnrestoredStop<E>>,
    ) -> bool {
        &&& job::due(admission,prior,signal)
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

    pub(super) open spec fn replaces_stop(event: Observation) -> bool {
        event matches Observation::Wait(w) && w.flags == crate::native_wait::FLAGS && w.raw > 0
            && (w.status matches Some(word) && (child::decoded(word) matches Some(status)
                && (status is Continued || status is Stopped)))
    }

    pub(super) open spec fn current_stop(log: Seq<Observation>, at: int) -> bool {
        forall|i:int| at < i < log.len() ==> !replaces_stop(#[trigger] log[i])
    }

    // A decisive wait replaces the remembered stop. Other observations leave it alone.
    #[verifier::opaque]
    pub(super) open spec fn last_stop(log: Seq<Observation>, owner: Admission) -> Option<i32>
        decreases log.len(),
    {
        if log.len() <= owner.first { None }
        else if replaces_stop(log.last()) {
            match log.last() {
                Observation::Wait(w) if owned_poll(log,log.len()-1,owner) && w.raw == owner.pid =>
                    match w.status {
                        Some(word) => match child::decoded(word) {
                            Some(Child::Stopped(signal)) => Some(signal),
                            _ => None,
                        },
                        None => None,
                    },
                _ => None,
            }
        } else { last_stop(log.drop_last(),owner) }
    }

    pub(super) proof fn retain_stop(owner: Admission, before: Seq<Observation>, after: Seq<Observation>)
        requires owner.first <= before.len(), wake::prefix(before,after), current_stop(after,before.len()-1),
        ensures last_stop(after,owner)==last_stop(before,owner),
        decreases after.len() - before.len(),
    {
        if before.len() < after.len() {
            let prior=after.drop_last();
            assert(after.last()==after[after.len()-1]);
            assert(wake::prefix(before,prior));
            assert forall|i:int| before.len()-1<i<prior.len() implies !replaces_stop(#[trigger] prior[i]) by {
                assert(prior[i]==after[i]);
            }
            retain_stop(owner,before,prior);
            reveal(last_stop);
        } else { assert(before =~= after); }
    }

    pub(super) open spec fn address(shared: bool) -> Target {
        if shared { Target::Process } else { Target::Group }
    }

    pub(super) open spec fn after_poll<S,E: WaitError>(old: Observations<S,E>, result: Result<Child,E>) -> Observations<S,E> {
        Observations {
            phase: match result {
                Ok(Child::Exited(_)) => Phase::Reaped,
                Err(error) => Phase::failed(error),
                _ => Phase::Polled,
            },
            pending: match old.pending { Some((d,_)) => Some((d,true)), None => None },
            ..old
        }
    }

    pub(super) open spec fn polled<S,E: WaitError>(old: Observations<S,E>, new: Observations<S,E>, before: wake::Schedule,
        after: wake::Schedule, result: Result<Child,E>) -> bool {
        new == after_poll(old,result) && wait_timing(before, after, result)
    }

    pub(super) open spec fn after_receive<S,E: WaitError>(old: Observations<S,E>, result: Result<Notice<Delivery<S>>,E>)
        -> Observations<S,E> {
        Observations {
            pending: match result { Ok(Notice::Signal(d)) => Some((d,false)), _ => None },
            phase: match result { Err(e) => Phase::failed(e), _ => Phase::Polled }, ..old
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
            proof fn timed(&self)
                requires self.consistent(),
                ensures crate::native_wait::timed(self.state().admission.first,self.chronology(),self.state().admission.start,self.schedule());
        }

        type Signal;
        type Error: WaitError;

        fn has_output_pipes(&self) -> (r: bool) { requires self.consistent(), ensures r == (self.state().admission.pipes() != (false,false)), }

        fn wait(&mut self) -> (r: Result<Child, Self::Error>) {
            requires old(self).consistent(), old(self).state().phase.supervising(),
            ensures final(self).consistent(), wake::prefix(old(self).chronology(),final(self).chronology()),
                old(self).chronology().len() < final(self).chronology().len(), final(self).chronology().last() is Wait,
                crate::native_wait::complete(old(self).chronology(),final(self).chronology(),
                    (old(self).state().admission.handle,old(self).state().admission.pid),crate::native_wait::FLAGS),
                r matches Ok(c) && !(c is Exited) ==>
                    owned_poll(final(self).chronology(),final(self).chronology().len()-1,old(self).state().admission),
                outside_stop(old(self).chronology(),final(self).chronology()),
                returned_wait(old(self).state().admission,final(self).chronology(),final(self).schedule(),
                    crate::native_wait::FLAGS,r),
                polled(old(self).state(),final(self).state(),old(self).schedule(),final(self).schedule(),r),
        }

        fn suspend(&mut self, signal: i32) -> (result: Result<(), Self::Error>) {
            requires old(self).consistent(), old(self).state().phase is Polled,
                job::due(old(self).state().admission,old(self).chronology(),signal),
            ensures final(self).consistent(),
                wake::prefix(old(self).chronology(),final(self).chronology()),
                current_stop(final(self).chronology(),old(self).chronology().len()-1),
                observed_suspend(old(self).state().admission,old(self).chronology(),final(self).chronology(),
                    signal,result,final(self).state().unrestored_stop),
                final(self).state().unrestored_stop matches Some(stop) ==> result is Err && stop.signal == signal,
                final(self).state() == (Observations { unrestored_stop: final(self).state().unrestored_stop,
                    phase: match result { Err(e) => Phase::failed(e), _ => Phase::Polled }, ..old(self).state() }),
                wake::undrained(old(self).schedule(), final(self).schedule()),
        }

        fn receive(&mut self) -> (result: Result<Notice<Delivery<Self::Signal>>, Self::Error>) {
            requires old(self).consistent(), old(self).state().phase is Polled, wake::offered(old(self).schedule()),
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
            ensures lost == (*error == Self::Error::os(10)),
        }
        fn no_such_process(error: &Self::Error) -> (gone: bool) {
            ensures gone == (*error == Self::Error::os(3)),
        }
        fn poll(&mut self) -> (r: Result<Option<WaitStatus>, Self::Error>) {
            requires old(self).consistent(), old(self).state().permits_probe(),
            ensures final(self).consistent(), wake::undrained(old(self).schedule(),final(self).schedule()),
                wake::prefix(old(self).chronology(),final(self).chronology()),
                final(self).chronology() == old(self).chronology().push(final(self).chronology().last()),
                reap::probe_result(old(self).state().admission,final(self).chronology(),r),
                r matches Err(e) ==> crate::native_wait::failed_at(final(self).chronology(),final(self).schedule(),e),
                r matches Ok(Some(status)) ==> crate::native_wait::reaped_at(
                    final(self).chronology(),final(self).schedule(),status),
                final(self).state() == (Observations {
                phase: if r == Ok(None) { Phase::Terminate } else { Phase::Cleaned }, ..old(self).state()
            }),
        }
        fn terminate(&mut self) -> (r: Result<(), Self::Error>) {
            requires old(self).consistent(), old(self).state().phase is Terminate,
            ensures final(self).consistent(), wake::undrained(old(self).schedule(),final(self).schedule()),
                wake::prefix(old(self).chronology(),final(self).chronology()),
                crate::native_forward::attempted(final(self).chronology(),old(self).chronology(),old(self).state().admission.pid,9),
                r == from_os(crate::native_forward::reply(final(self).chronology().last()->Kill_0.raw)),
                final(self).state() == (Observations {
                phase: match r {
                    Err(e) if e != Self::Error::os(3) => Phase::Cleaned,
                    _ => Phase::FinalWait,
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
                phase: Phase::Cleaned, ..old(self).state()
            }),
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct JobControl {
    pub stopped_by: Option<i32>,
    pub requested: Option<i32>,
}

verus! {
    impl JobControl {
        pub(super) open spec fn stopped_after(self, child: Child) -> Option<i32> {
            match child {
                Child::Stopped(signal) => Some(signal),
                Child::Continued => None,
                _ => self.stopped_by,
            }
        }

        pub(super) open spec fn polled(self, child: Child) -> (Self, ControlFlow<WaitStatus,Option<i32>>) {
            let stopped_by = self.stopped_after(child);
            let requested = if child is Continued || stopped_by is Some { None } else { self.requested };
            let due = if stopped_by == self.requested { self.requested } else { None };
            match child {
                Child::Exited(status) => (self, ControlFlow::Break(status)),
                _ => (JobControl { stopped_by, requested }, ControlFlow::Continue(due)),
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl JobControl {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures (*final(self),r) == old(self).polled(child),
    ))]
    fn poll(&mut self, child: Child) -> ControlFlow<WaitStatus, Option<i32>> {
        match child {
            Child::Exited(status) => return ControlFlow::Break(status),
            Child::Stopped(signal) => self.stopped_by = Some(signal),
            Child::Continued => {
                *self = Self {
                    stopped_by: None,
                    requested: None,
                }
            }
            Child::Unchanged => {}
        }
        let stop = if self.stopped_by.is_some() {
            let request = self.requested.take();
            if request == self.stopped_by {
                request
            } else {
                None
            }
        } else {
            None
        };
        ControlFlow::Continue(stop)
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

// A shared CONT needs one fresh child observation. In particular a
// kernel CONT may target the session leader alone, even for a running job.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(effects).consistent(), old(effects).state().phase is Polled,
        old(effects).state().pending==Some((delivery,false)),
        primary::live(old(effects).state().admission,old(effects).chronology()),
        old(effects).state().admission.pid>0,
        (old(effects).state().admission.group is Shared)==shared_group,
        old(effects).state().admission.first<old(effects).chronology().len(),
        delivery.kind is Continue ==> old(job).requested is None,
        routing::records_stop(old(effects).state().admission,old(effects).chronology(),old(job).stopped_by),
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
                Ok(None) => state.phase.supervising() && routing::records_stop(state.admission,log,final(job).stopped_by),
                Ok(Some(status)) => state.phase is Reaped
                    && returned_wait::<S::Error>(state.admission,log,final(effects).schedule(),
                        crate::native_wait::FLAGS,Ok(Child::Exited(status))),
                Err(e) => state.phase==Phase::failed(e)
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
        let polled = effects.wait();
        proof! {
            let checked=effects.chronology();
            routing::polled(owner,received,checked,polled,*job);
            if polled is Err || polled matches Ok(Child::Exited(_)) {
                assert(routing::interval(owner,received,checked,checked));
            }
        }
        let next = job.poll(polled?);
        proof! {
            if next is Break || (!delivery.from_kernel && job.stopped_by.is_none()) {
                assert(routing::interval(owner,received,effects.chronology(),effects.chronology()));
            }
        }
        if let ControlFlow::Break(status) = next {
            return Ok(Some(status));
        }
        if !delivery.from_kernel && job.stopped_by.is_none() {
            return Ok(None);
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
            routing::unchanged(owner,checked,effects.chronology(),job.stopped_by);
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
        result matches Ok(status) ==> returned_wait::<S::Error>(final(effects).state().admission,
            final(effects).chronology(),final(effects).schedule(),crate::native_wait::FLAGS,Ok(Child::Exited(status)))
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
            routing::records_stop(owner,effects.chronology(),job.stopped_by),
            returned_stops::<S::Error>(effects.state().admission,effects.chronology()),
            effects.state().admission == old(effects).state().admission,
            wake::prefix(old(effects).chronology(),effects.chronology()),
            wake::advances(old(effects).schedule(), effects.schedule()),
            (effects.state().admission.group is Shared) == shared_group,
            effects.state().phase.supervising(), effects.state().unrestored_stop is None,
        decreases effects.schedule().to_exit(),
    ))]
    loop {
        proof_decl! { let ghost before_poll = effects.schedule(); let ghost before_wait = effects.chronology(); }
        let polled = effects.wait();
        proof! {
            routing::polled(owner,before_wait,effects.chronology(),polled,job);
            wake::prefix_transitive(old(effects).chronology(),before_wait,effects.chronology());
            extend_stops::<S::Error>(effects.state().admission,before_wait,before_wait,effects.chronology(),None);
        }
        proof_decl! { let ghost at_poll = job; }
        let stop = match job.poll(polled?) {
            ControlFlow::Break(status) => return Ok(status),
            ControlFlow::Continue(stop) => stop,
        };
        proof_decl! { let ghost after_poll = effects.schedule(); }
        proof! {
            job::decision::<S::Error>(owner,before_wait,effects.chronology(),at_poll,polled->Ok_0);
        }
        // A stop signal and the child's wait status can arrive in either order.
        proof_decl! { let ghost before_stop = effects.chronology(); }
        if let Some(signal) = stop {
            let suspended = effects.suspend(signal);
            proof! {
                routing::suspension(owner,before_stop,effects.chronology(),signal,suspended,effects.state().unrestored_stop);
                routing::unchanged(owner,before_stop,effects.chronology(),job.stopped_by);
                let log=effects.chronology();
                let at=before_stop.len()-1;
                assert(log[at]==before_stop[at]);
                assert(owned_poll(log,at,owner));
                assert(exists|i:int| #[trigger] owned_poll(log,i,owner));
                if let Err(e)=&suspended {
                    assert(observed_suspend(owner,before_stop,log,signal,Err(*e),effects.state().unrestored_stop));
                    assert(primary(owner,log,*e,effects.state().unrestored_stop));
                }
                wake::prefix_transitive(old(effects).chronology(),before_stop,effects.chronology());
            }
            suspended?;
        }
        proof! { wake::poll_to_receive(before_poll, after_poll, effects.schedule()); }
        proof_decl! { let ghost before_receive = effects.chronology(); }
        let receipt = effects.receive();
        proof! {
            routing::unchanged(owner,before_receive,effects.chronology(),job.stopped_by);
            primary::received(owner,before_receive,effects.chronology());
            let poll = before_stop.len()-1;
            wake::prefix_transitive(before_stop,before_receive,effects.chronology());
            assert(owned_poll(effects.chronology(),poll,owner));
            assert(exists|at:int| #[trigger] owned_poll(effects.chronology(),at,owner));
            if !(receipt matches Ok(Notice::Signal(_))) {
                routing::silent(owner,before_receive,effects.chronology());
                job::notified(owner,before_stop,before_receive,effects.chronology(),effects.chronology(),job,None);
            }
            extend_stops::<S::Error>(owner,before_stop,before_receive,effects.chronology(),stop);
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
        forall|e: S::Error| #[trigger] pipe_error.ensures((),e) ==> e != S::Error::os(10),
    ensures final(child).consistent(), final(child).state().phase.releasable(),
        wake::advances(old(child).schedule(), final(child).schedule()),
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
    proof! { child.timed(); }
    match result {
        Ok(status) => Ok(status),
        Err(error) => {
            proof_decl! { let ghost before_cleanup = child.chronology(); }
            let cleanup = reap::finish(child, &error);
            proof! {
                child.timed();
                wake::prefix_transitive(old(child).chronology(),before_cleanup,child.chronology());
                reveal(failure);
            }
            Err((error, cleanup))
        }
    }
}
