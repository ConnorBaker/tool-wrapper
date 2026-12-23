//! Finish a supervised operation while its single-threaded caller still owns reaping.

#[cfg(verus_keep_ghost)]
use super::child::{self, WaitError};
use super::child::{Child, WaitStatus};
use super::supervision::DirectChild;
#[cfg(verus_keep_ghost)]
use super::supervision::{self, Admission};
use super::waiting::Request;
#[cfg(verus_keep_ghost)]
use super::wake;
#[cfg(verus_keep_ghost)]
use crate::native_wait as wait;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// What the wrapper established about its direct child after supervision failed.
#[derive(Debug)]
#[cfg_attr(kani, derive(PartialEq, Eq, kani::Arbitrary))]
pub enum ChildCleanup<E> {
    /// A consuming wait returned the complete terminal status.
    Reaped(WaitStatus),
    /// The primary error was ECHILD. No further probe or signal was issued.
    OwnershipLost,
    /// The ownership probe failed, so the wrapper did not signal the child.
    ProbeFailed(E),
    /// The child was outstanding and the termination request failed.
    KillFailed(E),
    /// The final wait after a successful termination request or ESRCH failed.
    WaitFailed(E),
}

pub(super) type Completed<E> = Result<WaitStatus, (E, ChildCleanup<E>)>;

verus! {
    // Every blocking wait follows our termination request. Only interruptions
    // and nonterminal statuses may intervene before the next attempt.
    pub(super) open spec fn outstanding(a:Admission,log:Seq<wake::Observation>) -> bool {
        exists|sent:Seq<wake::Observation>| wake::prefix(sent,log) && a.first<sent.len()
            && (sent.last() matches wake::Observation::Kill(k)
                && k.address==a.pid && k.signal==9 && (k.raw==0 || k.raw == -3))
            && #[trigger] wait::retiring(sent,log,(a.handle,a.pid),log.len() as int)
    }

    pub(super) open spec fn probe_result<E: WaitError>(admission: Admission, log: Seq<wake::Observation>,
        result: Result<Option<WaitStatus>,E>,
    ) -> bool {
        let attempt = crate::native_wait::last_wait(log);
        let observed = child::interpreted(admission.pid,supervision::from_os(crate::native_wait::receipt(attempt)));
        &&& crate::native_wait::valid_poll(attempt)
        &&& supervision::observed_wait(admission,log,1,observed)
        &&& result == match observed {
            Ok(Child::Exited(status)) => Ok(Some(status)),
            Ok(_) => Ok(None),
            Err(error) => Err(error),
        }
    }

    pub(super) open spec fn reported_wait<E: WaitError>(
        log: Seq<wake::Observation>, end: wake::Schedule, report: ChildCleanup<E>,
    ) -> bool {
        match report {
            ChildCleanup::Reaped(status) => crate::native_wait::reaped_at(log,end,status),
            ChildCleanup::ProbeFailed(e) | ChildCleanup::WaitFailed(e) => crate::native_wait::failed_at(log,end,e),
            ChildCleanup::OwnershipLost | ChildCleanup::KillFailed(_) => true,
        }
    }

    pub(super) open spec fn cleanup<E: WaitError>(admission: Admission, prior: Seq<wake::Observation>,
        log: Seq<wake::Observation>, primary: E, report: ChildCleanup<E>,
    ) -> bool {
        if primary == E::os(10) { log == prior && report is OwnershipLost }
        else {
            let probe = prior.push(log[prior.len() as int]);
            let kill = probe.push(log[probe.len() as int]);
            &&& wake::prefix(prior,log) && prior.len() < log.len()
            &&& if log == probe {
                match report {
                    ChildCleanup::ProbeFailed(e) => probe_result(admission,probe,Err(e)),
                    ChildCleanup::Reaped(status) => probe_result::<E>(admission,probe,Ok(Some(status))),
                    _ => false,
                }
            } else {
                &&& probe_result::<E>(admission,probe,Ok(None))
                &&& crate::native_forward::attempted(kill,probe,admission.pid,9)
                &&& match supervision::from_os(crate::native_forward::reply(kill.last()->Kill_0.raw)) {
                    Err(e) if e != E::os(3) => log == kill && report == ChildCleanup::KillFailed(e),
                    _ => crate::native_wait::reaping(kill,log,(admission.handle,admission.pid)) && match report {
                        ChildCleanup::WaitFailed(e) => supervision::observed_wait(admission,log,0,Err(e)),
                        ChildCleanup::Reaped(status) => supervision::observed_wait::<E>(admission,log,0,Ok(Child::Exited(status))),
                        _ => false,
                    },
                }
            }
        }
    }

}

#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(child).consistent(),
        crate::primary::failed(old(child).state().admission,old(child).chronology(),*error,old(child).state().unrestored_stop),
    ensures final(child).consistent(), wake::undrained(old(child).schedule(),final(child).schedule()),
        wake::prefix(old(child).chronology(),final(child).chronology()),
        *error == C::Error::os(10) ==> final(child).chronology() == old(child).chronology(),
        *error != C::Error::os(10) ==> final(child).chronology().len() > old(child).chronology().len(),
        reported_wait(final(child).chronology(),final(child).schedule(),r),
        cleanup(old(child).state().admission,old(child).chronology(),final(child).chronology(),*error,r),
        final(child).state() == old(child).state(),
))]
pub(super) fn finish<C: DirectChild>(child: &mut C, error: &C::Error) -> ChildCleanup<C::Error> {
    if C::lost_child(error) {
        return ChildCleanup::OwnershipLost;
    }
    match child.wait(Request::Probe) {
        Ok(Child::Exited(status)) => return ChildCleanup::Reaped(status),
        Ok(_) => (),
        Err(error) => return ChildCleanup::ProbeFailed(error),
    }
    proof_decl! { let ghost after_probe = child.schedule(); let ghost probe_trace = child.chronology(); }
    let killed = child.terminate();
    proof! {
        wake::undrained_chain(old(child).schedule(),after_probe,child.schedule());
        wake::prefix_transitive(old(child).chronology(),probe_trace,child.chronology());
        let log = child.chronology();
        assert(probe_trace == old(child).chronology().push(log[old(child).chronology().len() as int]));
        assert(log =~= probe_trace.push(log[probe_trace.len() as int]));
    }
    match killed {
        Err(error) if !C::no_such_process(&error) => return ChildCleanup::KillFailed(error),
        _ => (),
    }
    proof_decl! {
        let ghost after_kill = child.schedule();
        let ghost kill_trace = child.chronology();
        let ghost a = child.state().admission;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant child.consistent(), child.state()==old(child).state(), a==child.state().admission,
            wake::prefix(kill_trace,child.chronology()),
            wait::retiring(kill_trace,child.chronology(),(a.handle,a.pid),child.chronology().len() as int),
            wake::undrained(after_kill,child.schedule()),
        decreases child.schedule().to_exit(),
    ))]
    loop {
        proof_decl! { let ghost prior=child.chronology(); let ghost at=child.schedule(); }
        let result = child.wait(Request::Reap);
        proof! {
            wait::carry(kill_trace,prior,child.chronology(),(a.handle,a.pid));
            wake::undrained_chain(after_kill,at,child.schedule());
            wake::undrained_chain(old(child).schedule(),after_kill,child.schedule());
            wake::prefix_transitive(old(child).chronology(),kill_trace,child.chronology());
            let log = child.chronology();
            assert(probe_trace == old(child).chronology().push(log[old(child).chronology().len() as int]));
            assert(kill_trace == probe_trace.push(log[probe_trace.len() as int]));
        }
        match result {
            Ok(Child::Exited(status)) => return ChildCleanup::Reaped(status),
            Err(error) => return ChildCleanup::WaitFailed(error),
            _ => (),
        }
    }
}
