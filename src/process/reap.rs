//! Finish a supervised operation while its single-threaded caller still owns reaping.

use super::child::{self, Child, WaitError, WaitStatus};
use super::supervision::DirectChild;
#[cfg(verus_keep_ghost)]
use super::supervision::{self, Admission, Observations, Phase};
#[cfg(verus_keep_ghost)]
use super::wake;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// What the wrapper established about its direct child after supervision failed.
#[derive(Debug)]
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

    pub(super) open spec fn completed<C: DirectChild>(phase: Phase<C::Error>) -> Option<Completed<C::Error>> {
        match phase {
            Phase::Reaped(status) => Some(Ok(status)),
            Phase::Cleaned(error, report) if !C::lost(error) => Some(Err((error, report))),
            Phase::Failed(error) if C::lost(error) => Some(Err((error, ChildCleanup::OwnershipLost))),
            _ => None,
        }
    }
}

/// Project a wait observation onto a consuming terminal status.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match child::interpreted::<E>(expected, observed) {
        Ok(Child::Exited(status)) => r == Ok(Some(status)),
        Ok(_) => r == Ok(None),
        Err(error) => r == Err(error),
    },
        r matches Ok(Some(status)) ==> observed == Ok(Some((expected, status.0))),
))]
pub(super) fn terminal<E: WaitError>(
    expected: i32,
    observed: Result<Option<(i32, i32)>, E>,
) -> Result<Option<WaitStatus>, E> {
    Ok(match child::poll(expected, observed)? {
        Child::Exited(status) => Some(status),
        _ => None,
    })
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(probed), open))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == probed(observed), r is None <==> observed == Ok(None),
        observed matches Ok(Some(status)) ==> r == Some(ChildCleanup::Reaped(status)),
        observed matches Err(error) ==> r == Some(ChildCleanup::ProbeFailed(error)),
))]
pub(super) fn after_probe<E>(observed: Result<Option<WaitStatus>, E>) -> Option<ChildCleanup<E>> {
    match observed {
        Ok(None) => None,
        Ok(Some(status)) => Some(ChildCleanup::Reaped(status)),
        Err(error) => Some(ChildCleanup::ProbeFailed(error)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(waited), open))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == waited(observed),
        observed matches Ok(status) ==> r == ChildCleanup::Reaped(status),
        observed matches Err(error) ==> r == ChildCleanup::WaitFailed(error),
))]
pub(super) fn after_wait<E>(observed: Result<WaitStatus, E>) -> ChildCleanup<E> {
    match observed {
        Ok(status) => ChildCleanup::Reaped(status),
        Err(error) => ChildCleanup::WaitFailed(error),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(child).consistent(), old(child).state().permits_cleanup(*error), C::lost(*error) ==> old(child).state().phase is Failed,
    ensures final(child).consistent(), wake::undrained(old(child).schedule(),final(child).schedule()),
        wake::prefix(old(child).chronology(),final(child).chronology()),
        C::lost(*error) ==> final(child).chronology() == old(child).chronology(),
        !C::lost(*error) ==> final(child).chronology().len() > old(child).chronology().len(),
        reported_wait(final(child).chronology(),final(child).schedule(),r),
        cleanup(old(child).state().admission,old(child).chronology(),final(child).chronology(),*error,r),
        completed::<C>(final(child).state().phase) == Some(Err((*error,r))),
        final(child).state() == (Observations { phase: final(child).state().phase, ..old(child).state() }),
))]
pub(super) fn finish<C: DirectChild>(child: &mut C, error: &C::Error) -> ChildCleanup<C::Error> {
    if C::lost_child(error) {
        return ChildCleanup::OwnershipLost;
    }
    if let Some(report) = after_probe(child.poll(error)) {
        return report;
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
    proof_decl! { let ghost after_kill = child.schedule(); let ghost kill_trace = child.chronology(); }
    let waited = child.reap();
    proof! {
        wake::undrained_chain(old(child).schedule(),after_kill,child.schedule());
        wake::prefix_transitive(old(child).chronology(),kill_trace,child.chronology());
        let log = child.chronology();
        assert(probe_trace == old(child).chronology().push(log[old(child).chronology().len() as int]));
        assert(kill_trace == probe_trace.push(log[probe_trace.len() as int]));
    }
    after_wait(waited)
}
