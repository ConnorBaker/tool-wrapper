//! Run the shared supervision and cleanup protocol on one Linux child.

use crate::child::{self, WaitStatus};
use crate::group::Group;
use crate::native_delivery::{self as delivery, Mask, receive_signal};
use crate::native_forward::{self as forward, kill_process};
use crate::native_pipes;
use crate::native_stdio_guard::LaunchError;
use crate::native_stop::{self as stop, catchable_stop, run_stop};
use crate::native_task::Current;
use crate::native_wait::{self as wait, Error};
use crate::reap::{self, ChildCleanup, Completed};
use crate::signals::{SignalState, StopIo, UnrestoredStop};
use crate::supervision::{
    self, Admission, Delivery, DirectChild, JobControl, Observations, Phase, SignalKind, Target,
};
use crate::wake::{self, Notice, Observation, Schedule, Scheduled, Timeline};
use vstd::prelude::*;

include!(concat!(env!("NATIVE_CHILD"), "/constants.rs"));

macro_rules! adapter {
    ($method:literal) => {
        include!(concat!(env!("NATIVE_CHILD"), "/", $method, ".rs"))
    };
}

verus! {

pub(super) trait Kernel: wait::Kernel + delivery::Receiver + forward::Kernel + stop::Kernel {}

impl<K: wait::Kernel + delivery::Receiver + forward::Kernel + stop::Kernel> Kernel for K {}

pub(super) struct LinuxChild<K: Kernel> {
    child: native_pipes::LinuxChild<Mask>,
    // The local stop adapter briefly takes ownership during its five calls.
    native: Option<K>,
    group: Ghost<Group>,
    first: Ghost<nat>,
    start: Ghost<Schedule>,
    phase: Ghost<Phase<Error>>,
    pending: Ghost<Option<(Delivery<i32>,bool)>>,
    job: Ghost<JobControl>,
    suspended: Ghost<Option<i32>>,
}

impl<K: Kernel> LinuxChild<K> {
    spec fn connected(&self) -> bool {
        &&& self.native is Some
        &&& wait::timed(self.first@,self.chronology(),self.start@,self.schedule())
        &&& wake::may_drain(self.first@,self.chronology()) || wake::undrained(self.start@,self.schedule())
        &&& self.child.closed_input() && self.child.pid() > 0
        &&& (self.child.identity(),self.child.pid()) == self.native->Some_0.owner()
        &&& wake::guarded(&self.native->Some_0)
        &&& self.child.watched.members() == delivery::watched()
    }

    spec fn admitted(&self) -> bool {
        &&& self.connected()
        &&& supervision::job_receipts(self.state(),self.chronology())
        &&& (self.job@.requested matches Some(signal) ==> catchable_stop(signal))
        &&& self.child.unrestored_stop is Some ==> self.phase@ is Failed || self.phase@ is Terminate
            || self.phase@ is FinalWait || self.phase@ is Cleaned
    }

    pub(super) closed spec fn handle(&self) -> native_pipes::Process { self.child.process() }

    pub(super) closed spec fn watched(&self) -> Mask { self.child.watched }

    pub(super) fn into_handle(self) -> (r: (native_pipes::LinuxChild<Mask>,K))
        requires self.consistent(),
        ensures r.0.peers() == self.state().admission.peers, r.0.closed_input(),
            (r.0.identity(),r.0.pid()) == (self.state().admission.handle,self.state().admission.pid),
            r.1.owner() == (r.0.identity(),r.0.pid()), r.1.chronology() == self.chronology(),
            r.1.blocked().members() == self.calling_mask(), r.1.schedule() == self.schedule(),
            r.1.disposition(17) == self.state().admission.sigchld, wake::guarded(&r.1),
            wake::may_drain(self.state().admission.first,self.chronology())
                || wake::undrained(self.state().admission.start,self.schedule()),
            observed_stop(r.0.unrestored_stop) == self.state().unrestored_stop,
    {
        (self.child,self.native.unwrap())
    }

    spec fn stop_report(&self) -> Option<UnrestoredStop<Error>> {
        observed_stop(self.child.unrestored_stop)
    }

    // The latest native receipt can invalidate the old slots. Validate
    // the next job against that receipt before committing its observation.
    fn observe(&mut self, Ghost(next): Ghost<Observations<i32,Error>>)
        requires old(self).connected(), next.admission == old(self).state().admission,
            next.unrestored_stop == old(self).state().unrestored_stop,
            supervision::job_receipts(next,old(self).chronology()),
            next.job.requested matches Some(signal) ==> catchable_stop(signal),
            next.unrestored_stop is Some ==> next.phase is Failed || next.phase is Terminate
                || next.phase is FinalWait || next.phase is Cleaned,
        ensures final(self).consistent(), final(self).state() == next,
            final(self).child == old(self).child, final(self).native == old(self).native,
    {
        self.phase = Ghost(next.phase);
        self.job = Ghost(next.job);
        self.pending = Ghost(next.pending);
        self.suspended = Ghost(next.suspended);
    }
}

pub(super) open spec fn observed_stop(stop: Option<UnrestoredStop<i32>>) -> Option<UnrestoredStop<Error>> {
    supervision::stop_error(stop)
}

pub(super) fn stop_error(stop: Option<UnrestoredStop<i32>>) -> (r: Option<UnrestoredStop<Error>>)
    ensures r == observed_stop(stop),
{
    match stop {
        Some(stop) => Some(UnrestoredStop { signal: stop.signal, error: Error::Os(stop.error) }),
        None => None,
    }
}

fn raw_os_error(error: Error) -> (r: Option<i32>)
    ensures r == error.os_errno(),
{
    match error { Error::Os(value) => Some(value), _ => None }
}

fn os_result<T>(r: Result<T,i32>) -> (result: Result<T,Error>)
    ensures result == supervision::from_os(r),
{
    match r { Ok(value) => Ok(value), Err(error) => Err(Error::Os(error)) }
}

impl<K: Kernel> DirectChild for LinuxChild<K> {
    type Signal = i32;
    type Error = Error;

    closed spec fn state(&self) -> Observations<i32,Error> {
        Observations {
            admission: Admission {
                handle: self.child.identity(), first: self.first@, start: self.start@, pid: self.child.pid(),
                group: self.group@, target: self.native->Some_0.target(), peers: self.child.peers(),
                sigchld: self.native->Some_0.disposition(17),
            },
            phase: self.phase@, pending: self.pending@, job: self.job@, suspended: self.suspended@,
            unrestored_stop: self.stop_report(),
        }
    }

    closed spec fn consistent(&self) -> bool { self.admitted() }
    closed spec fn schedule(&self) -> Schedule { self.native->Some_0.schedule() }
    closed spec fn chronology(&self) -> Seq<Observation> { self.native->Some_0.chronology() }
    closed spec fn calling_mask(&self) -> ISet<i32> { self.native->Some_0.blocked().members() }
    open spec fn signal_number(signal: i32) -> i32 { signal }
    proof fn observed_job(&self) {}
    closed spec fn lost(error: Error) -> bool { error.os_errno() == Some(ECHILD) }
    closed spec fn gone(error: Error) -> bool { error.os_errno() == Some(ESRCH) }

    fn pid(&self) -> i32 { self.child.child_id() }

    fn has_output_pipes(&self) -> bool { self.child.has_output_pipes() }

    fn wait_raw(&mut self) -> Result<Option<(i32,i32)>,Error> {
        let ghost start = self.state();
        let ghost prior = self.chronology();
        let pid = self.child.child_id();
        let result = wait::native_wait(self.native.as_mut().unwrap(), pid as u32);
        let ghost next = supervision::after_poll(start,child::interpreted(pid,result));
        proof {
            let log = self.chronology();
            let owner = start.admission;
            supervision::retain_job_receipts(start,prior,log);
            let at = log.len() - 1;
            assert(log[at] == log.last());
            if next.phase is Polled {
                assert(supervision::owned_poll(log,at,owner));
                assert(exists|i:int| #[trigger] supervision::owned_poll(log,i,owner));
            }
            if let Some(signal) = next.job.stopped_by {
                if child::interpreted(pid,result) matches Ok(child::Child::Stopped(_)) {
                    assert(supervision::observed_stop(log,at,owner,signal));
                    assert(exists|i:int| #[trigger] supervision::observed_stop(log,i,owner,signal));
                } else {
                    assert(start.job.stopped_by == Some(signal));
                }
            }
            assert(next.job.requested is Some ==> next.job.requested == start.job.requested);
            assert(supervision::job_receipts(next,log));
        }
        self.observe(Ghost(next));
        result
    }

    fn suspend(&mut self, signal: i32) -> Result<(),Error> {
        let native = self.native.take().unwrap();
        let (result, stopped) = adapter!("suspend");
        proof { crate::signals::stop_events(old(self).chronology(),stopped.native.chronology(),signal,stopped.phase()); }
        self.native = Some(stopped.native);
        proof { self.child.same_handle(&old(self).child); }
        let result = os_result(result);
        self.phase = Ghost(match result { Err(error) => Phase::Failed(error), _ => Phase::Polled });
        self.suspended = Ghost(Some(signal));
        self.job = Ghost(self.job@.matched().0);
        proof {
            supervision::retain_job_receipts(old(self).state(),old(self).chronology(),self.chronology());
        }
        result
    }

    fn receive(&mut self) -> Result<Notice<Delivery<i32>>,Error> {
        let ghost start = self.state();
        let ghost prior = self.chronology();
        let native = self.native.as_mut().unwrap();
        let ghost target = native.target();
        let receipt = adapter!("receive");
        proof { delivery::arrivals(prior,native.chronology(),delivery::request(target.abi(),self.child.watched),target,receipt); }
        let result = os_result(receipt);
        let ghost returned = result;
        let ghost next = supervision::after_receive(start,returned);
        proof {
            let log = self.chronology();
            let owner = start.admission;
            supervision::retain_job_receipts(start,prior,log);
            if let Some(signal) = next.job.requested {
                match returned {
                    Ok(Notice::Signal(d)) if d.kind is Stop => {
                        assert(d.kind == delivery::kind(d.signal));
                        assert(signal == d.signal);
                        let poll = choose|i:int| #[trigger] supervision::owned_poll(prior,i,owner);
                        let at = log.len() - 1;
                        assert(log[poll] == prior[poll] && log[at] == log.last());
                        assert(supervision::owned_poll(log,poll,owner));
                        assert(supervision::stop_request(log,poll,at,signal));
                        assert(exists|i:int,j:int| #[trigger] supervision::owned_poll(log,i,owner)
                            && #[trigger] supervision::stop_request(log,i,j,signal));
                    },
                    _ => assert(start.job.requested == Some(signal)),
                }
            }
            assert(next.job.stopped_by == start.job.stopped_by);
            assert(supervision::job_receipts(next,log));
        }
        self.observe(Ghost(next));
        result
    }

    fn forward(&mut self, target: Target, delivery: Delivery<i32>) {
        let pid = self.child.child_id();
        let native = self.native.as_mut().unwrap();
        let ghost prior = native.chronology();
        forward::native_forward(native,pid as u32,target,delivery.signal);
        proof {
            let log = native.chronology();
            match target {
                Target::Process => assert(forward::attempted(log,prior,pid,delivery.signal)),
                Target::Group if pid > 1 =>
                    assert(forward::attempted(log,prior,(-pid) as i32,delivery.signal)),
                _ => assert(log == prior),
            }
        }
        self.pending = Ghost(None);
        self.phase = Ghost(Phase::Forwarded);
        proof {
            wait::extend(self.first@,prior,self.chronology(),self.start@,old(self).schedule(),self.schedule());
            supervision::retain_job_receipts(old(self).state(),old(self).chronology(),self.chronology());
        }
    }

    fn lost_child(error: &Error) -> bool { adapter!("lost_child") }

    fn no_such_process(error: &Error) -> bool { adapter!("no_such_process") }

    fn poll(&mut self, error: &Error) -> Result<Option<WaitStatus>,Error> {
        let pid = self.child.child_id();
        let result = wait::cleanup_probe(self.native.as_mut().unwrap(),pid as u32);
        self.phase = Ghost(match reap::probed(result) {
            Some(report) => Phase::Cleaned(*error,report),
            None => Phase::Terminate(*error),
        });
        proof {
            supervision::retain_job_receipts(old(self).state(),old(self).chronology(),self.chronology());
        }
        result
    }

    fn terminate(&mut self) -> Result<(),Error> {
        let ghost primary = self.phase@->Terminate_0;
        let id = self.child.child_id();
        let native = self.native.as_mut().unwrap();
        let ghost prior = native.chronology();
        let result = adapter!("terminate");
        proof { assert(forward::attempted(native.chronology(),prior,id,9)); }
        self.phase = Ghost(match result {
            Err(error) if !Self::gone(error) => Phase::Cleaned(primary,ChildCleanup::KillFailed(error)),
            _ => Phase::FinalWait(primary),
        });
        proof {
            wait::extend(self.first@,prior,self.chronology(),self.start@,old(self).schedule(),self.schedule());
            supervision::retain_job_receipts(old(self).state(),old(self).chronology(),self.chronology());
        }
        result
    }

    fn reap(&mut self) -> Result<WaitStatus,Error> {
        let pid = self.child.child_id();
        let result = wait::cleanup_reap(self.native.as_mut().unwrap(),pid as u32);
        self.phase = Ghost(Phase::Cleaned(self.phase@->FinalWait_0,reap::waited(result)));
        proof {
            supervision::retain_job_receipts(old(self).state(),old(self).chronology(),self.chronology());
        }
        result
    }
}

pub(super) fn admit<K: Kernel>(child: native_pipes::LinuxChild<Mask>, native: K, Ghost(group): Ghost<Group>)
    -> (r: LinuxChild<K>)
    requires child.closed_input(), child.pid() > 0, (child.identity(),child.pid()) == native.owner(), wake::guarded(&native),
        child.watched.members() == delivery::watched(), child.unrestored_stop is None,
    ensures r.consistent(), supervision::ready(r.state(),r.chronology()), r.handle() == child.process(),
        r.state().admission == (Admission { handle: child.identity(), first: native.chronology().len(), start: native.schedule(),
            pid: child.pid(), group, target: native.target(), peers: child.peers(), sigchld: native.disposition(17) }),
        r.watched() == child.watched, r.schedule() == native.schedule(), r.calling_mask() == native.blocked().members(),
        r.chronology() == native.chronology(),
        forall|signal:i32| !(#[trigger] supervision::witnessed_suspension(r.chronology(),r.state().admission,signal)),
{
    LinuxChild {
        child,
        first: Ghost(native.chronology().len()),
        start: Ghost(native.schedule()),
        native: Some(native),
        group: Ghost(group),
        phase: Ghost(Phase::Initial),
        pending: Ghost(None),
        job: Ghost(JobControl { stopped_by: None, requested: None }),
        suspended: Ghost(None),
    }
}

pub(super) fn pipe_error_for<K: Kernel>() -> (r: Error)
    ensures r == Error::ImplicitPipes, !LinuxChild::<K>::lost(r),
{ pipe_error() }

fn pipe_error() -> (r: Error)
    ensures r == Error::ImplicitPipes, r.os_errno() is None,
{ adapter!("pipe-error") }

pub(super) fn account<K: Kernel>(child: &mut LinuxChild<K>, shared: bool) -> (r: Completed<Error>)
    requires old(child).consistent(), supervision::ready(old(child).state(),old(child).chronology()),
        (old(child).state().admission.group is Shared) == shared,
    ensures final(child).consistent(), reap::completed::<LinuxChild<K>>(final(child).state().phase) == Some(r),
        final(child).state().admission == old(child).state().admission,
        supervision::accounted(final(child).state().admission,r,final(child).chronology(),
            final(child).schedule(),final(child).state().unrestored_stop),
        wake::prefix(old(child).chronology(), final(child).chronology()),
        old(child).chronology().len() < final(child).chronology().len(),
        r matches Err((_,ChildCleanup::Reaped(status))) ==> status == old(child).schedule().terminal,
        r matches Ok(status) ==> status == old(child).schedule().terminal
            && old(child).state().admission.pipes() == (false,false)
            && final(child).state().unrestored_stop is None,
        old(child).state().admission.pipes() != (false,false) ==> r is Err && r->Err_0.0 == Error::ImplicitPipes,
{
    supervision::account(child,shared,pipe_error)
}

// Start from the object returned by guarded stdio spawn. The process receipt
// selects the only Linux timeline on which this driver can consume a status.
pub(super) fn account_spawned<K: Kernel>(
    child: native_pipes::LinuxChild<Mask>, native: K, group: Group,
) -> (r: (LinuxChild<K>, Completed<Error>))
    requires child.closed_input(), child.pid() > 0, (child.identity(),child.pid()) == native.owner(), wake::guarded(&native),
        child.watched.members() == delivery::watched(), child.unrestored_stop is None,
    ensures r.0.consistent(), reap::completed::<LinuxChild<K>>(r.0.state().phase) == Some(r.1),
        supervision::accounted(r.0.state().admission,r.1,r.0.chronology(),r.0.schedule(),r.0.state().unrestored_stop),
        wake::prefix(native.chronology(),r.0.chronology()), native.chronology().len() < r.0.chronology().len(),
        r.0.state().admission ==
            (Admission { handle: child.identity(), first: native.chronology().len(), start: native.schedule(),
            pid: child.pid(), group, target: native.target(), peers: child.peers(), sigchld: native.disposition(17) }),
        r.1 matches Ok(status) ==> status == native.schedule().terminal && child.pipes() == (false,false),
        r.1 matches Err((_,ChildCleanup::Reaped(status))) ==> status == native.schedule().terminal,
{
    let mut owned = admit(child,native,Ghost(group));
    let result = account(&mut owned,group.shared());
    (owned,result)
}

}
