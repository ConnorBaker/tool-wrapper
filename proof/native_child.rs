//! Compose the shared supervision and cleanup protocol under Linux child contracts.

use crate::child::{self, WaitStatus};
use crate::group::Group;
use crate::native_delivery::{self as delivery, Mask, receive_signal};
use crate::native_forward::{self as forward, kill_process};
use crate::native_pipes;
use crate::native_stdio_guard::LaunchError;
use crate::native_stop::{self as stop, run_stop};
use crate::native_task::Current;
use crate::native_wait::{self as wait, Error};
use crate::signals::{SignalState, StopIo, UnrestoredStop};
use crate::supervision::{
    self, Admission, Delivery, DirectChild, Observations, Phase, SignalKind, Target,
};
use crate::wake::{self, Notice, Observation, Schedule, Scheduled, Timeline};
use vstd::prelude::*;

const ECHILD: i32 = 10;
const ESRCH: i32 = 3;
const SIGKILL: i32 = 9;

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
    phase: Ghost<Phase>,
    pending: Ghost<Option<(Delivery<i32>,bool)>>,
}

impl<K: Kernel> LinuxChild<K> {
    spec fn connected(&self) -> bool {
        &&& self.native is Some
        &&& wait::timed(self.first@,self.chronology(),self.start@,self.schedule())
        &&& wake::may_drain(self.first@,self.chronology()) || wake::undrained(self.start@,self.schedule())
        &&& self.child.closed_input() && self.child.owns_handle() && self.child.pid() > 0
        &&& (self.child.identity(),self.child.pid()) == self.native->Some_0.owner()
        &&& wake::guarded(&self.native->Some_0)
        &&& self.child.watched.members() == delivery::watched()
    }

    spec fn admitted(&self) -> bool {
        &&& self.connected()
        &&& self.child.unrestored_stop is Some ==> self.phase@ is Failed || self.phase@ is Lost || self.phase@ is Terminate
            || self.phase@ is FinalWait || self.phase@ is Cleaned
    }

    pub(super) closed spec fn handle(&self) -> native_pipes::Process { self.child.process() }

    pub(super) closed spec fn watched(&self) -> Mask { self.child.watched }

    pub(super) fn into_handle(self) -> (r: (native_pipes::LinuxChild<Mask>,K))
        requires self.consistent(),
        ensures r.0.peers() == self.state().admission.peers, r.0.closed_input(), r.0.owns_handle(),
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

    fn observe(&mut self, Ghost(next): Ghost<Observations<i32,Error>>)
        requires old(self).connected(), next.admission == old(self).state().admission,
            next.unrestored_stop == old(self).state().unrestored_stop,
            next.unrestored_stop is Some ==> next.phase is Failed || next.phase is Lost || next.phase is Terminate
                || next.phase is FinalWait || next.phase is Cleaned,
        ensures final(self).consistent(), final(self).state() == next,
            final(self).child == old(self).child, final(self).native == old(self).native,
    {
        self.phase = Ghost(next.phase);
        self.pending = Ghost(next.pending);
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
            phase: self.phase@, pending: self.pending@,
            unrestored_stop: self.stop_report(),
        }
    }

    closed spec fn consistent(&self) -> bool { self.admitted() }
    closed spec fn schedule(&self) -> Schedule { self.native->Some_0.schedule() }
    closed spec fn chronology(&self) -> Seq<Observation> { self.native->Some_0.chronology() }
    closed spec fn calling_mask(&self) -> ISet<i32> { self.native->Some_0.blocked().members() }
    open spec fn signal_number(signal: i32) -> i32 { signal }
    proof fn timed(&self) {}

    fn has_output_pipes(&self) -> bool { self.child.has_output_pipes() }

    fn wait(&mut self) -> Result<child::Child,Error> {
        let ghost start = self.state();
        proof { self.child.waiting_on(); }
        let mut waiter = wait::Waiter { kernel: self.native.take().unwrap() };
        let result = crate::waiting::poll(&mut waiter,&self.child.handle);
        self.native = Some(waiter.kernel);
        let ghost receipt = result;
        proof {
            wake::retain_dequeue(self.first@,old(self).chronology(),self.chronology());
            let log = self.chronology();
            let at = log.len() - 1;
            assert(log[at] == log.last());
            if receipt matches Ok(c) && !(c is Exited) {
                assert(supervision::owned_poll(log,at,start.admission));
            }
        }
        self.observe(Ghost(supervision::after_poll(start,result)));
        result
    }

    fn suspend(&mut self, signal: i32) -> Result<(),Error> {
        proof { crate::job::catchable(old(self).state().admission,old(self).chronology(),signal); }
        let native = self.native.take().unwrap();
        let (result, stopped) = run_stop(native, signal, &mut self.child.unrestored_stop);
        proof { crate::signals::stop_events(old(self).chronology(),stopped.native.chronology(),signal,stopped.phase()); }
        self.native = Some(stopped.native);
        proof { self.child.same_handle(&old(self).child); }
        let result = os_result(result);
        self.phase = Ghost(match result { Err(error) => Phase::failed(error), _ => Phase::Polled });
        proof { wake::retain_dequeue(self.first@,old(self).chronology(),self.chronology()); }
        result
    }

    fn receive(&mut self) -> Result<Notice<Delivery<i32>>,Error> {
        let ghost start = self.state();
        let ghost prior = self.chronology();
        let native = self.native.as_mut().unwrap();
        let ghost target = native.target();
        let receipt = receive_signal(native, &self.child.watched);
        proof {
            delivery::arrivals(prior,native.chronology(),delivery::request(target.abi(),self.child.watched),target,receipt);
            wake::retain_dequeue(self.first@,prior,native.chronology());
        }
        let result = os_result(receipt);
        self.observe(Ghost(supervision::after_receive(start,result)));
        result
    }

    fn forward(&mut self, target: Target, delivery: Delivery<i32>) {
        let pid = self.child.child_id().as_raw_pid();
        let native = self.native.as_mut().unwrap();
        let ghost prior = native.chronology();
        forward::native_forward(native,pid,target,delivery.signal);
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
            wake::retain_dequeue(self.first@,old(self).chronology(),self.chronology());
        }
    }

    fn lost_child(error: &Error) -> bool { raw_os_error(*error) == Some(ECHILD) }

    fn no_such_process(error: &Error) -> bool { raw_os_error(*error) == Some(ESRCH) }

    fn poll(&mut self) -> Result<Option<WaitStatus>,Error> {
        proof { self.child.waiting_on(); }
        let mut waiter = wait::Waiter { kernel: self.native.take().unwrap() };
        let result = crate::waiting::probe(&mut waiter,&self.child.handle);
        self.native = Some(waiter.kernel);
        self.phase = Ghost(if result == Ok(None) { Phase::Terminate } else { Phase::Cleaned });
        proof {
            wake::retain_dequeue(self.first@,old(self).chronology(),self.chronology());
        }
        result
    }

    fn terminate(&mut self) -> Result<(),Error> {
        let id = self.child.child_id().as_raw_pid();
        let native = self.native.as_mut().unwrap();
        let ghost prior = native.chronology();
        let result = os_result(kill_process(native, id, SIGKILL));
        proof { assert(forward::attempted(native.chronology(),prior,id,9)); }
        self.phase = Ghost(match result {
            Err(error) if error != Error::Os(ESRCH) => Phase::Cleaned,
            _ => Phase::FinalWait,
        });
        proof {
            wait::extend(self.first@,prior,self.chronology(),self.start@,old(self).schedule(),self.schedule());
            wake::retain_dequeue(self.first@,old(self).chronology(),self.chronology());
        }
        result
    }

    fn reap(&mut self) -> Result<WaitStatus,Error> {
        proof { self.child.waiting_on(); }
        let mut waiter = wait::Waiter { kernel: self.native.take().unwrap() };
        let result = crate::waiting::reap(&mut waiter,&self.child.handle);
        self.native = Some(waiter.kernel);
        self.phase = Ghost(Phase::Cleaned);
        proof {
            wake::retain_dequeue(self.first@,old(self).chronology(),self.chronology());
        }
        result
    }
}

pub(super) fn admit<K: Kernel>(child: native_pipes::LinuxChild<Mask>, native: K, Ghost(group): Ghost<Group>)
    -> (r: LinuxChild<K>)
    requires child.closed_input(), child.owns_handle(), child.pid() > 0, (child.identity(),child.pid()) == native.owner(), wake::guarded(&native),
        child.watched.members() == delivery::watched(), child.unrestored_stop is None,
    ensures r.consistent(), supervision::ready(r.state(),r.chronology()), r.handle() == child.process(),
        r.state().admission == (Admission { handle: child.identity(), first: native.chronology().len(), start: native.schedule(),
            pid: child.pid(), group, target: native.target(), peers: child.peers(), sigchld: native.disposition(17) }),
        r.watched() == child.watched, r.schedule() == native.schedule(), r.calling_mask() == native.blocked().members(),
        r.chronology() == native.chronology(),
{
    LinuxChild {
        child,
        first: Ghost(native.chronology().len()),
        start: Ghost(native.schedule()),
        native: Some(native),
        group: Ghost(group),
        phase: Ghost(Phase::Initial),
        pending: Ghost(None),
    }
}

pub(super) fn pipe_error() -> (r: Error)
    ensures r == Error::ImplicitPipes, r != Error::Os(10), r.os_errno() is None,
{ Error::ImplicitPipes }

}
