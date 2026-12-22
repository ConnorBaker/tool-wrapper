//! Request and interpret wait observations for the owned child.

use super::child::{self, Child, WaitError, WaitStatus};
use super::reap;
#[cfg(verus_keep_ghost)]
use crate::native_wait as wait;
#[cfg(verus_keep_ghost)]
use crate::supervision::from_os;
#[cfg(verus_keep_ghost)]
use crate::wake::{self, Observation, Scheduled, Timeline};
#[cfg(verus_keep_ghost)]
use crate::{std_child, std_wait};
use rustix::{
    io::retry_on_intr,
    process::{Pid, WaitOptions, waitpid},
};
use std::{io, process::Child as StdChild};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(super) const SUPERVISE_FLAGS: u32 = 1 | 2 | 8;

verus! {
    pub(super) proof fn supervise_flags_abi()
        ensures SUPERVISE_FLAGS == 11,
    { assert(SUPERVISE_FLAGS == 11) by(compute); }
}

#[derive(Clone, Copy)]
pub(super) enum Request {
    Events,
    Probe,
    Reap,
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires f.requires(()),
    ensures std_wait::decisive(final(attempts)@,r),
        forall|i:int| 0 <= i < final(attempts)@.len() ==> f.ensures((), #[trigger] final(attempts)@[i]),
))]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
fn retry_wait<T, F: Fn() -> rustix::io::Result<T>>(
    f: F,
    #[cfg(verus_keep_ghost)] attempts: &mut Ghost<Seq<rustix::io::Result<T>>>,
) -> rustix::io::Result<T> {
    retry_on_intr(f)
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires std_child::number(pid) == std_child::pid(child),
    ensures std_wait::observed(std_child::pid(child), request.bits(), request.retries(), final(attempts)@, r),
))]
pub(super) fn wait_native(
    pid: Pid,
    request: Request,
    #[cfg(verus_keep_ghost)] child: &StdChild,
    #[cfg(verus_keep_ghost)] attempts: &mut Ghost<Seq<std_wait::Reply>>,
) -> io::Result<Option<(i32, i32)>> {
    let options = WaitOptions::from_bits_retain(request.flags());
    let call = verus_exec_expr!(
        move || -> (r: std_wait::Reply)
            ensures std_wait::returned_wait(Some(std_child::number(pid)), std_wait::bits(options), r),
        { waitpid(Some(pid), options) }
    );
    let reply = if request.retry() {
        retry_wait(
            call,
            #[cfg(verus_keep_ghost)]
            attempts,
        )
    } else {
        let answer = call();
        proof! { *attempts = Ghost(seq![answer]); }
        answer
    };
    let report = match reply {
        Ok(Some((actual, status))) => Ok(Some((actual.as_raw_pid(), status.as_raw()))),
        Ok(None) => Ok(None),
        Err(error) => Err(io::Error::from(error)),
    };
    proof! { assert(std_wait::reports(reply, report)); }
    report
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Request {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(bits), open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.bits()))]
    pub(super) fn flags(self) -> u32 {
        match self {
            Self::Events => SUPERVISE_FLAGS,
            Self::Probe => 1,
            Self::Reap => 0,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(retries), open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.retries()))]
    pub(super) fn retry(self) -> bool {
        !matches!(self, Self::Probe)
    }
}

verus! {
    pub(super) open spec fn observed<F: Timeline, E: WaitError>(before: &F, after: &F,
        request: Request, r: Result<Option<(i32, i32)>, E>) -> bool {
        let log = after.chronology();
        let entry = before.chronology();
        let last = wait::last_wait(log);
        &&& after.owner() == before.owner()
        &&& wake::same_configuration(before,after)
        &&& wake::undrained(before.schedule(),after.schedule())
        &&& log.len() > entry.len() && log.last() is Wait
        &&& wake::prefix(entry,log)
        &&& last.owner == before.owner() && last.flags == request.bits()
        &&& wait::sample(before.schedule(),after.schedule(),last)
        &&& wait::timed(entry.len(),log,before.schedule(),after.schedule())
        &&& r == from_os(wait::receipt(last))
        &&& if request.retries() { wait::complete(entry,log,before.owner(),request.bits()) }
            else { log == entry.push(Observation::Wait(last)) }
    }
}

verus! {
    pub(super) open spec fn bound(child:&StdChild,birth:(int,i32)) -> bool {
        &&& std_child::pid(child) == birth.1 && birth.1 > 0
        &&& std_child::fork_point(child) matches Some((owner,_)) && owner == birth
    }
}

proof_trait! {
    trait WaitIo {
        spec {
            type Frame: Timeline;
            spec fn timeline(&self) -> Self::Frame;
        }

        type Error: WaitError;
        fn wait(&mut self, pid:Pid, request:Request, #[cfg(verus_keep_ghost)] child:&StdChild)
            -> (r: Result<Option<(i32, i32)>, Self::Error>) {
            requires bound(child,old(self).timeline().owner()), std_child::number(pid) == std_child::pid(child),
            ensures observed(&old(self).timeline(),&final(self).timeline(),request,r),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires bound(owned,old(io).timeline().owner()),
    ensures ({
        let before = old(io).timeline();
        let after = final(io).timeline();
        let log = after.chronology();
        let last = wait::last_wait(log);
        &&& after.owner() == before.owner()
        &&& wake::same_configuration(&before,&after)
        &&& wake::undrained(before.schedule(),after.schedule())
        &&& wake::prefix(before.chronology(),log) && log.len() > before.chronology().len() && log.last() is Wait
        &&& wait::complete(before.chronology(),log,before.owner(),SUPERVISE_FLAGS)
        &&& wait::timed(before.chronology().len(),log,before.schedule(),after.schedule())
        &&& last.owner == before.owner() && last.flags == SUPERVISE_FLAGS
        &&& wait::sample(before.schedule(),after.schedule(),last)
        &&& r == child::interpreted(std_child::pid(owned),from_os(wait::receipt(last)))
        &&& super::supervision::outside_stop(before.chronology(),log)
        &&& super::supervision::wait_timing(before.schedule(),after.schedule(),r)
        &&& r matches Ok(Child::Exited(status)) ==>
            wait::consumed(last,before.owner(),SUPERVISE_FLAGS,status) && wait::reaped_at(log,after.schedule(),status)
    }),
))]
pub(super) fn poll<S: WaitIo>(io: &mut S, owned: &StdChild) -> Result<Child, S::Error> {
    let pid = Pid::from_child(owned);
    child::poll(
        pid.as_raw_pid(),
        io.wait(
            pid,
            Request::Events,
            #[cfg(verus_keep_ghost)]
            owned,
        ),
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires bound(owned,old(io).timeline().owner()),
    ensures ({
        let before = old(io).timeline();
        let after = final(io).timeline();
        let log = after.chronology();
        let last = wait::last_wait(log);
        &&& after.owner() == before.owner()
        &&& wake::same_configuration(&before,&after)
        &&& wake::undrained(before.schedule(),after.schedule())
        &&& log == before.chronology().push(Observation::Wait(last))
        &&& last.owner == before.owner() && last.flags == 1 && wait::valid_poll(last)
        &&& wait::timed(before.chronology().len(),log,before.schedule(),after.schedule())
        &&& r matches Err(error) ==> wait::failed_at(log,after.schedule(),error)
        &&& r matches Ok(Some(status)) ==> wait::reaped_at(log,after.schedule(),status)
            && wait::consumed(last,before.owner(),1,status)
        &&& r == match child::interpreted(std_child::pid(owned),from_os(wait::receipt(last))) {
            Ok(Child::Exited(status)) => Ok(Some(status)),
            Ok(_) => Ok(None),
            Err(error) => Err(error),
        }
    }),
))]
pub(super) fn probe<S: WaitIo>(
    io: &mut S,
    owned: &StdChild,
) -> Result<Option<WaitStatus>, S::Error> {
    let pid = Pid::from_child(owned);
    reap::terminal(
        pid.as_raw_pid(),
        io.wait(
            pid,
            Request::Probe,
            #[cfg(verus_keep_ghost)]
            owned,
        ),
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires bound(child,old(io).timeline().owner()),
    ensures ({
        let before = old(io).timeline();
        let after = final(io).timeline();
        let log = after.chronology();
        &&& after.owner() == before.owner()
        &&& wake::same_configuration(&before,&after)
        &&& wake::undrained(before.schedule(),after.schedule())
        &&& wait::reaping(before.chronology(),log,before.owner())
        &&& wait::timed(before.chronology().len(),log,before.schedule(),after.schedule())
        &&& log.last() is Wait
        &&& r matches Ok(s) ==> wait::reaped_at(log,after.schedule(),s)
            && wait::consumed(wait::last_wait(log),before.owner(),0,s)
        &&& r matches Err(e) ==> wait::failed_at(log,after.schedule(),e)
    }),
))]
pub(super) fn reap<S: WaitIo>(io: &mut S, child: &StdChild) -> Result<WaitStatus, S::Error> {
    let target = Pid::from_child(child);
    let pid = target.as_raw_pid();
    proof_decl! {
        let ghost initial = old(io).timeline();
        let ghost start = initial.chronology();
        let ghost boot = initial.schedule();
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            initial == old(io).timeline(), start == initial.chronology(), boot == initial.schedule(),
            io.timeline().owner() == initial.owner(), bound(child,initial.owner()),
            pid == initial.owner().1, std_child::number(target) == pid,
            wait::timed(start.len(),io.timeline().chronology(),boot,io.timeline().schedule()),
            wait::retiring(start,io.timeline().chronology(),initial.owner(),io.timeline().chronology().len() as int),
            wake::undrained(boot,io.timeline().schedule()), wake::prefix(start,io.timeline().chronology()),
            wake::same_configuration(&initial,&io.timeline()),
        decreases io.timeline().schedule().to_exit(),
    ))]
    loop {
        proof_decl! { let ghost before = io.timeline(); }
        let result = io.wait(
            target,
            Request::Reap,
            #[cfg(verus_keep_ghost)]
            child,
        );
        proof! {
            let after = io.timeline();
            let log = after.chronology();
            let last = wait::last_wait(log);
            wait::carry(start,before.chronology(),log,after.owner());
            wait::extend(start.len(),before.chronology(),log,boot,before.schedule(),after.schedule());
            wake::undrained_chain(boot,before.schedule(),after.schedule());
            assert(log[log.len()-1] == log.last());
            assert(wait::eligible(after.schedule(),last));
            assert(wait::valid_poll(last));
            assert(last.owner == initial.owner() && last.flags == 0);
            wait::poll_abi();
            assert(last.raw != -4);
            match child::interpreted(pid,result) {
                Ok(Child::Exited(status)) => {
                    assert(wait::consumed(last,initial.owner(),0,status));
                    assert(wait::reaped_at(log,after.schedule(),status));
                    assert(!wait::continues(last));
                },
                Err(error) => {
                    assert(wait::failed_at(log,after.schedule(),error));
                    assert(!wait::continues(last));
                },
                _ => assert(wait::continues(last)),
            }
        }
        if let Some(status) = reap::terminal(pid, result)? {
            return Ok(status);
        }
        proof! { assert(wait::continues(wait::last_wait(io.timeline().chronology()))); }
    }
}
