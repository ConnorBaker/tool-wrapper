//! Request and interpret wait observations for the owned child.

use super::child::{self, Child, WaitStatus};
#[cfg(verus_keep_ghost)]
use crate::native_wait as wait;
#[cfg(verus_keep_ghost)]
use crate::native_wait::Error;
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
#[cfg(not(verus_keep_ghost))]
use std::io::Error;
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

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires bound(child,old(io).owner()),
    ensures observed(old(io),final(io),request),
        r == child::interpreted(std_child::pid(child),
            from_os(wait::receipt(wait::last_wait(final(io).chronology())))),
))]
fn wait<#[cfg(verus_keep_ghost)] K: wait::Kernel>(
    #[cfg(verus_keep_ghost)] io: &mut K,
    child: &StdChild,
    request: Request,
) -> Result<Child, Error> {
    let pid = Pid::from_child(child);
    #[cfg(verus_keep_ghost)]
    let attempts = &mut verus_exec_expr!(Ghost(Seq::empty()));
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
    #[cfg(verus_keep_ghost)]
    let report = io.waited(child, request, report, *attempts);
    child::poll(pid.as_raw_pid(), report)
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
    pub(super) open spec fn observed<F: Timeline>(before: &F, after: &F, request: Request) -> bool {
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

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires bound(owned,old(io).owner()),
    ensures ({
        let before = old(io);
        let after = *final(io);
        let log = after.chronology();
        let last = wait::last_wait(log);
        &&& observed(before,&after,Request::Events)
        &&& r == child::interpreted(std_child::pid(owned),from_os(wait::receipt(last)))
        &&& super::supervision::outside_stop(before.chronology(),log)
        &&& super::supervision::wait_timing(before.schedule(),after.schedule(),r)
        &&& r matches Ok(Child::Exited(status)) ==>
            wait::consumed(last,before.owner(),SUPERVISE_FLAGS,status) && wait::reaped_at(log,after.schedule(),status)
    }),
))]
pub(super) fn poll<#[cfg(verus_keep_ghost)] K: wait::Kernel>(
    #[cfg(verus_keep_ghost)] io: &mut K,
    owned: &StdChild,
) -> Result<Child, Error> {
    with_actor!(io, wait(owned, Request::Events))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires bound(owned,old(io).owner()),
    ensures ({
        let before = old(io);
        let after = *final(io);
        let log = after.chronology();
        let last = wait::last_wait(log);
        &&& observed(before,&after,Request::Probe) && wait::valid_poll(last)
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
pub(super) fn probe<#[cfg(verus_keep_ghost)] K: wait::Kernel>(
    #[cfg(verus_keep_ghost)] io: &mut K,
    owned: &StdChild,
) -> Result<Option<WaitStatus>, Error> {
    Ok(match with_actor!(io, wait(owned, Request::Probe))? {
        Child::Exited(status) => Some(status),
        _ => None,
    })
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires bound(child,old(io).owner()),
    ensures ({
        let before = old(io);
        let after = *final(io);
        let log = after.chronology();
        &&& after.owner() == before.owner()
        &&& wake::same_configuration(before,&after)
        &&& wake::undrained(before.schedule(),after.schedule())
        &&& wait::reaping(before.chronology(),log,before.owner())
        &&& wait::timed(before.chronology().len(),log,before.schedule(),after.schedule())
        &&& log.last() is Wait
        &&& r matches Ok(s) ==> wait::reaped_at(log,after.schedule(),s)
            && wait::consumed(wait::last_wait(log),before.owner(),0,s)
        &&& r matches Err(e) ==> wait::failed_at(log,after.schedule(),e)
    }),
))]
pub(super) fn reap<#[cfg(verus_keep_ghost)] K: wait::Kernel>(
    #[cfg(verus_keep_ghost)] io: &mut K,
    child: &StdChild,
) -> Result<WaitStatus, Error> {
    proof_decl! {
        let ghost initial = *old(io);
        let ghost start = initial.chronology();
        let ghost boot = initial.schedule();
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            initial == *old(io), start == initial.chronology(), boot == initial.schedule(),
            io.owner() == initial.owner(), bound(child,initial.owner()),
            wait::timed(start.len(),io.chronology(),boot,io.schedule()),
            wait::retiring(start,io.chronology(),initial.owner(),io.chronology().len() as int),
            wake::undrained(boot,io.schedule()), wake::prefix(start,io.chronology()),
            wake::same_configuration(&initial,io),
        decreases io.schedule().to_exit(),
    ))]
    loop {
        proof_decl! { let ghost before = *io; }
        let result = with_actor!(io, wait(child, Request::Reap));
        proof! {
            let after = *io;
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
            match result {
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
        if let Child::Exited(status) = result? {
            return Ok(status);
        }
        proof! { assert(wait::continues(wait::last_wait(io.chronology()))); }
    }
}
