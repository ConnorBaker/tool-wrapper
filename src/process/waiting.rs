//! Request and interpret wait observations for the owned child.

use super::child::{self, Child};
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
pub(super) fn wait<#[cfg(verus_keep_ghost)] K: wait::Kernel>(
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
