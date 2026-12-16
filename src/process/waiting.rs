//! Reap the owned child at its first terminal report or hard wait error.

use super::child::{WaitError, WaitStatus};
use super::reap;
#[cfg(verus_keep_ghost)]
use crate::child::{self, Child};
#[cfg(verus_keep_ghost)]
use crate::native_wait as wait;
#[cfg(verus_keep_ghost)]
use crate::supervision::{Slot, current, from_os};
#[cfg(verus_keep_ghost)]
use crate::wake::{self, Scheduled, Timeline};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

proof_trait! {
    trait BlockingWait {
        spec {
            type Frame: Timeline;
            spec fn timeline(&self) -> Self::Frame;
            spec fn pid(child: Self::Pid) -> i32;
        }

        type Error: WaitError;
        type Pid: Copy;

        fn raw(child: Self::Pid) -> (r: i32) {
            ensures r == Self::pid(child),
        }

        fn blocking(&mut self, child: Self::Pid) -> (r: Result<Option<(i32, i32)>, Self::Error>) {
            requires Self::pid(child) > 0, Self::pid(child) == old(self).timeline().owner().1,
            ensures ({
                let before = old(self).timeline();
                let after = final(self).timeline();
                &&& after.owner() == before.owner()
                &&& wake::same_configuration(&before,&after)
                &&& wake::undrained(before.schedule(),after.schedule())
                &&& wait::complete(before.chronology(),after.chronology(),before.owner(),0)
                &&& wait::timed(before.chronology().len(),after.chronology(),before.schedule(),after.schedule())
                &&& after.chronology().last() is Wait
                &&& r == from_os(wait::receipt(wait::last_wait(after.chronology())))
                &&& r != Ok(None)
            }),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires S::pid(child) > 0, S::pid(child) == old(io).timeline().owner().1,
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
        &&& forall|slot:Slot| #[trigger] current(log,before.chronology().len()-1,slot)
        &&& r matches Ok(s) ==> wait::reaped_at(log,after.schedule(),s)
            && wait::consumed(wait::last_wait(log),before.owner(),0,s)
        &&& r matches Err(e) ==> wait::failed_at(log,after.schedule(),e)
    }),
))]
pub(super) fn reap<S: BlockingWait>(io: &mut S, child: S::Pid) -> Result<WaitStatus, S::Error> {
    let pid = S::raw(child);
    proof_decl! {
        let ghost initial = old(io).timeline();
        let ghost start = initial.chronology();
        let ghost boot = initial.schedule();
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            initial == old(io).timeline(), start == initial.chronology(), boot == initial.schedule(),
            io.timeline().owner() == initial.owner(), pid == S::pid(child), pid == initial.owner().1, pid > 0,
            wait::timed(start.len(),io.timeline().chronology(),boot,io.timeline().schedule()),
            wait::retiring(start,io.timeline().chronology(),initial.owner(),io.timeline().chronology().len() as int),
            wake::undrained(boot,io.timeline().schedule()), wake::prefix(start,io.timeline().chronology()),
            wake::same_configuration(&initial,&io.timeline()),
        decreases io.timeline().schedule().to_exit(),
    ))]
    loop {
        proof_decl! { let ghost before = io.timeline(); }
        let result = io.blocking(child);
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
