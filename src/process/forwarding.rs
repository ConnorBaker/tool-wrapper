//! Select the permitted signal recipient before crossing the system boundary.

use super::supervision::Target;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

proof_trait! {
    trait Sender {
        spec {
            spec fn pid(child: Self::Pid) -> i32;
            spec fn attempted(before: &Self, after: &Self, address: i32, signal: Self::Signal) -> bool;
        }

        type Pid: Copy;
        type Signal;

        fn raw_pid(child: Self::Pid) -> (r: i32) {
            ensures r == Self::pid(child),
        }

        fn process(&mut self, child: Self::Pid, signal: Self::Signal) -> (r: ()) {
            requires Self::pid(child) > 0,
            ensures Self::attempted(old(self),final(self),Self::pid(child),signal),
        }

        fn group(&mut self, child: Self::Pid, signal: Self::Signal) -> (r: ()) {
            requires Self::pid(child) > 1,
            ensures Self::attempted(old(self),final(self),(-Self::pid(child)) as i32,signal),
        }
    }
}

verus! {
    // Linux reserves 0 and -1 for sets other than the requested process group.
    pub(super) open spec fn address(pid: i32, target: Target) -> Option<i32> {
        match target {
            Target::Process => Some(pid),
            Target::Group => if pid > 1 { Some((-pid) as i32) } else { None },
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires S::pid(child) > 0,
    ensures match address(S::pid(child), target) {
        Some(to) => S::attempted(old(sender),final(sender),to,signal),
        None => *final(sender) == *old(sender),
    },
))]
pub(super) fn send<S: Sender>(sender: &mut S, child: S::Pid, target: Target, signal: S::Signal) {
    match target {
        Target::Process => sender.process(child, signal),
        Target::Group if S::raw_pid(child) != 1 => sender.group(child, signal),
        Target::Group => (),
    }
}
