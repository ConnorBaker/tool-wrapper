//! An invocation has one caller and uses one linked Linux ABI.

use crate::native_commit::Abi;
use crate::native_fcntl::Target;
use vstd::prelude::*;

verus! {

#[cfg(target_arch = "aarch64")]
pub(super) const HOST: Abi = Abi::Arm;
#[cfg(target_arch = "x86_64")]
pub(super) const HOST: Abi = Abi::X86;

pub(super) open spec fn linked(musl:bool) -> Target {
    if musl { Target::Musl(HOST) } else { Target::Gnu(HOST) }
}

// An index for one calling thread during a launch. Independent calls can
// use different indices. The child handle's birth and PID are separate.
pub(super) trait Execution {
    spec fn pid() -> i32;
    spec fn tid() -> i32;
    spec fn musl() -> bool;
    proof fn live() ensures Self::pid() > 0, Self::tid() > 0;
}

pub(super) trait Participant {
    type Task: Execution;
}

pub(super) open spec fn matches_target<K:Participant>(target:Target,musl:bool) -> bool {
    target == linked(musl) && K::Task::musl() == musl
}

pub(super) trait Current {
    spec fn target(&self) -> Target;
    spec fn caller(&self) -> i32;
    spec fn caller_tid(&self) -> i32;
}

impl<K:Participant + ?Sized> Current for K {
    open spec fn target(&self) -> Target { linked(K::Task::musl()) }
    open spec fn caller(&self) -> i32 { K::Task::pid() }
    open spec fn caller_tid(&self) -> i32 { K::Task::tid() }
}

}
