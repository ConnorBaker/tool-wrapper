//! Actual std spawn and Rustix child identity at the dependency boundary.

use rustix::process::Pid;
use std::{
    io,
    process::{Child, ChildStderr, ChildStdin, ChildStdout, Command},
};
use vstd::prelude::*;

use crate::std_command::{callbacks, errno, process_group};

verus! {
#[verus::trusted]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExChild(Child);

#[verus::trusted]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExStdin(ChildStdin);

#[verus::trusted]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExStdout(ChildStdout);

#[verus::trusted]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExStderr(ChildStderr);

#[verus::trusted]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExPid(Pid);

#[verus::trusted]
pub uninterp spec fn number(pid: Pid) -> i32;
#[verus::trusted]
pub uninterp spec fn pid(child: &Child) -> i32;

#[verus::trusted]
pub uninterp spec fn pipes(child: &Child) -> (Option<i32>,Option<i32>,Option<i32>);
#[verus::trusted]
pub(super) uninterp spec fn input_fd(input: ChildStdin) -> i32;

#[verus::trusted]
pub(super) open spec fn input_slot(input: Option<ChildStdin>) -> Option<i32> {
    match input { Some(writer) => Some(input_fd(writer)), None => None }
}

// The request belongs to this returned handle. Child preparation and
// dispatch can terminate early, which is a separate channel observation.
#[verus::trusted]
pub uninterp spec fn launch_configuration(child: &Child) -> (Option<i32>,Seq<int>);

#[verus::trusted]
pub open spec fn spawned_from(child: &Child, command: &Command) -> bool {
    launch_configuration(child) == (process_group(command),callbacks(command))
}

// The ordinary pinned Linux path applies to a registered command without
// the optional pidfd transport. A pre-channel rejection is observed as None.
#[verus::trusted]
pub(super) uninterp spec fn creates_pidfd(command: &Command) -> bool;

#[verus::trusted]
pub(super) open spec fn ordinary_fork(command: &Command) -> bool {
    callbacks(command).len() > 0 && !creates_pidfd(command)
}

#[verus::trusted]
pub(super) uninterp spec fn spawn_count(command: &Command) -> nat;
// One raw birth identity and the ordered private socketpair endpoints.
#[verus::trusted]
pub(super) type ForkPoint = ((int,i32),(i32,i32));
#[verus::trusted]
pub(super) uninterp spec fn last_fork(command: &Command) -> Option<(ForkPoint,Option<i32>)>;
#[verus::trusted]
pub(super) uninterp spec fn fork_point(child: &Child) -> Option<ForkPoint>;

#[verus::trusted]
pub closed spec fn observed_spawn(before: &Command, after: &Command, reply: io::Result<Child>) -> bool {
    &&& spawn_count(after) == spawn_count(before) + 1
    &&& ordinary_fork(before) ==> match reply {
        Ok(child) => fork_point(&child) matches Some(point) && point.0.1 == pid(&child)
            && last_fork(after) == Some((point,None)),
        // A returned error after birth follows an errno packet and a
        // successful wait operation. A failure before birth has no such pair.
        Err(error) => last_fork(after) matches Some((_,packet)) ==> packet is Some && packet == errno(&error),
    }
}

#[verus::trusted]
pub assume_specification[Command::spawn](command: &mut Command) -> (r: io::Result<Child>)
    ensures r matches Ok(child) ==> pid(&child) > 0 && spawned_from(&child,old(command)),
        observed_spawn(old(command),final(command),r),
        callbacks(final(command)) == callbacks(old(command)),
        process_group(final(command)) == process_group(old(command));

#[verus::trusted]
pub assume_specification[Pid::from_child](child: &Child) -> (r: Pid)
    ensures number(r) == pid(child);

#[verus::trusted]
pub assume_specification[Pid::as_raw_pid](pid: Pid) -> (r: i32)
    ensures r == number(pid);

// Rust consumes the owner. The actor supplies the descriptor-close effect.
#[verus::trusted]
pub assume_specification<T>[std::mem::drop](value: T);
}
