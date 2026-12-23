//! Actual std spawn and Rustix child identity at the dependency boundary.

use rustix::process::Pid;
use std::{
    io,
    process::{Child, ChildStderr, ChildStdin, ChildStdout, Command},
};
use vstd::prelude::*;

use crate::std_command::{self, callbacks, errno, process_group};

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
pub uninterp spec fn creates_pidfd(command: &Command) -> bool;

#[verus::trusted]
pub open spec fn ordinary_fork(command: &Command) -> bool {
    callbacks(command).len() > 0 && !creates_pidfd(command)
}

// One raw birth identity and the ordered private socketpair endpoints.
#[verus::trusted]
pub type ForkPoint = ((int,i32),(i32,i32));
// Ghost observation of this invocation, including pre-fork errors. The
// command does not retain a second copy of the response at runtime.
#[verus::trusted]
pub uninterp spec fn last_spawn(command: &Command) -> (nat,io::Result<Child>,Option<(ForkPoint,Option<i32>)>);
#[verus::trusted]
pub uninterp spec fn fork_point(child: &Child) -> Option<ForkPoint>;

#[verus::trusted]
pub open spec fn observed_spawn(before: &Command, after: &Command, reply: io::Result<Child>) -> bool {
    let (ordinal,returned,fork) = last_spawn(after);
    &&& ordinal == last_spawn(before).0 + 1 && returned == reply
    &&& reply matches Ok(child) ==> pid(&child) > 0 && spawned_from(&child,before)
    &&& std_command::program(after) == std_command::program(before)
    &&& std_command::first(after) == std_command::first(before)
    &&& std_command::tail(after) == std_command::tail(before)
    &&& callbacks(after) == callbacks(before) && process_group(after) == process_group(before)
    &&& ordinary_fork(before) ==> match reply {
        Ok(child) => fork_point(&child) matches Some(point) && point.0.1 == pid(&child)
            && fork == Some((point,None)),
        // A returned error after birth follows an errno packet and a
        // successful wait operation. A failure before birth has no such pair.
        Err(error) => fork matches Some((_,packet)) ==> packet is Some && packet == errno(&error),
    }
}

#[verus::trusted]
pub assume_specification[Command::spawn](command: &mut Command) -> (r: io::Result<Child>)
    ensures observed_spawn(old(command),final(command),r);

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
