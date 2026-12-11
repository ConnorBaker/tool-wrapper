//! The pinned libc process-group number read, including the returning error branches.

use crate::native_commit::{Abi, Call, Reply, unchanged_slots};
use crate::native_fcntl::Target;
use crate::native_stdio_guard;
use vstd::prelude::*;

macro_rules! pinned {
    ($name:literal) => {
        include!(concat!(env!("NATIVE_GETPGRP"), "/", $name, ".rs"))
    };
}

verus! {

pub(super) open spec fn call(target: Target) -> Call {
    match target {
        Target::Gnu(Abi::X86) => Call::GetProcessGroup(111,None),
        Target::Gnu(Abi::Arm) | Target::Musl(Abi::Arm) => Call::GetProcessGroup(155,Some(0i32)),
        Target::Musl(Abi::X86) => Call::GetProcessGroup(121,Some(0i32)),
    }
}

pub(super) open spec fn reply(raw: i64) -> Reply {
    if raw < 0 { Reply::Error((-(raw as int)) as i32) }
    else { Reply::ProcessGroup(raw as i32) }
}

pub(super) open spec fn value(target: Target, answer: Reply) -> i32 {
    match answer {
        Reply::ProcessGroup(number) => number,
        Reply::Error(_) if target == Target::Gnu(Abi::Arm) => -1i32,
        Reply::Error(errno) => (-(errno as int)) as i32,
        _ => -1i32,
    }
}

pub(super) open spec fn observed<K: Kernel>(before: &K, after: &K, result: i32) -> bool {
    let answer = after.history().last().1;
    &&& after.history() == before.history().push((call(before.target()),answer))
    &&& match answer {
        Reply::ProcessGroup(number) => number >= 0,
        Reply::Error(errno) => 0 < errno <= 4095,
        _ => false,
    }
    &&& unchanged_slots(before,after)
    &&& result == value(before.target(),answer)
}

pub(super) trait Kernel: native_stdio_guard::Linux {
    fn group_word(&mut self, opcode: u32, pid: Option<i32>) -> (raw: i64)
        requires Call::GetProcessGroup(opcode,pid) == call(old(self).target()),
        ensures -4095 <= raw <= i32::MAX,
            final(self).history() == old(self).history().push((call(old(self).target()),reply(raw))),
            unchanged_slots(old(self),final(self)),
            final(self).target() == old(self).target(),
            final(self).checks_ub() == old(self).checks_ub(),
            final(self).pipe_history() == old(self).pipe_history();
}

fn words(target: Target) -> (words: (u32,Option<i32>))
    ensures Call::GetProcessGroup(words.0,words.1) == call(target),
{
    match target {
        Target::Gnu(Abi::Arm) => pinned!("gnu-arm-request"),
        Target::Gnu(Abi::X86) => pinned!("gnu-x86-request"),
        Target::Musl(Abi::Arm) => pinned!("musl-arm-request"),
        Target::Musl(Abi::X86) => pinned!("musl-x86-request"),
    }
}

fn finish(target: Target, raw: i64) -> (number: i32)
    requires -4095 <= raw <= i32::MAX,
    ensures number == value(target,reply(raw)),
{
    match target {
        Target::Gnu(Abi::Arm) => {
            proof {
                assert(((raw as u64) >= 0xfffffffffffff001u64) == (raw < 0)) by (bit_vector)
                    requires -4095i64 <= raw <= i32::MAX as i64;
            }
            pinned!("gnu-arm-reply")
        },
        Target::Gnu(Abi::X86) => pinned!("gnu-x86-reply"),
        Target::Musl(_) => pinned!("musl-reply"),
    }
}

pub(super) fn getpgrp<K: Kernel>(io: &mut K) -> (number: i32)
    ensures observed(old(io),final(io),number),
        final(io).target() == old(io).target(),
        final(io).checks_ub() == old(io).checks_ub(),
        final(io).pipe_history() == old(io).pipe_history(),
{
    let target = io.open_target();
    let (opcode,pid) = words(target);
    finish(target,io.group_word(opcode,pid))
}

}
