//! Native contracts for group selection and the command's group request.

use crate::group::Group;
use crate::native_commit::{
    self, Abi, Call, Reply, borrowed, current_slots, retains, unchanged_slots,
};
use crate::native_fcntl::Target;
use crate::native_invocation::Running;
use crate::native_pipes::{Command, Linux, device_opened};
use crate::native_stdio_guard::retired;
use crate::native_task::Current;
use crate::{
    installed_open::{convert, description, slot},
    std_terminal,
};
use std::{fs::File, io, os::fd::AsRawFd};
use vstd::prelude::*;

verus! {

pub(super) open spec fn tty_ioc(target:Target, fd:i32) -> Call {
    Call::ForegroundGroup(if target.abi() is Arm { 29 } else { 16 },fd,21519)
}

pub(super) open spec fn positive_group(reply:Reply) -> Option<i32> {
    match reply {
        Reply::ProcessGroup(group) if group > 0 => Some(group),
        _ => None,
    }
}

pub(super) open spec fn kept<K:Linux>(before:&K, after:&K) -> bool {
    &&& retains(before,after)
    &&& after.checks_ub() == before.checks_ub()
    &&& after.pipe_history() == before.pipe_history()
}

// A query records one native call, including the actual reply even if it
// only contributes a Boolean to the forwarding decision.
pub(super) open spec fn answer(event:(Call,Reply), call:Call) -> bool {
    &&& event.0 == call
    &&& match event.1 {
        Reply::ProcessGroup(pgid) => pgid >= 0,
        Reply::Error(errno) => 0 < errno <= 4095,
        _ => false,
    }
}

pub(super) open spec fn query(target:Target, event:(Call,Reply), fd:i32) -> bool {
    answer(event,tty_ioc(target,fd))
}

pub(super) open spec fn read_only<K:Linux>(before:&K, after:&K) -> bool {
    kept(before,after) && unchanged_slots(before,after)
}

pub(super) broadcast proof fn join_queries<K:Linux>(a:&K, b:&K, c:&K)
    requires #[trigger] read_only(a,b), #[trigger] read_only(b,c),
    ensures read_only(a,c),
{
    native_commit::retain(a,b,c);
    native_commit::frame_slots(a,b,c);
}

pub(super) open spec fn foreground_read<K:Linux>(before:&K, after:&K, fd:i32, result:Option<i32>) -> bool {
    let event = after.history().last();
    &&& read_only(before,after)
    &&& after.history() == before.history().push(event)
    &&& query(before.target(),event,fd)
    &&& result == positive_group(event.1)
}

pub(super) open spec fn tty_acquired<K:Linux>(before:&K, after:&K, result:io::Result<File>) -> bool {
    let opened = match convert(result) { Ok(file) => Ok(slot(&file)), Err(code) => Err(code) };
    &&& device_opened(before,after,b"/dev/tty"@,524544,opened)
    &&& result matches Ok(file) ==> borrowed(current_slots(after),slot(&file),description(&file))
}

pub(super) open spec fn getpgrp_call(target: Target) -> Call {
    match target {
        Target::Gnu(Abi::X86) => Call::GetProcessGroup(111,None),
        Target::Gnu(Abi::Arm) | Target::Musl(Abi::Arm) => Call::GetProcessGroup(155,Some(0i32)),
        Target::Musl(Abi::X86) => Call::GetProcessGroup(121,Some(0i32)),
    }
}

pub(super) open spec fn getpgrp_value(target: Target, answer: Reply) -> i32 {
    match answer {
        Reply::ProcessGroup(number) => number,
        Reply::Error(_) if target == Target::Gnu(Abi::Arm) => -1i32,
        Reply::Error(errno) => (-(errno as int)) as i32,
        _ => -1i32,
    }
}

pub(super) open spec fn group_read<K: Linux>(before: &K, after: &K, result: i32) -> bool {
    let event = after.history().last();
    &&& after.history() == before.history().push(event)
    &&& answer(event,getpgrp_call(before.target()))
    &&& read_only(before,after)
    &&& result == getpgrp_value(before.target(),event.1)
}

// These primitives describe the native adapter at the calls to libc and
// Rustix. Rust's private I/O implementation and Linux replies are premises.
pub(super) trait Observed: Linux {
    // The std open supplies one contiguous kernel interval for this exact result.
    fn observe_tty_open(&mut self, Ghost(result):Ghost<&io::Result<File>>)
        requires std_terminal::returned(b"/dev/tty"@,true,256,*result),
        ensures tty_acquired(old(self),final(self),*result);

    fn group_number(&mut self) -> (r:i32)
        ensures group_read(old(self),final(self),r);
    fn terminal_group(&mut self, fd:i32) -> (r:Option<i32>)
        ensures foreground_read(old(self),final(self),fd,r);
}

pub(super) fn process_group<K:Observed>(io:&mut K) -> (g:i32)
    ensures group_read(old(io),final(io),g),
{
    io.group_number()
}

pub(super) fn foreground_group<K:Observed>(io:&mut K, file:&File) -> (r:Option<i32>)
    requires borrowed(current_slots(old(io)),slot(file),description(file)),
    ensures foreground_read(old(io),final(io),slot(file),r),
{
    io.terminal_group(file.as_raw_fd())
}

pub(super) fn terminal_stream<K:Observed>(io:&mut K, fd:i32) -> (r:bool)
    ensures foreground_read(old(io),final(io),fd,positive_group(final(io).history().last().1)),
        r == (positive_group(final(io).history().last().1) is Some),
{
    io.terminal_group(fd).is_some()
}

// A suffix of the kernel history identifies exactly which streams were
// tested. Earlier probes must all have failed. The last probe decides.
pub(super) open spec fn streams<K:Linux>(before:&K, after:&K, found:bool) -> bool {
    let start = before.history().len() as int;
    let log = after.history();
    let n = log.len() - start;
    &&& read_only(before,after)
    &&& 1 <= n <= 3
    &&& query(before.target(),log[start],2)
    &&& n >= 2 ==> positive_group(log[start].1) is None && query(before.target(),log[start+1],0)
    &&& n == 3 ==> positive_group(log[start+1].1) is None && query(before.target(),log[start+2],1)
    &&& found == (positive_group(log.last().1) is Some)
    &&& !found ==> n == 3
}

// Keep the boundaries of the two operations which can change the table.
// Every observation between and after them belongs to the same history.
pub(super) type Cuts<K> = (K,io::Result<File>,K,K);

pub(super) open spec fn interval<K:Linux>(before:&K, after:&K, choice:Group, cuts:Cuts<K>) -> bool {
    let (opened,reply,observed,closed) = cuts;
    let start = opened.history().len() as int;
    let log = after.history();
    &&& tty_acquired(before,&opened,reply)
    &&& match reply {
        Err(_) => *after == opened && choice == Group::ChildLed,
        Ok(file) => {
            let fd = slot(&file);
            let pgid = getpgrp_value(before.target(),log[start].1);
            &&& read_only(&opened,&observed)
            &&& borrowed(current_slots(&observed),fd,description(&file))
            &&& answer(log[start],getpgrp_call(before.target()))
            &&& observed.history().len() == start + if pgid > 0 { 2int } else { 1int }
            &&& retired(&observed,&closed,fd) && kept(&observed,&closed)
            &&& if pgid <= 0 {
                *after == closed && choice == Group::ChildLed
            } else {
                &&& query(before.target(),log[start+1],fd)
                &&& if positive_group(log[start+1].1) == Some(pgid) {
                    *after == closed && choice == Group::Shared(pgid)
                } else {
                    streams(&closed,after,choice is Shared)
                        && (choice is Shared ==> choice == Group::Shared(pgid))
                }
            }
        }
    }
}

pub(super) open spec fn selected<K:Linux>(before:&K, after:&K, choice:Group) -> bool {
    &&& exists|cuts:Cuts<K>| #[trigger] interval(before,after,choice,cuts)
    &&& kept(before,after)
    &&& current_slots(after) == current_slots(before)
}

pub(super) type Assignment = (i32,i32,Result<(),i32>);

// An omitted request has no effect. Otherwise the command observes
// the one setpgid reply, even when the group itself did not change.
pub(super) open spec fn assigned<K:Child>(before:&K, after:&K, group:Option<i32>, reply:Result<(),i32>) -> bool {
    &&& after.pid() == before.pid()
    &&& match group {
        None => reply == Ok(()) && after.group() == before.group()
            && after.assignments() == before.assignments(),
        Some(pgid) => after.assignments() == before.assignments().push((0,pgid,reply))
            && (pgid < 0 ==> reply == Err(22))
            && after.group() == if reply is Err { before.group() }
                else if pgid == 0 { before.pid() } else { pgid },
    }
}

pub(super) trait Child: Running {
    spec fn group(&self) -> i32;
    spec fn assignments(&self) -> Seq<Assignment>;
}

}
