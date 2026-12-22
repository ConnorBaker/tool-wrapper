//! Native contracts for group selection and the command's group request.

use crate::group::{self, Group, Stream, Terminal};
use crate::native_commit::{
    self, Abi, Call, Reply, borrowed, current_slots, retains, unchanged_slots,
};
use crate::native_directory::Slots;
use crate::native_fcntl::Target;
use crate::native_invocation::Running;
use crate::native_pipes::{Command, Linux, device_opened};
use crate::native_stdio_guard::{self, retired};
use crate::native_task::Current;
use crate::{
    installed_open::{convert, description, slot},
    std_terminal,
};
use std::{fs::File, io, os::fd::AsRawFd};
use vstd::prelude::*;

verus! {

pub(super) open spec fn stream_fd(stream:Stream) -> i32 { stream as i32 }

proof fn standard_descriptors()
    ensures stream_fd(Stream::Stderr) == 2,
        stream_fd(Stream::Stdin) == 0, stream_fd(Stream::Stdout) == 1,
{}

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

pub(super) open spec fn foreground_read<K:Linux>(before:&K, after:&K, fd:i32, result:Option<i32>) -> bool {
    let answer = after.history().last().1;
    &&& kept(before,after)
    &&& unchanged_slots(before,after)
    &&& after.history() == before.history().push((tty_ioc(before.target(),fd),answer))
    &&& ((answer matches Reply::ProcessGroup(pgid) && pgid >= 0)
        || (answer matches Reply::Error(errno) && 0 < errno <= 4095))
    &&& result == positive_group(answer)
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
    let answer = after.history().last().1;
    &&& after.history() == before.history().push((getpgrp_call(before.target()),answer))
    &&& match answer {
        Reply::ProcessGroup(number) => number >= 0,
        Reply::Error(errno) => 0 < errno <= 4095,
        _ => false,
    }
    &&& unchanged_slots(before,after)
    &&& result == getpgrp_value(before.target(),answer)
}

// These primitives describe the native adapter at the calls to libc and
// Rustix. Rust's private I/O implementation and Linux replies are premises.
pub(super) trait Observed: Linux {
    // The std open supplies one contiguous kernel interval for this exact result.
    fn observe_tty_open(&mut self, Ghost(result):Ghost<&io::Result<File>>)
        requires std_terminal::returned(b"/dev/tty"@,true,256,*result),
        ensures tty_acquired(old(self),final(self),*result);

    fn group_number(&mut self) -> (r:i32)
        ensures group_read(old(self),final(self),r), kept(old(self),final(self));
    fn terminal_group(&mut self, fd:i32) -> (r:Option<i32>)
        ensures foreground_read(old(self),final(self),fd,r);
}

impl<K:Observed> Terminal for K {
    type Handle = File;
    type Frame = Slots;

    open spec fn frame(&self, tty:Option<File>) -> Slots {
        if let Some(file) = tty { current_slots(self).remove(slot(&file) as u32) } else { current_slots(self) }
    }

    open spec fn retained(before:&Self, after:&Self) -> bool { kept(before,after) }

    proof fn retain(before:&Self, mid:&Self, after:&Self) {
        native_commit::retain(before,mid,after);
    }

    open spec fn owns(&self, file:File) -> bool {
        borrowed(current_slots(self),slot(&file),description(&file))
    }

    open spec fn opened(before:&Self, after:&Self, tty:Option<File>) -> bool {
        exists|reply:io::Result<File>| #[trigger] tty_acquired(before,after,reply)
            && tty == if reply is Ok { Some(reply->Ok_0) } else { None }
    }

    open spec fn read_group(before:&Self, after:&Self, pgid:i32) -> bool {
        group_read(before,after,pgid) && kept(before,after)
    }

    open spec fn read_foreground(before:&Self, after:&Self, file:File, pgid:Option<i32>) -> bool {
        foreground_read(before,after,slot(&file),pgid)
    }

    open spec fn released(before:&Self, after:&Self, file:File) -> bool {
        retired(before,after,slot(&file)) && kept(before,after)
    }

    open spec fn probed(before:&Self, after:&Self, stream:Stream, terminal:bool) -> bool {
        exists|pgid:Option<i32>| #[trigger] foreground_read(before,after,stream_fd(stream),pgid)
            && terminal == (pgid is Some)
    }

    fn open_tty(&mut self) -> (r:Option<File>) {
        let result = group::open_tty();
        self.observe_tty_open(Ghost(&result));
        proof {
            assert(tty_acquired(old(self),self,result));
            if let Ok(file) = &result {
                assert(current_slots(self).remove(slot(file) as u32) =~= current_slots(old(self)));
            }
            assert(Self::opened(old(self),self,if result is Ok { Some(result->Ok_0) } else { None }));
        }
        result.ok()
    }

    fn process_group(&mut self) -> (r:i32) {
        self.group_number()
    }

    fn foreground_group(&mut self, tty:&File) -> (r:Option<i32>) {
        self.terminal_group(tty.as_raw_fd())
    }

    fn release_tty(&mut self, tty:File) {
        let fd = tty.as_raw_fd();
        drop(tty);
        proof { self.descriptor_cut(); }
        native_stdio_guard::close_owned(self,fd);
    }

    fn terminal_stream(&mut self, stream:Stream) -> (r:bool) {
        let reply = self.terminal_group(stream as i32);
        proof {
            assert(stream as i32 == stream_fd(stream));
            assert(Self::probed(old(self),self,stream,reply is Some));
        }
        reply.is_some()
    }
}

pub(super) open spec fn selected<K:Observed>(before:&K, after:&K, choice:Group) -> bool {
    &&& group::selection(before,after,choice)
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
