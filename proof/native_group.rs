//! Native contracts for group selection and the command's group request.

use crate::group::{self, Group, GroupRequest, Stream, Terminal};
use crate::native_commit::{self, Abi, Call, Reply, current_slots, retains, unchanged_slots};
use crate::native_fcntl::Target;
use crate::native_invocation::Running;
use crate::native_pipes::{Command, DeviceKernel, device_opened, retry_device};
use crate::native_stdio_guard::{self, retired};
use crate::native_task::Current;
use vstd::prelude::*;

verus! {

pub(super) open spec fn stream_fd(stream: Stream) -> i32 {
    match stream {
        Stream::Stderr => 2,
        Stream::Stdin => 0,
        Stream::Stdout => 1,
    }
}

pub(super) open spec fn tty_ioc(target:Target, fd:i32) -> Call {
    Call::ForegroundGroup(if target.abi() is Arm { 29 } else { 16 },fd,21519)
}

pub(super) open spec fn positive_group(reply:Reply) -> Option<i32> {
    match reply {
        Reply::ProcessGroup(group) if group > 0 => Some(group),
        _ => None,
    }
}

pub(super) open spec fn kept<K:DeviceKernel>(before:&K, after:&K) -> bool {
    &&& retains(before,after)
    &&& after.checks_ub() == before.checks_ub()
    &&& after.pipe_history() == before.pipe_history()
}

pub(super) open spec fn foreground_read<K:DeviceKernel>(before:&K, after:&K, fd:i32, result:Option<i32>) -> bool {
    let answer = after.history().last().1;
    &&& kept(before,after)
    &&& unchanged_slots(before,after)
    &&& after.history() == before.history().push((tty_ioc(before.target(),fd),answer))
    &&& ((answer matches Reply::ProcessGroup(pgid) && pgid >= 0)
        || (answer matches Reply::Error(errno) && 0 < errno <= 4095))
    &&& result == positive_group(answer)
}

pub(super) open spec fn tty_acquired<K:DeviceKernel>(before:&K, after:&K, result:Result<i32,i32>) -> bool {
    device_opened(before,after,b"/dev/tty"@,524544,result)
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

pub(super) open spec fn group_read<K: DeviceKernel>(before: &K, after: &K, result: i32) -> bool {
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
pub(super) trait Observed: DeviceKernel {
    fn group_number(&mut self) -> (r:i32)
        ensures group_read(old(self),final(self),r), kept(old(self),final(self));
    fn terminal_group(&mut self, fd:i32) -> (r:Option<i32>)
        ensures foreground_read(old(self),final(self),fd,r);
}

impl<K:Observed> Terminal for K {
    type Handle = i32;

    open spec fn owns(&self, fd:i32) -> bool {
        fd >= 0 && current_slots(self).contains_key(fd as u32)
    }

    open spec fn opened(before:&Self, after:&Self, tty:Option<i32>) -> bool {
        exists|reply:Result<i32,i32>| #[trigger] tty_acquired(before,after,reply)
            && tty == if reply is Ok { Some(reply->Ok_0) } else { None }
    }

    open spec fn read_group(before:&Self, after:&Self, pgid:i32) -> bool {
        group_read(before,after,pgid) && kept(before,after)
    }

    open spec fn read_foreground(before:&Self, after:&Self, fd:i32, pgid:Option<i32>) -> bool {
        exists|queried:Self| #[trigger] foreground_read(before,&queried,fd,pgid)
            && Self::released(&queried,after,fd)
    }

    open spec fn released(before:&Self, after:&Self, fd:i32) -> bool {
        retired(before,after,fd) && kept(before,after)
    }

    open spec fn probed(before:&Self, after:&Self, stream:Stream, terminal:bool) -> bool {
        exists|pgid:Option<i32>| #[trigger] foreground_read(before,after,stream_fd(stream),pgid)
            && terminal == (pgid is Some)
    }

    fn open_tty(&mut self) -> (r:Option<i32>) {
        let result = retry_device(self,b"/dev/tty",524544,0o666);
        proof {
            assert(tty_acquired(old(self),self,result));
            assert(Self::opened(old(self),self,if result is Ok { Some(result->Ok_0) } else { None }));
        }
        result.ok()
    }

    fn process_group(&mut self) -> (r:i32) {
        self.group_number()
    }

    fn foreground_group(&mut self, fd:i32) -> (r:Option<i32>) {
        let reply = self.terminal_group(fd);
        let ghost queried = *self;
        self.release_tty(fd);
        proof { assert(Self::read_foreground(old(self),self,fd,reply)); }
        reply
    }

    fn release_tty(&mut self, fd:i32) {
        proof { self.descriptor_cut(); }
        native_stdio_guard::close_owned(self,fd);
    }

    fn terminal_stream(&mut self, stream:Stream) -> (r:bool) {
        let fd = match stream {
            Stream::Stderr => 2,
            Stream::Stdin => 0,
            Stream::Stdout => 1,
        };
        let reply = self.terminal_group(fd);
        proof {
            assert(fd == stream_fd(stream));
            assert(foreground_read(old(self),self,stream_fd(stream),reply));
            assert(Self::probed(old(self),self,stream,reply is Some));
        }
        reply.is_some()
    }
}

proof fn preserved<K:Observed>(before:&K, mid:&K, after:&K)
    requires kept(before,mid), kept(mid,after),
    ensures kept(before,after),
{
    native_commit::retain(before,mid,after);
}

proof fn probe_kept<K:Observed>(before:&K, after:&K, stream:Stream, result:bool)
    requires K::probed(before,after,stream,result),
    ensures kept(before,after), current_slots(before) == current_slots(after),
{
    let pgid = choose|pgid:Option<i32>| #[trigger] foreground_read(before,after,stream_fd(stream),pgid)
        && result == (pgid is Some);
}

proof fn fallback_kept<K:Observed>(before:&K, after:&K, terminal:bool)
    requires group::standard_streams(before,after,terminal),
    ensures kept(before,after), current_slots(before) == current_slots(after),
{
    let (err,input,err_terminal,input_terminal) = choose|err:K,input:K,err_terminal:bool,input_terminal:bool| {
        &&& K::probed(before,&err,Stream::Stderr,err_terminal)
        &&& #[trigger] group::after_stderr(&err,after,&input,err_terminal,input_terminal,terminal)
    };
    probe_kept(before,&err,Stream::Stderr,err_terminal);
    if !err_terminal {
        probe_kept(&err,&input,Stream::Stdin,input_terminal);
        preserved(before,&err,&input);
        if !input_terminal {
            probe_kept(&input,after,Stream::Stdout,terminal);
            preserved(before,&input,after);
        }
    }
}

pub(super) open spec fn selected<K:Observed>(before:&K, after:&K, choice:Group) -> bool {
    &&& group::selection(before,after,choice)
    &&& kept(before,after)
    &&& current_slots(after) == current_slots(before)
}

proof fn selection_kept<K:Observed>(before:&K, after:&K, choice:Group)
    requires group::selection(before,after,choice),
    ensures selected(before,after,choice),
{
    let (opened,tty) = choose|opened:K,tty:Option<i32>| {
        &&& #[trigger] K::opened(before,&opened,tty)
        &&& group::after_open(&opened,after,tty,choice)
    };
    let reply = choose|reply:Result<i32,i32>| #[trigger] tty_acquired(before,&opened,reply)
        && tty == if reply is Ok { Some(reply->Ok_0) } else { None };
    if let Some(fd) = tty {
        let (queried,pgid) = choose|queried:K,pgid:i32| {
            &&& #[trigger] K::read_group(&opened,&queried,pgid)
            &&& group::after_group(&queried,after,fd,pgid,choice)
        };
        let slots = current_slots(before);
        let opened_slots = current_slots(&opened);
        assert(opened_slots.remove(fd as u32) =~= slots);
        preserved(before,&opened,&queried);
        if pgid <= 0 {
            preserved(before,&queried,after);
        } else {
            let (closed,fg) = choose|closed:K,fg:Option<i32>| {
                &&& #[trigger] K::read_foreground(&queried,&closed,fd,fg)
                &&& group::foreground_selected(&closed,after,pgid,fg,choice)
            };
            let foreground = choose|foreground:K| #[trigger] foreground_read(&queried,&foreground,fd,fg)
                && K::released(&foreground,&closed,fd);
            preserved(before,&queried,&foreground);
            preserved(before,&foreground,&closed);
            if fg != Some(pgid) {
                fallback_kept(&closed,after,choice is Shared);
                preserved(before,&closed,after);
            }
        }
    }
}

pub(super) fn choose_observed<K:Observed>(io:&mut K) -> (r:Group)
    ensures selected(old(io),final(io),r), r matches Group::Shared(pgid) ==> pgid > 0,
{
    let choice = group::choose(io);
    proof { selection_kept(old(io),io,choice); }
    choice
}

impl GroupRequest for Command {
    open spec fn requested(&self, pgid:i32) -> Self {
        Command { pgroup:Some(pgid), ..*self }
    }
    fn request_group(&mut self, pgid:i32) {
        self.pgroup = Some(pgid);
    }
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
    type Frame;
    spec fn group_frame(&self) -> Self::Frame;
    spec fn group(&self) -> i32;
    spec fn assignments(&self) -> Seq<Assignment>;

    fn setpgid(&mut self, pid: i32, pgid: i32) -> (r: Result<(),i32>)
        requires pid == 0, old(self).pid() > 0,
        ensures final(self).pid() == old(self).pid(),
            final(self).group_frame() == old(self).group_frame(),
            pgid < 0 ==> r == Err(22),
            final(self).assignments() == old(self).assignments().push((pid,pgid,r)),
            final(self).group() == if r is Ok {
                if pgid == 0 { old(self).pid() } else { pgid }
            } else { old(self).group() };
}


pub(super) fn child_configure<K:Child>(io:&mut K, command:&Command) -> (r:Result<(),i32>)
    requires old(io).pid() > 0,
    ensures final(io).group_frame() == old(io).group_frame(),
        assigned(old(io),final(io),command.pgroup,r),
{
    match command.pgroup {
        Some(pgid) => io.setpgid(0,pgid),
        None => Ok(()),
    }
}

}
