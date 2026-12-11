//! Refine the launch-group law to Linux terminal observations and Rust's group request.

use crate::group::{self, Group, Stream, Terminal};
use crate::inheritance::first_vacancy;
use crate::native_commit::{self, Call, Observations, current_slots, fd_reply, retains};
use crate::native_direct_output::close_call;
use crate::native_directory::descriptors;
use crate::native_fcntl::{self, Target};
use crate::native_invocation::Running;
use crate::native_pipes::Command;
use crate::native_stdio_guard::{self, retired};
use std::ffi::c_int;
use vstd::prelude::*;

include!(concat!(env!("NATIVE_GROUP"), "/constants.rs"));
include!(concat!(env!("NATIVE_GROUP"), "/streams.rs"));

verus! {

pub(super) enum Probe {
    Opened(i32),
    Standard(i32),
}

spec fn stream_fd(stream: Stream) -> i32 {
    match stream {
        Stream::Stderr => 2,
        Stream::Stdin => 0,
        Stream::Stdout => 1,
    }
}

pub(super) trait Linux {
    spec fn terminal(&self) -> Result<i32,i32>;
    spec fn local_group(&self) -> i32;
    spec fn foreground_group(&self, fd: Probe) -> Result<i32,i32>;

    fn open(&self, path: &str, flags: i32) -> (r: Result<i32,i32>)
        requires path@ == "/dev/tty"@, flags == 524544,
        ensures r == self.terminal(), r matches Ok(fd) ==> fd >= 0;

    fn getpgid(&self, pid: i32) -> (r: i32)
        requires pid == 0,
        ensures r == self.local_group();

    fn ioctl(&self, fd: Probe, request: i32) -> (r: Result<i32,i32>)
        requires request == 21519,
        ensures r == self.foreground_group(fd), r matches Ok(pgid) ==> pgid >= 0;
}

pub(super) open spec fn tty_call(target: Target) -> Call {
    let path = b"/dev/tty"@;
    match target {
        Target::Gnu(abi) => Call::Open(if abi is Arm { 56 } else { 257 },Some(-100i32),path,524544,0),
        Target::Musl(abi) => native_commit::open_call(abi,path,524544,0),
    }
}

pub(super) open spec fn tty_acquired<K: Observations>(before:&K, after:&K, target:Target, result:Result<i32,i32>) -> bool {
    let call = tty_call(target);
    let history = after.history();
    let reply = fd_reply(result);
    let opens = if target is Musl && result is Ok { history.drop_last() } else { history };
    let end = opens.len() as int;
    &&& retains(before,after)
    &&& native_commit::finished(call,before.history(),opens,reply)
    &&& native_commit::allocated(current_slots(before),after.slots_at(end),call,reply)
    &&& forall|i:int| before.history().len() <= i < end ==>
        #[trigger] after.slots_at(i) == current_slots(before)
    &&& current_slots(after) == after.slots_at(end)
    &&& match result {
        Err(_) => true,
        Ok(fd) => {
            &&& first_vacancy(descriptors(current_slots(before)),0,fd as u32)
            &&& current_slots(after)[fd as u32].directory is None
            &&& target is Musl ==>
                history.last().0 == Call::SetFlags(native_fcntl::call(target.abi(),fd,2,1).opcode,fd,1)
                && (history.last().1 is Done || history.last().1 is Error)
        },
    }
}

pub(super) trait Observed: Linux + native_stdio_guard::Linux {
    // The pinned std/ABI adapter returns a File owner through this cut. Its
    // path binding, allocation and completed interruption sequence are external.
    fn open_terminal(&mut self, path: &str, flags: i32) -> (r: Result<i32,i32>)
        requires path@ == "/dev/tty"@, flags == 524544,
        ensures tty_acquired(old(self),final(self),old(self).target(),r),
            final(self).pipe_history() == old(self).pipe_history(),
            final(self).target() == old(self).target(),
            final(self).checks_ub() == old(self).checks_ub();
}

pub(super) open spec fn terminal_scope<K: Observed>(before:&K, after:&K) -> bool {
    let cut = before.history().len() as int;
    &&& retains(before,after)
    &&& current_slots(after) == current_slots(before)
    &&& after.pipe_history() == before.pipe_history()
    &&& exists|open:int, result:Result<i32,i32>| {
        let reply = fd_reply(result);
        let call = tty_call(before.target());
        &&& cut < open <= after.history().len()
        &&& after.history()[open-1] == (call,reply)
        &&& #[trigger] native_commit::finished(tty_call(before.target()),before.history(),after.history().take(open),fd_reply(result))
        &&& match result {
            Err(_) => after.history().len() == open,
            Ok(fd) => {
                let close = after.history().len() as int;
                &&& close == open + 1 + (if before.target() is Musl { 1int } else { 0int })
                    + (if before.checks_ub() { 1int } else { 0int })
                &&& native_commit::allocated(current_slots(before),after.slots_at(open),call,reply)
                &&& after.history()[close-1].0 == close_call(before.target().abi(),fd)
            },
        }
    }
}

spec fn decoded(sample: Result<i32,i32>) -> Result<i32,i32> {
    match sample {
        Ok(0) => Err(95),
        _ => sample,
    }
}

spec fn tty_group(sample: Result<i32,i32>) -> Option<i32> {
    match sample {
        Ok(pgid) if pgid > 0 => Some(pgid),
        _ => None,
    }
}

pub(super) struct Parent<K>(pub(super) K);

// The flags always come from the read-only, non-creating builder.
struct Options<'a,K> {
    kernel: &'a K,
    read: bool,
    custom_flags: i32,
}

impl<'a,K:Linux> Options<'a,K> {
    fn new(kernel: &'a K) -> (r: Self)
        ensures r.kernel == kernel, !r.read, r.custom_flags == 0,
    {
        Self { kernel,read:false,custom_flags:0 }
    }

    fn read(self, read: bool) -> (r: Self)
        ensures r == (Self { read,..self }),
    {
        Self { read,..self }
    }

    fn custom_flags(self, custom_flags: i32) -> (r: Self)
        ensures r == (Self { custom_flags,..self }),
    {
        Self { custom_flags,..self }
    }

    fn open(self, path: &str) -> (r: Result<i32,i32>)
        requires self.read, self.custom_flags == 256, path@ == "/dev/tty"@,
        ensures r == self.kernel.terminal(),
    {
        let opts = self;
        include!(concat!(env!("NATIVE_GROUP"), "/open.rs"))
    }
}

proof fn scope<K:Observed>(before:&K, opened:&K, after:&K, result:Result<i32,i32>)
    requires tty_acquired(before,opened,before.target(),result),
        opened.target() == before.target(), opened.checks_ub() == before.checks_ub(),
        opened.pipe_history() == before.pipe_history(),
        after.pipe_history() == opened.pipe_history(),
        match result { Ok(fd) => retired(opened,after,fd), Err(_) => *after == *opened },
    ensures terminal_scope(before,after),
{
    let open = if before.target() is Musl && result is Ok {
        opened.history().len() - 1
    } else { opened.history().len() as int };
    if let Ok(fd) = result {
        native_commit::retain(before,opened,after);
        assert(after.history().take(open) =~= opened.history().take(open));
        assert(opened.history().take(open) =~= if before.target() is Musl {
            opened.history().drop_last()
        } else { opened.history() });
        assert(after.slots_at(open) == opened.slots_at(open));
        let slots = current_slots(before);
        assert(slots.insert(fd as u32,current_slots(opened)[fd as u32]).remove(fd as u32) =~= slots);
    } else {
        assert(after.history().take(open) =~= after.history());
    }
    assert(after.history()[open-1] == (tty_call(before.target()),fd_reply(result)));
}

fn release_terminal<K:Observed>(io:&mut K, fd:i32, Ghost(before):Ghost<K>)
    requires tty_acquired(&before,old(io),before.target(),Ok(fd)),
        old(io).target() == before.target(), old(io).checks_ub() == before.checks_ub(),
        old(io).pipe_history() == before.pipe_history(),
    ensures terminal_scope(&before,final(io)),
{
    let ghost opened = *io;
    proof { io.descriptor_cut(); }
    native_stdio_guard::close_owned(io,fd);
    proof { scope(&before,&opened,io,Ok(fd)); }
}

impl<K:Linux> Terminal for Parent<K> {
    type Handle = i32;

    closed spec fn tty(&self) -> Option<i32> {
        match self.0.terminal() { Ok(fd) => Some(fd), _ => None }
    }
    closed spec fn pgid(&self) -> i32 {
        self.0.local_group()
    }
    closed spec fn foreground(&self, tty: i32) -> Option<i32> {
        tty_group(self.0.foreground_group(Probe::Opened(tty)))
    }
    closed spec fn interactive(&self, stream: Stream) -> bool {
        tty_group(self.0.foreground_group(Probe::Standard(stream_fd(stream)))) is Some
    }

    fn open_tty(&self) -> Option<i32> {
        include!(concat!(env!("NATIVE_GROUP"), "/open_tty.rs"))
    }
    fn process_group(&self) -> i32 {
        include!(concat!(env!("NATIVE_GROUP"), "/process_group.rs"))
    }
    fn foreground_group(&self, tty: i32) -> Option<i32> {
        include!(concat!(env!("NATIVE_GROUP"), "/foreground_group.rs"))
    }
    fn terminal_stream(&self, stream: Stream) -> bool {
        include!(concat!(env!("NATIVE_GROUP"), "/terminal_stream.rs"))
    }
}

pub(super) trait Child: Running {
    type Frame;
    spec fn group_frame(&self) -> Self::Frame;
    spec fn group(&self) -> i32;
    spec fn requests(&self) -> Seq<(i32,i32)>;

    fn setpgid(&mut self, pid: i32, pgid: i32) -> (r: Result<(),i32>)
        requires pid == 0, old(self).pid() > 0,
        ensures final(self).pid() == old(self).pid(),
            final(self).group_frame() == old(self).group_frame(),
            pgid < 0 ==> r == Err(EINVAL),
            final(self).requests() == old(self).requests().push((pid,pgid)),
            final(self).group() == if r is Ok {
                if pgid == 0 { old(self).pid() } else { pgid }
            } else { old(self).group() };
}

}

#[verus_spec(r =>
    requires path@ == "/dev/tty"@, custom_flags == 256,
    ensures tty_acquired(old(io),final(io),old(io).target(),r),
        final(io).pipe_history() == old(io).pipe_history(),
        final(io).target() == old(io).target(),
        final(io).checks_ub() == old(io).checks_ub(),
)]
fn acquire<K:Observed>(io: &mut K, path: &str, custom_flags: i32) -> Result<i32,i32>
{
    include!(concat!(env!("NATIVE_GROUP"), "/observe-open.rs"))
}

#[verus_spec(r =>
    requires tty_acquired(&before@,old(io),before@.target(),Ok(fd)),
        old(io).target() == before@.target(), old(io).checks_ub() == before@.checks_ub(),
        old(io).pipe_history() == before@.pipe_history(),
    ensures terminal_scope(&before@,final(io)),
        r == tty_group(old(io).foreground_group(Probe::Opened(fd))),
)]
fn probe_terminal<K:Observed>(io:&mut K, fd:i32, before:Ghost<K>) -> Option<i32> {
    let result = tcgetpgrp(io,Probe::Opened(fd)).ok();
    release_terminal(io,fd,before);
    result
}

#[verus_spec(r =>
    ensures r == (tty_group(io.foreground_group(Probe::Standard(stream_fd(stream)))) is Some),
)]
fn probe_stream<K:Linux>(io:&K,stream:Stream) -> bool {
    include!(concat!(env!("NATIVE_GROUP"), "/observe-stream.rs"))
}

#[verus_spec(r =>
    ensures terminal_scope(old(io),final(io)), r matches Group::Shared(pgid) ==> pgid > 0,
)]
pub(super) fn choose_observed<K:Observed>(io:&mut K) -> Group {
    proof_decl! { let ghost before = *io; }
    include!(concat!(env!("NATIVE_GROUP"), "/observe-choice.rs"))
}

#[verus_spec(r => ensures r == io.local_group(),)]
fn getpgrp<K: Linux>(io: &K) -> i32 {
    include!(concat!(env!("NATIVE_GROUP"), "/pgrp.rs"))
}

#[verus_spec(r =>
    ensures r == decoded(io.foreground_group(fd)),
        match r {
            Ok(pgid) => pgid > 0 && tty_group(io.foreground_group(fd)) == Some(pgid),
            Err(_) => tty_group(io.foreground_group(fd)) is None,
        },
)]
fn tcgetpgrp<K: Linux>(io: &K, fd: Probe) -> Result<i32, i32> {
    include!(concat!(env!("NATIVE_GROUP"), "/ioctl.rs"))
}

#[verus_spec(ensures *final(command) == (Command { pgroup: Some(pgroup), ..*old(command) }),)]
fn process_group(command: &mut Command, pgroup: i32) {
    include!(concat!(env!("NATIVE_GROUP"), "/set-group.rs"));
}

#[verus_spec(ensures *final(command) == (Command { pgroup: Some(pgid), ..*old(command) }),)]
pub(super) fn configure(command: &mut Command, pgid: i32) {
    include!(concat!(env!("NATIVE_GROUP"), "/configure.rs"));
}

#[verus_spec(r =>
    ensures r == group::chosen(io), final(command).pgroup == Some(r.configured()),
        r matches Group::Shared(pgid) ==> pgid > 0,
)]
fn choose_and_configure<K: Linux>(io: &Parent<K>, command: &mut Command) -> Group {
    include!(concat!(env!("NATIVE_GROUP"), "/choose.rs"))
}

#[verus_spec(r =>
    requires old(io).pid() > 0,
    ensures final(io).pid() == old(io).pid(), final(io).group_frame() == old(io).group_frame(),
        match command.pgroup {
            None => r == Ok(()) && final(io).group() == old(io).group()
                && final(io).requests() == old(io).requests(),
            Some(pgid) => final(io).requests() == old(io).requests().push((0,pgid))
                && (pgid < 0 ==> r == Err(EINVAL))
                && final(io).group() == if r is Ok {
                    if pgid == 0 { old(io).pid() } else { pgid }
                } else { old(io).group() },
        },
)]
pub(super) fn child_configure<K: Child>(io: &mut K, command: &Command) -> Result<(), i32> {
    include!(concat!(env!("NATIVE_GROUP"), "/child.rs"))
}

// Fork preserves the stored field. This boundary ends at Rust's returning
// setpgid call, before later command options, hooks, or the vendor can act.
#[verus_spec(r =>
    requires old(child).pid() > 0,
    ensures r.0 == group::chosen(parent),
        final(child).requests() == old(child).requests().push((0,r.0.configured())),
        final(child).group() == match r.1 {
            Ok(()) => match r.0 { Group::Shared(pgid) => pgid, Group::ChildLed => old(child).pid() },
            Err(_) => old(child).group(),
        },
)]
fn configured_child<P: Linux, C: Child>(
    parent: &Parent<P>,
    command: &mut Command,
    child: &mut C,
) -> (Group, Result<(), i32>) {
    let choice = choose_and_configure(parent, command);
    let outcome = child_configure(child, command);
    (choice, outcome)
}
