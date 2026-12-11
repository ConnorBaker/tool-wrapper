//! Refine the launch-group law to Linux terminal observations and Rust's group request.

use crate::group::{self, Group, Stream};
use crate::native_commit::{self, Call, Reply, current_slots, fd_reply, retains, unchanged_slots};
use crate::native_direct_output::close_call;
use crate::native_fcntl::Target;
use crate::native_invocation::Running;
use crate::native_pipes::{
    Command, DeviceKernel, device_attempts, device_call, device_opened, retry_device,
};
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

impl Probe {
    pub(super) open spec fn slot(self) -> i32 {
        match self { Probe::Opened(fd) | Probe::Standard(fd) => fd }
    }
}

pub(super) open spec fn tty_ioc(target:Target, fd:i32) -> Call {
    Call::ForegroundGroup(if target.abi() is Arm { 29 } else { 16 },fd,21519)
}

pub(super) open spec fn fg_reply(answer:Result<i32,i32>) -> Reply {
    match answer {
        Ok(group) => Reply::ProcessGroup(group),
        Err(errno) => Reply::Error(errno),
    }
}

pub(super) open spec fn foreground_read<K:DeviceKernel>(before:&K, after:&K, fd:i32, result:Result<i32,i32>) -> bool {
    &&& unchanged_slots(before,after)
    &&& after.history() == before.history().push((tty_ioc(before.target(),fd),fg_reply(result)))
    &&& after.target() == before.target()
    &&& after.checks_ub() == before.checks_ub()
    &&& after.pipe_history() == before.pipe_history()
}

pub(super) open spec fn tty_call(target:Target) -> native_commit::Call {
    device_call(target,b"/dev/tty"@,524544)
}

spec fn tty_acquired<K:DeviceKernel>(before:&K, after:&K, result:Result<i32,i32>) -> bool {
    device_opened(before,after,b"/dev/tty"@,524544,result)
}

pub(super) trait Observed: DeviceKernel + crate::native_getpgrp::Kernel {
    fn ioctl(&mut self, nr:u32, fd:Probe, request:i32) -> (r:Result<i32,i32>)
        requires Call::ForegroundGroup(nr,fd.slot(),request) == tty_ioc(old(self).target(),fd.slot()),
            fd is Opened ==> native_commit::current_slots(old(self)).contains_key(fd.slot() as u32),
        ensures foreground_read(old(self),final(self),fd.slot(),r),
            r matches Ok(group) ==> group >= 0;
}


pub(super) open spec fn terminal_scope<K: Observed>(before:&K, after:&K) -> bool {
    &&& retains(before,after)
    &&& current_slots(after) == current_slots(before)
    &&& after.pipe_history() == before.pipe_history()
    &&& exists|open:int, close:int, result:Result<i32,i32>| terminal_cut(before,after,open,close,result)
}

pub(super) open spec fn terminal_cut<K:Observed>(before:&K, after:&K, open:int, close:int, result:Result<i32,i32>) -> bool {
    let cut = before.history().len() as int;

        let reply = fd_reply(result);
        let call = tty_call(before.target());
        &&& cut < open <= after.history().len()
        &&& after.history()[open-1] == (call,reply)
        &&& #[trigger] native_commit::finished(tty_call(before.target()),before.history(),after.history().take(open),fd_reply(result))
        &&& match result {
            Err(_) => close == open,
            Ok(fd) => {
                &&& open < close <= after.history().len()
                &&& native_commit::allocated(current_slots(before),after.slots_at(open),call,reply)
                &&& after.history()[close-1].0 == close_call(before.target().abi(),fd)
                &&& after.slots_at(close) == current_slots(before)
            },
        }
}

pub(super) open spec fn positive_group(reply:Reply) -> Option<i32> {
    match reply {
        Reply::ProcessGroup(group) if group > 0 => Some(group),
        _ => None,
    }
}

pub(super) open spec fn probed_streams(target:Target, calls:Seq<(Call,Reply)>) -> bool {
    let standard = seq![2i32,0i32,1i32];
    &&& 1 <= calls.len() <= standard.len()
    &&& forall|i:int| 0 <= i < calls.len() ==> {
        &&& #[trigger] calls[i].0 == tty_ioc(target,standard[i])
        &&& i + 1 < calls.len() ==> positive_group(calls[i].1) is None
    }
    &&& calls.len() < standard.len() ==> positive_group(calls.last().1) is Some
}

// The observed queries determine one policy. A stream fallback stops with
// the first positive group, or after all three absent observations.
pub(super) open spec fn selected<K:Observed>(before:&K, after:&K, choice:Group) -> bool {
    &&& terminal_scope(before,after)
    &&& exists|open:int,close:int,tty:Result<i32,i32>| {
        let log = after.history();
        let target = before.target();
        &&& #[trigger] terminal_cut(before,after,open,close,tty)
        &&& match tty {
            Err(_) => log.len() == open && choice == Group::ChildLed,
            Ok(fd) => {
                let at = open + if target is Musl { 1int } else { 0int };
                let group = crate::native_getpgrp::value(target,log[at].1);
                let ownership_probe = if before.checks_ub() { 1int } else { 0int };
                &&& log[at].0 == crate::native_getpgrp::call(target)
                &&& if group <= 0 {
                    close == at + ownership_probe + 2 && log.len() == close && choice == Group::ChildLed
                } else {
                    let foreground = positive_group(log[at+1].1);
                    let streams = log.skip(close);
                    &&& log[at+1].0 == tty_ioc(target,fd)
                    &&& close == at + ownership_probe + 3
                    &&& if foreground == Some(group) {
                        streams.len() == 0 && choice == Group::Shared(group)
                    } else {
                        probed_streams(target,streams)
                            && choice == if positive_group(streams.last().1) is Some {
                                Group::Shared(group)
                            } else { Group::ChildLed }
                    }
                }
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

spec fn opened_cut<K:Observed>(before:&K,opened:&K,result:Result<i32,i32>) -> int {
    device_attempts(before.target(),opened.history(),fd_reply(result)).len() as int
}

proof fn scope<K:Observed>(before:&K, opened:&K, queried:&K, after:&K, result:Result<i32,i32>)
    requires tty_acquired(before,opened,result),
        retains(opened,queried), current_slots(opened) == current_slots(queried),
        queried.target() == before.target(), queried.checks_ub() == before.checks_ub(),
        after.pipe_history() == before.pipe_history(),
        match result { Ok(fd) => retired(queried,after,fd), Err(_) => *after == *opened },
    ensures terminal_scope(before,after),
        terminal_cut(before,after,opened_cut(before,opened,result),after.history().len() as int,result),
{
    let open = device_attempts(before.target(),opened.history(),fd_reply(result)).len() as int;
    if let Ok(fd) = result {
        native_commit::retain(before,opened,queried);
        native_commit::retain(opened,queried,after);
        native_commit::retain(before,queried,after);
        assert(after.history().take(open) =~= device_attempts(before.target(),opened.history(),fd_reply(result)));
        let slots = current_slots(before);
        assert(slots.insert(fd as u32,current_slots(opened)[fd as u32]).remove(fd as u32) =~= slots);
    } else {
        assert(after.history().take(open) =~= after.history());
    }
    assert(terminal_cut(before,after,open,after.history().len() as int,result));
}

proof fn carry_scope<K:Observed>(before:&K, released:&K, after:&K)
    requires terminal_scope(before,released), retains(released,after),
        current_slots(released) == current_slots(after), released.pipe_history() == after.pipe_history(),
    ensures terminal_scope(before,after),
{
    native_commit::retain(before,released,after);
    let (open,close,result) = choose|open:int,close:int,result:Result<i32,i32>|
        #[trigger] terminal_cut(before,released,open,close,result);
    assert(after.history().take(open) =~= released.history().take(open));
    assert(terminal_cut(before,after,open,close,result));
}

fn release_terminal<K:Observed>(io:&mut K, fd:i32, Ghost(before):Ghost<K>, Ghost(opened):Ghost<K>)
    requires tty_acquired(&before,&opened,Ok(fd)), retains(&opened,old(io)),
        current_slots(&opened) == current_slots(old(io)),
        old(io).target() == before.target(), old(io).checks_ub() == before.checks_ub(),
        old(io).pipe_history() == before.pipe_history(),
    ensures terminal_scope(&before,final(io)),
        terminal_cut(&before,final(io),opened_cut(&before,&opened,Ok(fd)),
            final(io).history().len() as int,Ok(fd)),
        retired(old(io),final(io),fd),
{
    let ghost queried = *io;
    proof { io.descriptor_cut(); }
    native_stdio_guard::close_owned(io,fd);
    proof { scope(&before,&opened,&queried,io,Ok(fd)); }
}

proof fn decision_cut<K:Observed>(before:&K, closed:&K, after:&K, open:int, fd:i32)
    requires terminal_cut(before,closed,open,closed.history().len() as int,Ok(fd)),
        retains(closed,after),
    ensures terminal_cut(before,after,open,closed.history().len() as int,Ok(fd)),
{
    assert(after.history().take(open) =~= closed.history().take(open));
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
    requires path@ == b"/dev/tty"@, custom_flags == 256,
    ensures tty_acquired(old(io),final(io),r),
        final(io).pipe_history() == old(io).pipe_history(),
        final(io).target() == old(io).target(),
        final(io).checks_ub() == old(io).checks_ub(),
)]
fn acquire<K: Observed>(io: &mut K, path: &[u8], custom_flags: i32) -> Result<i32, i32> {
    include!(concat!(env!("NATIVE_GROUP"), "/observe-open.rs"))
}

#[verus_spec(r =>
    requires tty_acquired(&before@,&opened@,Ok(fd)), retains(&opened@,old(io)),
        current_slots(&opened@) == current_slots(old(io)),
        old(io).target() == before@.target(), old(io).checks_ub() == before@.checks_ub(),
        old(io).pipe_history() == before@.pipe_history(),
    ensures terminal_scope(&before@,final(io)), retains(old(io),final(io)),
        terminal_cut(&before@,final(io),opened_cut(&before@,&opened@,Ok(fd)),
            final(io).history().len() as int,Ok(fd)),
        final(io).history().len() == old(io).history().len() + 2 + if old(io).checks_ub() { 1int } else { 0int },
        ({
            let event = final(io).history()[old(io).history().len() as int];
            event.0 == tty_ioc(old(io).target(),fd) && r == positive_group(event.1)
        }),
        final(io).target() == old(io).target(),
)]
fn probe_terminal<K: Observed>(
    io: &mut K,
    fd: i32,
    before: Ghost<K>,
    opened: Ghost<K>,
) -> Option<i32> {
    proof_decl! { let ghost queried = *io; }
    let result = tcgetpgrp(io, Probe::Opened(fd)).ok();
    proof! { native_commit::retain(&opened@,&queried,io); }
    release_terminal(io, fd, before, opened);
    result
}

#[verus_spec(r =>
    requires terminal_scope(&before@,old(io)), retains(&closed@,old(io)),
    ensures terminal_scope(&before@,final(io)), final(io).target() == old(io).target(),
        retains(&closed@,final(io)),
        final(io).history() == old(io).history().push(final(io).history().last()),
        final(io).history().last().0 == tty_ioc(old(io).target(),stream_fd(stream)),
        r == (positive_group(final(io).history().last().1) is Some),
)]
fn probe_stream<K: Observed>(io: &mut K, stream: Stream, before: Ghost<K>, closed: Ghost<K>) -> bool {
    proof_decl! { let ghost released = *io; }
    let result = include!(concat!(env!("NATIVE_GROUP"), "/observe-stream.rs"));
    proof! {
        carry_scope(&before@,&released,io);
        native_commit::retain(&closed@,&released,io);
    }
    result
}

#[verus_spec(r =>
    ensures selected(old(io),final(io),r), r matches Group::Shared(pgid) ==> pgid > 0,
)]
pub(super) fn choose_observed<K: Observed>(io: &mut K) -> Group {
    proof_decl! { let ghost before = *io; }
    include!(concat!(env!("NATIVE_GROUP"), "/observe-choice.rs"))
}

#[verus_spec(r =>
    requires fd is Opened ==> current_slots(old(io)).contains_key(fd.slot() as u32),
    ensures exists|sample:Result<i32,i32>| #[trigger] foreground_read(old(io),final(io),fd.slot(),sample)
            && r == decoded(sample)
            && (r matches Ok(pgid) ==> pgid > 0),
        retains(old(io),final(io)), current_slots(old(io)) == current_slots(final(io)),
        final(io).history() == old(io).history().push(final(io).history().last()),
        final(io).history().last().0 == tty_ioc(old(io).target(),fd.slot()),
        r.is_ok() == (positive_group(final(io).history().last().1) is Some),
        r matches Ok(group) ==> positive_group(final(io).history().last().1) == Some(group),
        final(io).target() == old(io).target(), final(io).checks_ub() == old(io).checks_ub(),
        final(io).pipe_history() == old(io).pipe_history(),
)]
fn tcgetpgrp<K: Observed>(io: &mut K, fd: Probe) -> Result<i32, i32> {
    let nr = match io.open_target().architecture() {
        crate::native_commit::Abi::Arm => IOCTL_ARM,
        crate::native_commit::Abi::X86 => IOCTL_X86,
    };
    proof_decl! { let ghost start = *io; }
    let raw = include!(concat!(env!("NATIVE_GROUP"), "/raw-ioctl.rs"));
    proof! {
        assert(io.history().take(start.history().len() as int) =~= start.history());
    }
    include!(concat!(env!("NATIVE_GROUP"), "/ioctl.rs"))
}

#[verus_spec(ensures *final(command) == (Command { pgroup: Some(pgroup), ..*old(command) }),)]
fn process_group(command: &mut Command, pgroup: i32) {
    include!(concat!(env!("NATIVE_GROUP"), "/set-group.rs"));
}

#[verus_spec(ensures *final(command) == (Command { pgroup: Some(group.configured()), ..*old(command) }),)]
pub(super) fn configure(command: &mut Command, group: Group) {
    include!(concat!(env!("NATIVE_GROUP"), "/configure.rs"));
}

#[verus_spec(r =>
    ensures terminal_scope(old(io),final(io)), final(command).pgroup == Some(r.configured()),
        r matches Group::Shared(pgid) ==> pgid > 0,
)]
fn choose_and_configure<K: Observed>(io: &mut K, command: &mut Command) -> Group {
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
    ensures terminal_scope(old(parent),final(parent)),
        final(child).requests() == old(child).requests().push((0,r.0.configured())),
        final(child).group() == match r.1 {
            Ok(()) => match r.0 { Group::Shared(pgid) => pgid, Group::ChildLed => old(child).pid() },
            Err(_) => old(child).group(),
        },
)]
fn configured_child<P: Observed, C: Child>(
    parent: &mut P,
    command: &mut Command,
    child: &mut C,
) -> (Group, Result<(), i32>) {
    let choice = choose_and_configure(parent, command);
    let outcome = child_configure(child, command);
    (choice, outcome)
}
