//! Refine the private Linux channel used by Rust's ordinary supervised fork.

use crate::inheritance::{DescriptorTable, Table, retains};
#[cfg(pinned_response)]
use crate::native_invocation::Running;
#[cfg(pinned_response)]
use crate::native_pipes::native_parent;
use crate::pre_exec::{
    decode_error, encode_error, frame_footer, os_errno, packet, packet_errno, packet_roundtrip,
    valid_packet_footer,
};
#[cfg(pinned_response)]
use crate::staged::OpenFile;
use crate::stdio_guard::occupied as reserved_stdio;
#[cfg(pinned_response)]
use crate::supervised_command::{Child, ChildState};
use crate::{
    child_setup, command_setup, fork_mask, native_group, native_invocation, native_pipes,
    supervised_command,
};
use vstd::prelude::*;

macro_rules! pinned {
    ($name:literal) => {
        include!(concat!(env!("RUST_PRE_EXEC"), "/channel-", $name, ".rs"))
    };
}

macro_rules! remember_recv {
    ($after:expr, $prior:expr, $start:expr, $input:expr) => {
        proof! {
            extend($prior@, $after, $start,
                Event::Receive($input, 0, Err(EINTR), None));
        }
    };
}

macro_rules! finish_recv {
    ($after:expr, $prior:expr, $start:expr, $input:expr, $body:expr, $received:expr) => {
        proof! {
            let interrupt = Event::Receive($input, 0, Err(EINTR), None);
            let final_event = Event::Receive($input, 0, $received, payload($received, $body@));
            finish($prior@, $after, $start, interrupt, final_event);
        }
    };
}

macro_rules! remember_wait {
    ($after:expr,$prior:expr,$start:expr,$pid:expr,$flags:expr) => {
        proof! { extend($prior@,$after,$start,Event::Wait($pid,$flags,Err(EINTR),None)); }
    };
}

macro_rules! finish_wait {
    ($after:expr,$prior:expr,$start:expr,$pid:expr,$flags:expr,$r:expr) => {
        proof! {
            finish($prior@, $after, $start,
                Event::Wait($pid,$flags,Err(EINTR),None), $after.last());
        }
    };
}

pub(super) const EINTR: i32 = 4;
const AF_UNIX: i32 = 1;
const SOCK_SEQPACKET: i32 = 5;
const SOCK_CLOEXEC: i32 = 0x80000;

verus! {

pub(super) enum Event {
    SocketPair(i32,i32,i32,Result<(i32,i32),i32>),
    ReadLock(InheritedEnvironment),
    Fork(Result<i32,i32>,Option<ForkOrigin>),
    Unlock(InheritedEnvironment),
    AlwaysAbort,
    ForgetLock(InheritedEnvironment),
    Close(i32),
    Receive(i32,i32,Result<usize,i32>,Option<Seq<u8>>),
    Wait(i32,i32,Result<i32,i32>,Option<i32>),
    Send(i32,Seq<u8>,Result<usize,i32>),
}

pub(super) enum Fault { Footer, Read(i32), Short, Wait(i32) }

pub(super) enum Outcome { Admit(i32), Error(i32), Panic(Fault) }

enum ChildEnd { Exit(i32), Abort }

pub(super) closed spec fn payload(reply: Result<usize,i32>, bytes: Seq<u8>) -> Option<Seq<u8>> {
    match reply { Ok(n) if n > 0 => Some(bytes.take(n as int)), _ => None }
}

pub(super) closed spec fn received(reply: Result<i32,i32>, word: i32) -> Option<i32> {
    if reply is Ok { Some(word) } else { None }
}

spec fn pair_at(table: DescriptorTable, input: i32, output: i32) -> bool {
    &&& input >= 0 && output >= 0 && input != output
    &&& table.contains_key(input as u32)
    &&& table.contains_key(output as u32)
    &&& table[input as u32].description != table[output as u32].description
    &&& table[input as u32].close_on_exec && table[output as u32].close_on_exec
}

pub(super) closed spec fn added_pair(before: DescriptorTable, after: DescriptorTable,
    flags: i32, r: Result<(i32,i32),i32>) -> bool
{
    match r {
        Err(_) => after == before,
        Ok((input,output)) => {
            &&& input >= 0 && output >= 0 && input != output
            &&& !before.contains_key(input as u32)
            &&& !before.contains_key(output as u32)
            &&& after.contains_key(input as u32) && after.contains_key(output as u32)
            &&& after[input as u32].description != after[output as u32].description
            &&& forall|fd: u32| before.contains_key(fd) ==> (
                (#[trigger] before[fd]).description != after[input as u32].description
                && before[fd].description != after[output as u32].description)
            &&& after[input as u32].close_on_exec == (flags & SOCK_CLOEXEC != 0)
            &&& after[output as u32].close_on_exec == (flags & SOCK_CLOEXEC != 0)
            &&& after == before.insert(input as u32,after[input as u32])
                .insert(output as u32,after[output as u32])
        },
    }
}

// The success branches of one kernel fork identify the same newborn
// process. PID remains the actual libc return on the parent branch.
pub(super) type Birth = (int,i32);

pub(super) type InheritedEnvironment = (usize,crate::execvp::Words);

pub(super) type ForkOrigin = (Birth,native_pipes::ForkFields,DescriptorTable,InheritedEnvironment,
    Option<supervised_command::Env>,Option<fork_mask::Receipt>);

pub(super) open spec fn reports_parent_fork(origin:ForkOrigin,pid:i32) -> bool {
    origin.5 matches Some(receipt) && fork_mask::captured(receipt) && receipt.fork.1 == Ok(pid)
}

pub(super) enum Perspective { Parent, Child }

pub(super) closed spec fn fork_masks(view:Perspective,r:Result<i32,i32>,origin:Option<ForkOrigin>) -> bool {
    match (view,r,origin) {
        (Perspective::Parent,Ok(pid),Some(fields)) => reports_parent_fork(fields,pid),
        (Perspective::Parent,Ok(_),None) => false,
        _ => true,
    }
}

pub(super) closed spec fn observed_fork(view: Perspective, reply: Result<i32,i32>, birth: Option<Birth>) -> bool {
    match (view,reply,birth) {
        (Perspective::Parent,Ok(pid),Some((_,newborn))) => pid > 0 && newborn == pid,
        (Perspective::Parent,Err(_),None) => true,
        (Perspective::Child,Ok(0),Some((_,newborn))) => newborn > 0,
        _ => false,
    }
}

pub(super) trait Linux: Table {
    type History;
    type EnvGuard;
    spec fn pipe_history(&self) -> Self::History;
    spec fn locked_environment(guard: &Self::EnvGuard) -> InheritedEnvironment;
    spec fn trace(&self) -> Seq<Event>;
    spec fn recv_interrupts(&self) -> nat;
    spec fn wait_interrupts(&self) -> nat;

    fn raw_socketpair(&mut self,family: i32, flags: i32, protocol: i32)
        -> (r: Result<(i32,i32),i32>)
        ensures final(self).pipe_history() == old(self).pipe_history(),
            final(self).trace() == old(self).trace().push(
            Event::SocketPair(family,flags,protocol,r)),
            added_pair(old(self).table(),final(self).table(),flags,r);

    fn env_read_lock(&mut self) -> (guard: Self::EnvGuard)
        ensures final(self).pipe_history() == old(self).pipe_history(),
            final(self).table() == old(self).table(),
            final(self).trace() == old(self).trace().push(Event::ReadLock(Self::locked_environment(&guard)));

    fn unlock_environment(&mut self, guard: Self::EnvGuard)
        ensures final(self).pipe_history() == old(self).pipe_history(),
            final(self).table() == old(self).table(),
            final(self).trace() == old(self).trace().push(Event::Unlock(Self::locked_environment(&guard)));

    fn always_abort(&mut self)
        ensures final(self).pipe_history() == old(self).pipe_history(),
            final(self).table() == old(self).table(),
            final(self).trace() == old(self).trace().push(Event::AlwaysAbort);

    fn forget_environment(&mut self, guard: Self::EnvGuard)
        ensures final(self).pipe_history() == old(self).pipe_history(),
            final(self).table() == old(self).table(),
            final(self).trace() == old(self).trace().push(Event::ForgetLock(Self::locked_environment(&guard)));

    // The positive return names the single child with the same descriptor
    // descriptions and locked environment. The other return is in that child.
    fn raw_fork(&mut self, view: Ghost<Perspective>, command: Ghost<native_pipes::ForkFields>,
        override_env: Ghost<Option<supervised_command::Env>>, guard: &Self::EnvGuard)
        -> (r: Result<i32,i32>)
        requires old(self).trace().last() == Event::ReadLock(Self::locked_environment(guard)),
        ensures final(self).pipe_history() == old(self).pipe_history(),
            ({
                let origin = final(self).trace().last()->Fork_1;
                &&& final(self).trace() == old(self).trace().push(Event::Fork(r,origin))
                &&& observed_fork(view@,r,match origin { Some(fields) => Some(fields.0), None => None })
                &&& origin matches Some(fields) ==> fields.1 == command@ && fields.2 == old(self).table()
                    && fields.3 == Self::locked_environment(guard) && fields.4 == override_env@
                &&& fork_masks(view@,r,origin)
            }),
            final(self).table() == old(self).table();

    fn release(&mut self,fd: i32)
        requires fd >= 0, old(self).table().contains_key(fd as u32),
        ensures final(self).pipe_history() == old(self).pipe_history(),
            final(self).trace() == old(self).trace().push(Event::Close(fd)),
            final(self).table() == old(self).table().remove(fd as u32);

    fn recv(&mut self,fd: i32, bytes: &mut [u8;8], flags: i32) -> (r: Result<usize,i32>)
        ensures final(self).pipe_history() == old(self).pipe_history(),
            final(self).trace() == old(self).trace().push(
            Event::Receive(fd,flags,r,payload(r,final(bytes)@))),
            final(self).table() == old(self).table(),
            r matches Ok(n) ==> n <= 8,
            r == Err(EINTR) ==> final(self).recv_interrupts() < old(self).recv_interrupts();

    fn waitpid(&mut self,pid: i32,status: &mut i32,flags: i32) -> (r: Result<i32,i32>)
        requires pid > 0, flags == 0,
        ensures final(self).pipe_history() == old(self).pipe_history(),
            final(self).trace() == old(self).trace().push(
            Event::Wait(pid,flags,r,received(r,*final(status)))),
            final(self).table() == old(self).table(),
            r matches Ok(observed) ==> observed == pid,
            r == Err(EINTR) ==> final(self).wait_interrupts() < old(self).wait_interrupts();

    fn write(&mut self,fd: i32,bytes: &[u8;8]) -> (r: Result<usize,i32>)
        requires fd >= 0, old(self).table().contains_key(fd as u32),
        ensures final(self).pipe_history() == old(self).pipe_history(),
            final(self).trace() == old(self).trace().push(Event::Send(fd,bytes@,r)),
            final(self).table() == old(self).table(),
            r matches Ok(n) ==> n == 8;
}

spec fn repeat(trace: Seq<Event>, start: Seq<Event>, event: Event) -> bool {
    &&& start.is_prefix_of(trace)
    &&& forall|i: int| start.len() <= i < trace.len() ==> #[trigger] trace[i] == event
}

spec fn completed(trace: Seq<Event>, start: Seq<Event>, interrupted: Event, last: Event) -> bool {
    &&& trace.len() > start.len()
    &&& repeat(trace.drop_last(),start,interrupted)
    &&& trace.last() == last
    &&& last != interrupted
}

proof fn extend(prior: Seq<Event>, after: Seq<Event>, start: Seq<Event>, event: Event)
    requires repeat(prior,start,event), after == prior.push(event),
    ensures repeat(after,start,event),
{
    assert(start.is_prefix_of(after));
    assert forall|i: int| start.len() <= i < after.len() implies #[trigger] after[i] == event by {
        if i < prior.len() { assert(after[i] == prior[i]); }
    }
}

proof fn finish(prior: Seq<Event>, after: Seq<Event>, start: Seq<Event>,
    interrupted: Event, last: Event)
    requires repeat(prior,start,interrupted), after == prior.push(last), last != interrupted,
    ensures completed(after,start,interrupted,last), start.is_prefix_of(after),
{
    assert(after.drop_last() =~= prior);
}

spec fn same_recv<K: Linux>(io: &K, start: Seq<Event>, fd: i32) -> bool {
    repeat(io.trace(),start,Event::Receive(fd,0,Err(EINTR),None))
}

spec fn same_wait<K: Linux>(io: &K, start: Seq<Event>, pid: i32, flags: i32) -> bool {
    repeat(io.trace(),start,Event::Wait(pid,flags,Err(EINTR),None))
}

fn socketpair<K: Linux>(io: &mut K, fam: i32, ty: i32) -> (r: Result<(i32,i32),i32>)
    ensures final(io).pipe_history() == old(io).pipe_history(),
        final(io).trace() == old(io).trace().push(
        Event::SocketPair(fam,ty|SOCK_CLOEXEC,0,r)),
        added_pair(old(io).table(),final(io).table(),ty|SOCK_CLOEXEC,r),
{
    pinned!("socketpair")
}

fn allocate<K: Linux>(io: &mut K) -> (r: Result<(i32,i32),i32>)
    ensures final(io).pipe_history() == old(io).pipe_history(),
        final(io).trace() == old(io).trace().push(
        Event::SocketPair(AF_UNIX,SOCK_SEQPACKET|SOCK_CLOEXEC,0,r)),
        added_pair(old(io).table(),final(io).table(),SOCK_SEQPACKET|SOCK_CLOEXEC,r),
        r matches Ok((input,output)) ==> pair_at(final(io).table(),input,output),
{
    let reply = pinned!("allocate");
    proof { assert((SOCK_SEQPACKET|SOCK_CLOEXEC)&SOCK_CLOEXEC == SOCK_CLOEXEC) by (bit_vector); }
    reply
}

fn fork<K: Linux>(io: &mut K, view: Ghost<Perspective>, command: Ghost<native_pipes::ForkFields>,
    override_env: Ghost<Option<supervised_command::Env>>, guard: &K::EnvGuard)
    -> (r: Result<i32,i32>)
    requires old(io).trace().last() == Event::ReadLock(K::locked_environment(guard)),
    ensures final(io).pipe_history() == old(io).pipe_history(),
        ({
            let origin = final(io).trace().last()->Fork_1;
            &&& final(io).trace() == old(io).trace().push(Event::Fork(r,origin))
            &&& observed_fork(view@,r,match origin { Some(fields) => Some(fields.0), None => None })
            &&& origin matches Some(fields) ==> fields.1 == command@ && fields.2 == old(io).table()
                && fields.3 == K::locked_environment(guard) && fields.4 == override_env@
            &&& fork_masks(view@,r,origin)
        }),
        final(io).table() == old(io).table(),
{
    pinned!("fork")
}

fn read<K: Linux>(io: &mut K, input: i32, bytes: &mut [u8;8]) -> (r: Result<usize,i32>)
    ensures final(io).pipe_history() == old(io).pipe_history(),
        final(io).table() == old(io).table(),
        completed(final(io).trace(),old(io).trace(),Event::Receive(input,0,Err(EINTR),None),
            Event::Receive(input,0,r,payload(r,final(bytes)@))),
{
    let ghost start = io.trace();
    pinned!("read")
}

fn wait_retry<K: Linux>(io: &mut K,pid: i32,status: &mut i32,flags: i32)
    -> (r: Result<i32,i32>)
    requires pid > 0, flags == 0,
    ensures final(io).pipe_history() == old(io).pipe_history(),
        final(io).table() == old(io).table(),
        completed(final(io).trace(),old(io).trace(),Event::Wait(pid,flags,Err(EINTR),None),
            Event::Wait(pid,flags,r,received(r,*final(status)))),
        r matches Ok(observed) ==> observed == pid,
{
    let ghost start = io.trace();
    pinned!("wait-retry")
}

spec fn reaped(trace: Seq<Event>,start: Seq<Event>,pid: i32,reply: Result<i32,i32>) -> bool {
    let (r,status) = match reply { Ok(word) => (Ok(pid),Some(word)), Err(e) => (Err(e),None) };
    completed(trace,start,Event::Wait(pid,0,Err(EINTR),None),Event::Wait(pid,0,r,status))
}

fn reap<K: Linux>(io: &mut K,pid: i32) -> (r: Result<i32,i32>)
    requires pid > 0,
    ensures final(io).pipe_history() == old(io).pipe_history(),
        final(io).table() == old(io).table(), reaped(final(io).trace(),old(io).trace(),pid,r),
{
    pinned!("wait")
}

fn valid_footer(bytes: &[u8;8]) -> (ok: bool)
    ensures ok == valid_packet_footer(bytes@),
{
    let footer = frame_footer();
    let ok = bytes[4] == footer[0] && bytes[5] == footer[1]
        && bytes[6] == footer[2] && bytes[7] == footer[3];
    proof {
        if ok { assert(bytes@.skip(4) =~= seq![b'N',b'O',b'E',b'X']); }
    }
    ok
}

spec fn needs_wait(reply: Result<usize,i32>, bytes: Seq<u8>) -> bool {
    reply != Ok(0) && (reply != Ok(8) || valid_packet_footer(bytes))
}

spec fn observed(reply: Result<usize,i32>, bytes: Seq<u8>, pid: i32,
    waited: Option<Result<i32,i32>>) -> Outcome
{
    if let Some(Err(e)) = waited { Outcome::Panic(Fault::Wait(e)) }
    else {
        match reply {
            Ok(0) => Outcome::Admit(pid),
            Ok(8) => if valid_packet_footer(bytes) { Outcome::Error(packet_errno(bytes)) }
                else { Outcome::Panic(Fault::Footer) },
            Ok(_) => Outcome::Panic(Fault::Short),
            Err(e) => Outcome::Panic(Fault::Read(e)),
        }
    }
}

fn resolve<K: Linux>(io: &mut K,pid: i32,read: Result<usize,i32>,bytes: &[u8;8])
    -> (outcome: Outcome)
    requires pid > 0, read != Err(EINTR),
    ensures final(io).pipe_history() == old(io).pipe_history(),
        final(io).table() == old(io).table(),
        if needs_wait(read,bytes@) {
            exists|w: Result<i32,i32>| #[trigger] reaped(final(io).trace(),old(io).trace(),pid,w)
                && outcome == observed(read,bytes@,pid,Some(w))
        } else {
            final(io).trace() == old(io).trace() && outcome == observed(read,bytes@,pid,None)
        },
{
    pinned!("resolve")
}

fn send_error<K: Linux>(io: &mut K, output: i32, raw: Option<i32>) -> (end: ChildEnd)
    requires output >= 0, old(io).table().contains_key(output as u32),
    ensures final(io).pipe_history() == old(io).pipe_history(),
        final(io).table() == old(io).table(),
        final(io).trace().len() == old(io).trace().len() + 1,
        old(io).trace().is_prefix_of(final(io).trace()),
        final(io).trace().last() matches Event::Send(fd, bytes, reply)
            && fd == output && packet(bytes,os_errno(raw))
            && end == if reply == Ok(8usize) { ChildEnd::Exit(1) } else { ChildEnd::Abort },
{
    let bytes = encode_error(raw);
    pinned!("send")
}

enum HookDisposition { Continue, Terminal(ChildEnd) }

fn supervisor_terminal<
    K: Linux,
    D: crate::launch::ParentDeath<Error = i32>,
    S: crate::signals::SignalIo<
        Error = i32, Mask = crate::native_delivery::Mask, Child = crate::native_signals::Action,
    >,
>(
    io: &mut K, output: i32, fork: Ghost<native_pipes::ForkFields>, command: &native_pipes::Command,
    setup: Ghost<crate::launch::ChildSetup<crate::native_delivery::Mask,crate::native_signals::Action>>,
    death: &mut D, signals: &mut S,
) -> (decision: HookDisposition)
    requires fork@ == command.fork_fields(),
        command.hooks@.len() > 0,
        command.hooks@.last() == native_pipes::CommandHook::Supervisor(setup@),
        old(death).phase() is BeforeRegistration,
        old(signals).phase() == crate::signals::Phase::Ready(setup@.saved().1,setup@.saved().2),
        output >= 3, old(io).table().contains_key(output as u32),
    ensures final(io).table() == old(io).table(),
        match crate::launch::child_reply(&setup@,final(death).phase(),final(signals).phase()) {
            Some(Ok(crate::launch::ChildStep::Exec)) => decision is Continue
                && final(io).trace() == old(io).trace(),
            Some(Ok(crate::launch::ChildStep::Exit(code))) =>
                decision == HookDisposition::Terminal(ChildEnd::Exit(code))
                && final(io).trace() == old(io).trace(),
            Some(Err(errno)) => final(io).trace().drop_last() == old(io).trace()
                && final(io).trace().len() == old(io).trace().len() + 1
                && (final(io).trace().last() matches Event::Send(fd, bytes, reply)
                    && fd == output && packet(bytes,errno)
                    && decision == HookDisposition::Terminal(
                        if reply == Ok(8usize) { ChildEnd::Exit(1) } else { ChildEnd::Abort })),
            None => false,
        },
{
    match crate::pre_exec::retained_callback(fork,command,setup,death,signals) {
        Err(errno) => HookDisposition::Terminal(send_error(io,output,Some(errno))),
        Ok(crate::launch::ChildStep::Exit(code)) => HookDisposition::Terminal(ChildEnd::Exit(code)),
        Ok(crate::launch::ChildStep::Exec) => HookDisposition::Continue,
    }
}

spec fn terminal_writer(trace: Seq<Event>, before: Seq<Event>, output: i32,
    end: Option<ChildEnd>, step: Option<Result<crate::launch::ChildStep,i32>>) -> bool {
    if trace == before {
        match end {
            None => step == Some(Ok(crate::launch::ChildStep::Exec)),
            Some(ChildEnd::Exit(code)) => step == Some(Ok(crate::launch::ChildStep::Exit(code))),
            Some(ChildEnd::Abort) => false,
        }
    } else {
        &&& trace.drop_last() == before
        &&& !(step matches Some(Ok(crate::launch::ChildStep::Exit(_))))
        &&& trace.last() matches Event::Send(fd,bytes,reply)
            && fd == output
            && (step matches Some(Err(errno)) ==> packet(bytes,errno))
            && end == Some(if reply == Ok(8usize) { ChildEnd::Exit(1) } else { ChildEnd::Abort })
    }
}

#[cfg(pinned_response)]
type ChildTransfer<C> = Result<Ghost<(C,native_pipes::Command,Seq<supervised_command::Effect>)>,ChildEnd>;

// Split the pinned Rust closure loop at its registered last slot. The
// invocation receipt ties its group, all preceding slots, and the supervisor
// capture to the command that prepared stdio and will transfer the image.
#[cfg(pinned_response)]
fn supervised_child_command<
    K: Linux, I: command_setup::Linux,
    C: native_parent::CallerHooks + native_pipes::ForkChild, G: native_group::Child, P: native_invocation::Linux,
    D: crate::launch::ParentDeath<Error = i32>,
    S: crate::signals::SignalIo<
        Error = i32, Mask = crate::native_delivery::Mask, Child = crate::native_signals::Action,
    >,
>(
    io: &mut K, output: i32, fork: Ghost<native_pipes::ForkFields>, command: native_pipes::Command,
    config: child_setup::Configuration, env: Option<&supervised_command::Env>,
    ids: &mut I, mut directory: C, group: &mut G, pipe: &mut P,
    setup: Ghost<crate::launch::ChildSetup<crate::native_delivery::Mask,crate::native_signals::Action>>,
    death: &mut D, signals: &mut S,
) -> (end: ChildTransfer<C>)
    requires child_setup::admissible(child_setup::Inputs { command: &command, config },directory.table()), old(group).pid() > 0,
        fork@ == command.fork_fields(),
        command.line.live(), supervised_command::live_override(env),
        directory.pid() == old(group).pid(),
        command.hooks@.len() > 0,
        native_parent::owns_prefix(&command,directory.table().remove(output as u32)),
        command.hooks@.last() == native_pipes::CommandHook::Supervisor(setup@),
        old(death).phase() is BeforeRegistration,
        old(signals).phase() == crate::signals::Phase::Ready(setup@.saved().1,setup@.saved().2),
        !(old(pipe).errno_state() is Pending),
        old(pipe).image().1 != native_invocation::libc::SIG_ERR,
        output >= 3, old(io).table() == directory.table(),
        old(io).table().contains_key(output as u32),
        old(io).table()[output as u32].close_on_exec,
    ensures final(io).table() == old(io).table(),
        final(group).pid() == old(group).pid(),
        terminal_writer(final(io).trace(),old(io).trace(),output,match end {
            Err(stop) => Some(stop), Ok(_) => None,
        },
            crate::launch::child_reply(&setup@,final(death).phase(),final(signals).phase())),
        end matches Ok(state) ==> {
            let (child,invocation,hooks) = state@;
            &&& invocation.fork_fields() == fork@
            &&& invocation.hooks@.len() > 0
            &&& invocation.hooks@.len() > 1 ==> native_parent::lease_enabled(
                invocation.hooks@[invocation.hooks@.len()-2],child.table())
            &&& supervised_command::hook_run(hooks,(invocation.hooks@.len()-1) as usize,Ok(()))
            &&& installed_from_command(&child,fork@)
            &&& installed_override(&child,borrowed(env))
            &&& supervised_command::installed_image(&child).5.0 == directory.pid()
            &&& !supervised_command::installed_image(&child).3.contains_key(output as u32)
        },
{
    proof {
        let inherited = directory.table().remove(output as u32);
        native_parent::outside_prefix(&command,inherited,output as u32);
    }
    macro_rules! observe_slot {
        () => {
            proof! {
                let before = old(io).table();
                let after = directory.table();
                let fd = output as u32;
                assert(native_pipes::same_high(before,after));
                assert(after.contains_key(fd));
                assert(after[fd] == before[fd]);
            }
        };
    }
    macro_rules! observe_transfer {
        ($child:expr, $command:expr, $argv:expr, $hooks:expr, $early:expr) => {{
            proof! {
                let state = &$child;
                let invocation = &$command;
                assert(invocation.fork_fields() == fork@);
                assert(invocation.hooks@.len() > 0);
                assert(invocation.hooks@.len() > 1 ==> native_parent::lease_enabled(
                    invocation.hooks@[invocation.hooks@.len()-2],state.table()));
                if let Ok(unit) = $early { assert(unit == ()); }
                assert($early == Ok(()));
                assert(supervised_command::hook_run($hooks@,(invocation.hooks@.len()-1) as usize,$early));
                assert(supervised_command::successful_replacement(state,$argv@.map_values(|word:Vec<u8>| word@)));
                assert(installed_from_command(state,fork@));
                assert(installed_override(state,borrowed(env)));
                let image = supervised_command::installed_image(state);
                crate::exec_runtime::installed_descriptor(
                    image,(state.table(),image.4),image.5,output as u32);
                assert(!image.3.contains_key(output as u32));
            }
            Ok(verus_exec_expr!(Ghost(($child,$command,$hooks@))))
        }};
    }
    include!(concat!(env!("RUST_EXEC_TAIL"), "/supervised-fork-command.rs"))
}

#[cfg(pinned_response)]
spec fn installed_from_command<C:Child>(child: &C,fork: native_pipes::ForkFields) -> bool {
    &&& child.trace().last() matches supervised_command::Effect::Exec(program,argv,_,_,outcome)
        && (program,argv) == fork.2
        && supervised_command::transfer(outcome,Ok(()),child.table())
}

pub(super) open spec fn borrowed(env: Option<&supervised_command::Env>) -> Option<supervised_command::Env> {
    match env { Some(rows) => Some(*rows), None => None }
}

#[cfg(pinned_response)]
spec fn installed_override<C:Child>(child: &C,env: Option<supervised_command::Env>) -> bool {
    env matches Some(rows) ==>
        supervised_command::environment_replaced(supervised_command::installed_image(child),rows@)
}

// The ordinary peer can queue just its single error record. The channel
// contract describes what an actual successful recv transfers. Hard errors
// are still handled by resolve. There is no zero-length record in this role.
spec fn from_peer(message: Option<Seq<u8>>, closed: bool,
    reply: Result<usize,i32>, bytes: Seq<u8>) -> bool
{
    match reply {
        Ok(0) => closed && message is None,
        Ok(n) => message matches Some(record) && n == record.len() && bytes.take(n as int) == record,
        Err(_) => true,
    }
}

proof fn ordinary_receive(message: Option<Seq<u8>>, closed: bool,
    raw: Option<i32>, reply: Result<usize,i32>, bytes: Seq<u8>)
    requires from_peer(message,closed,reply,bytes), bytes.len() == 8,
        message matches Some(record) ==> packet(record,os_errno(raw)),
    ensures
        reply == Ok(0) ==> message is None && closed,
        reply matches Ok(n) && n != 0 ==>
            (reply == Ok(8) && packet_errno(bytes) == os_errno(raw)
                && valid_packet_footer(bytes)),
{
    if let Ok(n) = reply {
        if n != 0 {
            let record = message->Some_0;
            assert(record.len() == 8);
            assert(bytes.take(8) =~= bytes);
            packet_roundtrip(record,os_errno(raw));
        }
    }
}

spec fn resolved(start: Seq<Event>, trace: Seq<Event>,
    pid: i32, r: Result<usize,i32>, bytes: Seq<u8>, outcome: Outcome) -> bool
{
    if needs_wait(r,bytes) {
        exists|w: Result<i32,i32>| #[trigger] reaped(trace,start,pid,w)
            && outcome == observed(r,bytes,pid,Some(w))
    } else {
        trace == start && outcome == observed(r,bytes,pid,None)
    }
}

spec fn report(start: Seq<Event>, trace: Seq<Event>,
    input: i32, output: i32, pid: i32, result: Outcome) -> bool
{
    exists|after_read: Seq<Event>, after_resolve: Seq<Event>, reply: Result<usize,i32>, body: Seq<u8>|
        completed(after_read,start.push(Event::Close(output)),
            Event::Receive(input,0,Err(EINTR),None),
            Event::Receive(input,0,reply,payload(reply,body)))
        && resolved(after_read,after_resolve,pid,reply,body,result)
        && if result is Panic { trace == after_resolve }
            else { trace == after_resolve.push(Event::Close(input)) }
}

proof fn prove_report_prefix(start: Seq<Event>, trace: Seq<Event>,
    input: i32,output: i32,pid: i32,result: Outcome)
    requires report(start,trace,input,output,pid,result),
    ensures start.is_prefix_of(trace),
{
    let (read,settled,reply,body) = choose|read: Seq<Event>, settled: Seq<Event>,
        reply: Result<usize,i32>, body: Seq<u8>|
        completed(read,start.push(Event::Close(output)),
            Event::Receive(input,0,Err(EINTR),None),
            Event::Receive(input,0,reply,payload(reply,body)))
        && resolved(read,settled,pid,reply,body,result)
        && if result is Panic { trace == settled } else { trace == settled.push(Event::Close(input)) };
    let closed = start.push(Event::Close(output));
    assert(closed.is_prefix_of(read.drop_last()));
    assert(read.drop_last().is_prefix_of(read));
    assert(start.is_prefix_of(read)) by {
        assert forall|i: int| 0 <= i < start.len() implies #[trigger] read[i] == start[i] by {
            assert(read[i] == read.drop_last()[i]);
            assert(read.drop_last()[i] == closed[i]);
        }
    }
    if needs_wait(reply,body) {
        let w = choose|w: Result<i32,i32>| #[trigger] reaped(settled,read,pid,w)
            && result == observed(reply,body,pid,Some(w));
        assert(read.is_prefix_of(settled.drop_last()));
        assert(settled.drop_last().is_prefix_of(settled));
        assert(read.is_prefix_of(settled));
    } else {
        assert(read == settled);
    }
    assert(start.is_prefix_of(settled));
    assert(settled.is_prefix_of(trace));
}

fn parent_close<K: Linux>(io: &mut K, output: i32)
    requires output >= 0, old(io).table().contains_key(output as u32),
    ensures final(io).pipe_history() == old(io).pipe_history(),
        final(io).trace() == old(io).trace().push(Event::Close(output)),
        final(io).table() == old(io).table().remove(output as u32),
{
    pinned!("parent-close");
}

fn child_close<K: Linux>(io: &mut K, input: i32)
    requires input >= 0, old(io).table().contains_key(input as u32),
    ensures final(io).pipe_history() == old(io).pipe_history(),
        final(io).trace() == old(io).trace().push(Event::Close(input)),
        final(io).table() == old(io).table().remove(input as u32),
{
    pinned!("child-close");
}

fn parent_channel<K: Linux>(io: &mut K,input: i32,output: i32,pid: i32)
    -> (result: Outcome)
    requires pair_at(old(io).table(),input,output), pid > 0,
    ensures final(io).pipe_history() == old(io).pipe_history(),
        report(old(io).trace(),final(io).trace(),input,output,pid,result),
        result is Admit ==> result == Outcome::Admit(pid),
        final(io).table() == if result is Panic { old(io).table().remove(output as u32) }
            else { old(io).table().remove(output as u32).remove(input as u32) },
{
    let ghost start = io.trace();
    parent_close(io,output);
    let mut bytes = pinned!("receive-buffer");
    let read = read(io,input,&mut bytes);
    let ghost after_read = io.trace();
    let result = resolve(io,pid,read,&bytes);
    let ghost after_resolve = io.trace();
    proof {
        assert(resolved(after_read,after_resolve,pid,read,bytes@,result));
        if result is Admit {
            assert(result == Outcome::Admit(pid));
        }
    }
    // The ordinary return drops input. Exceptional unwinding and abort have
    // separate runtime contracts and the observable prefix ends at panic.
    if let Outcome::Panic(_) = result {
    } else {
        io.release(input);
    }
    proof {
        assert(exists|after_read: Seq<Event>, settled: Seq<Event>, r: Result<usize,i32>, body: Seq<u8>|
            completed(after_read,start.push(Event::Close(output)),
                Event::Receive(input,0,Err(EINTR),None),
                Event::Receive(input,0,r,payload(r,body)))
            && resolved(after_read,settled,pid,r,body,result)
            && if result is Panic { io.trace() == settled }
                else { io.trace() == settled.push(Event::Close(input)) });
    }
    result
}

fn drop_pair<K: Linux>(io: &mut K,input: i32,output: i32)
    requires pair_at(old(io).table(),input,output),
    ensures final(io).pipe_history() == old(io).pipe_history(),
        final(io).table() == old(io).table().remove(output as u32).remove(input as u32),
        final(io).trace() == old(io).trace().push(Event::Close(output)).push(Event::Close(input)),
{
    io.release(output);
    io.release(input);
}

proof fn unpair(before: DescriptorTable, after: DescriptorTable, input: i32,output: i32)
    requires added_pair(before,after,SOCK_SEQPACKET|SOCK_CLOEXEC,Ok((input,output))),
    ensures after.remove(output as u32).remove(input as u32) == before,
{
    assert(after.remove(output as u32).remove(input as u32) =~= before);
}

pub(super) enum LaunchSide { Parent(Outcome), Child { output: i32 } }

pub(super) closed spec fn launch_trace(start: Seq<Event>, trace: Seq<Event>, side: LaunchSide) -> bool {
    let next = start.len() as int;
    &&& start.is_prefix_of(trace)
    &&& trace.len() > next
    &&& match trace[next] {
        Event::SocketPair(family,flags,0,Err(e)) if family == AF_UNIX && flags == SOCK_SEQPACKET|SOCK_CLOEXEC =>
            side == LaunchSide::Parent(Outcome::Error(e)) && trace.len() == next + 1,
        Event::SocketPair(family,flags,0,Ok((input,output))) if family == AF_UNIX && flags == SOCK_SEQPACKET|SOCK_CLOEXEC => {
            let environment = trace[next + 1]->ReadLock_0;
            let guarded = start.push(trace[next]).push(Event::ReadLock(environment));
            &&& input >= 3 && output >= 3
            &&& trace.len() > next + 2 && trace[next + 1] is ReadLock
            &&& match trace[next + 2] {
                Event::Fork(Err(e),None) => side == LaunchSide::Parent(Outcome::Error(e))
                    && trace == guarded.push(Event::Fork(Err(e),None)).push(Event::Unlock(environment))
                        .push(Event::Close(output)).push(Event::Close(input)),
                Event::Fork(Ok(0),Some(origin)) => side == LaunchSide::Child { output }
                    && origin.3 == environment
                    && trace == guarded.push(Event::Fork(Ok(0),Some(origin))).push(Event::AlwaysAbort)
                        .push(Event::ForgetLock(environment)).push(Event::Close(input)),
                Event::Fork(Ok(pid),Some(origin)) => pid > 0 && origin.3 == environment
                    && reports_parent_fork(origin,pid)
                    && (side matches LaunchSide::Parent(reply)
                        && report(guarded.push(Event::Fork(Ok(pid),Some(origin))).push(Event::Unlock(environment)),
                            trace,input,output,pid,reply)),
                _ => false,
            }
        },
        _ => false,
    }
}

fn in_child(pid: i32) -> (r: bool)
    ensures r == (pid == 0),
{
    pinned!("child-branch")
}

pub(super) open spec fn channel_origin(start: Seq<Event>, trace: Seq<Event>) -> Option<ForkOrigin> {
    if trace.len() >= start.len() + 3 {
        match trace[start.len() as int + 2] { Event::Fork(_,origin) => origin, _ => None }
    } else { None }
}

pub(super) open spec fn channel_birth(start: Seq<Event>, trace: Seq<Event>) -> Option<Birth> {
    match channel_origin(start,trace) { Some(origin) => Some(origin.0), None => None }
}

pub(super) open spec fn channel_endpoints(start: Seq<Event>, trace: Seq<Event>) -> Option<(i32,i32)> {
    if trace.len() > start.len() {
        match trace[start.len() as int] { Event::SocketPair(_,_,_,Ok(pair)) => Some(pair), _ => None }
    } else { None }
}

pub(super) fn ordinary_fork<K: Linux>(
    io: &mut K, view: Ghost<Perspective>, command: Ghost<native_pipes::ForkFields>, env: Ghost<Option<supervised_command::Env>>,
) -> (side: LaunchSide)
    requires reserved_stdio(old(io).table(),3),
    ensures
        final(io).pipe_history() == old(io).pipe_history(),
        launch_trace(old(io).trace(),final(io).trace(),side),
        view@ is Parent ==> side is Parent,
        channel_origin(old(io).trace(),final(io).trace()) matches Some(origin) ==>
            origin.1 == command@ && origin.4 == env@ && retains(old(io).table(),origin.2),
        view@ is Child && side is Parent ==> (side matches LaunchSide::Parent(Outcome::Error(_))
            && channel_endpoints(old(io).trace(),final(io).trace()) is None),
        side matches LaunchSide::Parent(Outcome::Admit(pid)) ==>
            channel_origin(old(io).trace(),final(io).trace()) matches Some(origin)
                && pid > 0 && origin.0.1 == pid && reports_parent_fork(origin,pid),
        side matches LaunchSide::Parent(result) && !(result is Panic) ==>
            final(io).table() == old(io).table(),
        side matches LaunchSide::Child { output } ==>
            output >= 3 && final(io).table().contains_key(output as u32)
                && final(io).table()[output as u32].close_on_exec
                && !old(io).table().contains_key(output as u32)
                && final(io).table() == old(io).table().insert(output as u32,final(io).table()[output as u32])
                && final(io).table().remove(output as u32) == old(io).table()
                && (channel_birth(old(io).trace(),final(io).trace()) matches Some((_,child)) && child > 0)
                && match (channel_endpoints(old(io).trace(),final(io).trace()),
                          channel_origin(old(io).trace(),final(io).trace())) {
                    (Some((input,writer)),Some(origin)) => writer == output && input >= 3
                        && input != output && final(io).table() == origin.2.remove(input as u32),
                    _ => false,
                },
{
    let ghost before = io.table();
    let ghost start = io.trace();
    let (input,output) = match allocate(io) {
        Ok(pair) => pair,
        Err(e) => return LaunchSide::Parent(Outcome::Error(e)),
    };
    let ghost paired = io.table();
    proof {
        if input < 3 { assert(before.contains_key(input as u32)); }
        if output < 3 { assert(before.contains_key(output as u32)); }
        assert(input >= 3 && output >= 3);
    }
    let guard = pinned!("environment-lock");
    let pid = match fork(io,view,command,env,&guard) {
        Ok(pid) => pid,
        Err(e) => {
            // A failing `?` drops the later-declared environment guard first.
            io.unlock_environment(guard);
            drop_pair(io,input,output);
            proof { unpair(before,paired,input,output); }
            return LaunchSide::Parent(Outcome::Error(e));
        }
    };
    proof { assert(retains(before,paired)); }
    if in_child(pid) {
        let ghost just_forked = io.trace();
        pinned!("child-isolate");
        child_close(io,input);
        proof {
            assert(io.table() =~= before.insert(output as u32,paired[output as u32]));
            assert(io.table().remove(output as u32) =~= before);
            assert(channel_origin(start,io.trace()) == just_forked.last()->Fork_1);
        }
        LaunchSide::Child { output }
    } else {
        let ghost just_forked = io.trace();
        pinned!("environment-unlock");
        let ghost unlocked = io.trace();
        let parent = parent_channel(io,input,output,pid);
        proof {
            unpair(before,paired,input,output);
            prove_report_prefix(unlocked,io.trace(),input,output,pid,parent);
            assert(start.is_prefix_of(io.trace()));
            assert forall|i:int| 0 <= i < just_forked.len() implies
                #[trigger] io.trace()[i] == just_forked[i] by { assert(unlocked[i] == just_forked[i]); }
            assert(channel_origin(start,io.trace()) == just_forked.last()->Fork_1);
        }
        LaunchSide::Parent(parent)
    }
}

// Reify the executing child at the zero return from the same fork. This is
// a view of its existing process state, with no second lookup or allocation.
#[cfg(pinned_response)]
trait ChildProjection: Linux {
    type Child: native_parent::CallerHooks + native_pipes::ForkChild;
    type Group: native_group::Child;

    // These are the descriptor and group views of the very task that received zero.
    fn child_projection(&self, begin: Ghost<Seq<Event>>, output: i32) -> (r: (Self::Child,Self::Group))
        requires launch_trace(begin@,self.trace(),LaunchSide::Child { output }),
        ensures r.0.table() == self.table(), r.0.pid() == r.1.pid(),
            r.0.pid() == channel_origin(begin@,self.trace())->Some_0.0.1,
            (r.0.exec_context().envp,r.0.exec_context().environment) == channel_origin(begin@,self.trace())->Some_0.3,
            r.0.environ() == r.0.exec_context().envp;
}

#[cfg(pinned_response)]
proof fn retain_installed_lease<C:native_parent::CallerHooks>(
    child: &C, invocation: &native_pipes::Command, origin: ForkOrigin,
)
    requires invocation.fork_fields() == origin.1,
        invocation.hooks@.len() > 0,
        invocation.hooks@.len() > 1 ==> native_parent::lease_enabled(
            invocation.hooks@[invocation.hooks@.len()-2],child.table()),
        installed_from_command(child,origin.1),
    ensures native_pipes::captured_lease(origin.1.1,1) matches Some(owners) ==>
        forall|i:int| 0 <= i < owners.len() ==> {
            let owner = #[trigger] owners[i];
            crate::exec_runtime::installed_fd(supervised_command::installed_image(child).3,owner.slot())
                == Some(owner.description())
        },
{
    if let Some(owners) = native_pipes::captured_lease(origin.1.1,1) {
        let index = invocation.hooks@.len()-2;
        assert(invocation.hooks@.len() > 1);
        assert(invocation.hooks@[index].capture() == native_pipes::Capture::Lease(owners));
        let installed = supervised_command::installed_image(child);
        assert forall|i:int| 0 <= i < owners.len() implies
            {
                let owner = #[trigger] owners[i];
                crate::exec_runtime::installed_fd(installed.3,owner.slot()) == Some(owner.description())
            } by {
            let owner = owners[i];
            crate::exec_runtime::installed_descriptor(installed,(child.table(),installed.4),installed.5,owner.slot());
        }
    }
}

#[cfg(pinned_response)]
enum ChildSide<C> { NoChild(i32), Terminal(i32,Ghost<ForkOrigin>,ChildTransfer<C>) }

#[cfg(pinned_response)]
fn fork_child<
    K: ChildProjection, I: command_setup::Linux,
    P: native_invocation::Linux,
    D: crate::launch::ParentDeath<Error = i32>,
    S: crate::signals::SignalIo<
        Error = i32, Mask = crate::native_delivery::Mask, Child = crate::native_signals::Action,
    >,
>(
    io: &mut K, command: native_pipes::Command, config: child_setup::Configuration,
    env: Option<&supervised_command::Env>,
    ids: &mut I, pipe: &mut P,
    setup: Ghost<crate::launch::ChildSetup<crate::native_delivery::Mask,crate::native_signals::Action>>,
    death: &mut D, signals: &mut S,
) -> (result: ChildSide<K::Child>)
    requires child_setup::admissible(child_setup::Inputs { command: &command, config },old(io).table()),
        command.line.live(), supervised_command::live_override(env),
        command.hooks@.len() > 0, native_parent::owns_prefix(&command,old(io).table()),
        command.hooks@.last() == native_pipes::CommandHook::Supervisor(setup@),
        old(death).phase() is BeforeRegistration,
        old(signals).phase() == crate::signals::Phase::Ready(setup@.saved().1,setup@.saved().2),
        !(old(pipe).errno_state() is Pending),
        old(pipe).image().1 != native_invocation::libc::SIG_ERR,
    ensures match result {
        ChildSide::NoChild(errno) => launch_trace(old(io).trace(),final(io).trace(),
            LaunchSide::Parent(Outcome::Error(errno))) && channel_endpoints(old(io).trace(),final(io).trace()) is None,
        ChildSide::Terminal(output,origin,end) => {
            &&& origin@.1 == command.fork_fields()
            &&& origin@.4 == borrowed(env)
            &&& exists|cut:Seq<Event>| #[trigger] launch_trace(old(io).trace(),cut,LaunchSide::Child { output })
                && channel_origin(old(io).trace(),cut) == Some(origin@)
                && terminal_writer(final(io).trace(),cut,output,match end { Err(stop) => Some(stop), Ok(_) => None },
                    crate::launch::child_reply(&setup@,final(death).phase(),final(signals).phase()))
            &&& end matches Ok(state) ==> {
                let (child,invocation,hooks) = state@;
                &&& invocation.fork_fields() == origin@.1
                &&& supervised_command::hook_run(hooks,(invocation.hooks@.len()-1) as usize,Ok(()))
                &&& installed_from_command(&child,origin@.1)
                &&& installed_override(&child,origin@.4)
                &&& supervised_command::installed_image(&child).5.0 == origin@.0.1
                &&& !supervised_command::installed_image(&child).3.contains_key(output as u32)
                &&& native_pipes::captured_lease(origin@.1.1,1) matches Some(owners) ==>
                    forall|i:int| 0 <= i < owners.len() ==> {
                        let owner = #[trigger] owners[i];
                        crate::exec_runtime::installed_fd(supervised_command::installed_image(&child).3,owner.slot())
                            == Some(owner.description())
                    }
            }
        },
    },
{
    let ghost begin = io.trace();
    let choice = ordinary_fork(io,Ghost(Perspective::Child),Ghost(command.fork_fields()),Ghost(borrowed(env)));
    match choice {
        LaunchSide::Parent(Outcome::Error(errno)) => {
            proof { assert(channel_endpoints(begin,io.trace()) is None); }
            ChildSide::NoChild(errno)
        },
        LaunchSide::Child { output } => {
            let ghost cut = io.trace();
            let ghost origin = channel_origin(begin,cut)->Some_0;
            let (child,mut group) = io.child_projection(Ghost(begin),output);
            proof {
                assert forall|fd:u32| fd < 3 implies
                    #[trigger] io.table().contains_key(fd) && io.table()[fd] == old(io).table()[fd]
                by {}
            }
            let end = supervised_child_command(io,output,Ghost(origin.1),command,config,env,
                ids,child,&mut group,pipe,setup,death,signals);
            proof {
                if let Ok(ref state) = end {
                    let (child,invocation,hooks) = state@;
                    assert(invocation.hooks@.len() > 0);
                    assert(invocation.fork_fields() == origin.1);
                    assert(supervised_command::installed_image(&child).5.0 == origin.0.1);
                    assert(supervised_command::hook_run(hooks,(invocation.hooks@.len()-1) as usize,Ok(())));
                    retain_installed_lease(&child,&invocation,origin);
                }
                assert(exists|observed:Seq<Event>| #[trigger] launch_trace(begin,observed,LaunchSide::Child { output })
                    && channel_origin(begin,observed) == Some(origin)
                    && terminal_writer(io.trace(),observed,output,match end { Err(stop) => Some(stop), Ok(_) => None },
                        crate::launch::child_reply(&setup@,death.phase(),signals.phase()))) by { assert(cut == cut); }
            }
            ChildSide::Terminal(output,Ghost(origin),end)
        }
        _ => unreachable!(),
    }
}

}
