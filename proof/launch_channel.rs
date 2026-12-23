//! Refine the private Linux channel used by Rust's ordinary supervised fork.
use crate::inheritance::HookTarget;
use crate::inheritance::{DescriptorTable, Table, after_exec};
use crate::launch::ChildStep;
use crate::native_commit::{Call, Observations, Reply};
use crate::native_directory::descriptors;
use crate::native_fcntl::Target;
use crate::native_invocation::Running;
use crate::native_pipes::{
    Capture,
    native_parent::{self, CallerHooks},
};
use crate::native_stdio_guard::{self as low, Bounds, Channel};
use crate::native_task::Current;
use crate::pre_exec::{packet, packet_errno, packet_roundtrip, valid_packet_footer};
use crate::signals::{self, SignalIo};
use crate::staged::OpenFile;
use crate::supervised_command::{Child, Effect, ImageState};
use crate::{fork_mask, native_invocation, native_pipes, supervised_command};
use vstd::prelude::*;

pub(super) const EINTR: i32 = 4;
pub(super) const AF_UNIX: i32 = 1;
pub(super) const SOCK_SEQPACKET: i32 = 5;
pub(super) const SOCK_CLOEXEC: i32 = 0x80000;
const SOCK_NONBLOCK: i32 = 0x800;

verus! {

pub(super) enum Event {
    SocketPair(i32,i32,i32,Result<(i32,i32),i32>),
    ReadLock(InheritedEnvironment),
    Fork(Result<i32,i32>,Option<ForkOrigin>,Option<fork_mask::Receipt>),
    Unlock(InheritedEnvironment),
    AlwaysAbort,
    ForgetLock(InheritedEnvironment),
    Close(i32),
    Receive(i32,i32,Result<usize,i32>,Option<Seq<u8>>),
    Wait(i32,i32,Result<i32,i32>,Option<i32>),
    Send(i32,Seq<u8>,Result<usize,i32>),
}

pub(super) open spec fn pair_value(reply: Reply) -> Result<(i32,i32),i32> {
    match reply { Reply::SocketPair(input,output) => Ok((input,output)), _ => Err(reply->Error_0) }
}

pub(super) open spec fn event(observation: (Call, Reply)) -> Option<Event> {
    match observation.0 {
        Call::SocketPair(target,_,family,flags,protocol) => {
            let r = pair_value(observation.1);
            if target is Musl && (r matches Err(e) && musl_socketpair_fallback(flags,e)) { None }
            else { Some(Event::SocketPair(family,flags | SOCK_CLOEXEC,protocol,r)) }
        },
        Call::ForkChannel(event) => Some(event),
        Call::ForkChannelClose(_,fd) => Some(Event::Close(fd)),
        _ => None,
    }
}

pub(super) trait Chronicle: Observations {
    spec fn trace(&self) -> Seq<Event>;
}

impl<I: Observations> Chronicle for I {
    open spec fn trace(&self) -> Seq<Event> {
        self.history().filter_map(|observation:(Call, Reply)| event(observation))
    }
}

pub(super) enum Outcome { Admit(i32), Error(i32) }

pub(super) enum ChildEnd { Exit(i32), Abort }

// The success branches of one kernel fork identify the same newborn
// process. PID remains the actual libc return on the parent branch.
pub(super) type Birth = (int,i32);

pub(super) type InheritedEnvironment = (usize,crate::execvp::Words);

// Fork clones the prepared child endpoints with the command. The table
// identifies the selected descriptions, including explicit high slots.
pub(super) type ForkOrigin = (Birth,native_pipes::ForkFields,DescriptorTable,InheritedEnvironment,
    Option<supervised_command::Env>,native_pipes::ChildPipes);

pub(super) open spec fn reports_fork(receipt:fork_mask::Receipt,result:Result<i32,i32>) -> bool {
    fork_mask::captured(receipt) && receipt.fork.1 == result
}

// The ID returned in the parent's namespace cannot name either live task.
// Reuse after reaping is possible. The birth identity is separate.
pub(super) open spec fn distinct<T:crate::native_task::Execution>(birth:Birth) -> bool {
    birth.1 > 0 && birth.1 != T::pid() && birth.1 != T::tid()
}

// Only the parent branch at fork can issue this observation.
pub(super) tracked struct ParentFork {
    ghost thread: (i32,i32),
    ghost receipt: fork_mask::Receipt,
    ghost birth: Option<Birth>,
}

impl ParentFork {
    pub(super) closed spec fn mask(self) -> fork_mask::Receipt { self.receipt }
    pub(super) closed spec fn newborn(self) -> Option<Birth> { self.birth }
    pub(super) closed spec fn belongs<C:crate::native_task::Execution>(self, entry:crate::signals::Mask) -> bool {
        &&& self.thread == (C::pid(),C::tid()) && self.thread.0 > 0 && self.thread.1 > 0
        &&& self.receipt.target == crate::native_task::linked(C::musl()) && self.receipt.entry == entry
        &&& fork_mask::captured(self.receipt) && fork_mask::saved(self.receipt)
        &&& parent_reply(self.receipt.fork.1,self.birth)
        &&& self.birth matches Some(id) ==> distinct::<C>(id)
    }

    pub(super) proof fn observed<C:crate::native_task::Execution>(self,entry:crate::signals::Mask)
        requires self.belongs::<C>(entry),
        ensures self.mask().target == crate::native_task::linked(C::musl()), self.mask().entry == entry,
            fork_mask::captured(self.mask()), fork_mask::saved(self.mask()),
            self.newborn() matches Some(id) ==> distinct::<C>(id) && self.mask().fork.1 == Ok(id.1),
    {}
}


closed spec fn parent_reply(reply: Result<i32,i32>, birth: Option<Birth>) -> bool {
    match (reply,birth) {
        (Ok(pid),Some((_,newborn))) => pid > 0 && newborn == pid,
        (Err(_),None) => true,
        _ => false,
    }
}

pub(super) closed spec fn musl_socketpair_fallback(flags: i32, errno: i32) -> bool {
    (errno == 22 || errno == 93) && (flags & (SOCK_CLOEXEC | SOCK_NONBLOCK) != 0)
}

pub(super) trait Linux: Bounds + Chronicle + Sized + crate::native_task::Participant {
    type History;
    spec fn pipe_history(&self) -> Self::History;
    fn open_target(&self) -> (target: Target) ensures target == self.target();

}

spec fn completed(trace: Seq<Event>, start: Seq<Event>, interrupted: Event, last: Event) -> bool {
    &&& trace.len() > start.len()
    &&& start.is_prefix_of(trace.drop_last())
    &&& forall|i: int| start.len() <= i < trace.len() - 1 ==> #[trigger] trace[i] == interrupted
    &&& trace.last() == last
    &&& last != interrupted
}

spec fn waited(trace:Seq<Event>, start:Seq<Event>, pid:i32, status:i32) -> bool {
    completed(trace,start,Event::Wait(pid,0,Err(EINTR),None),Event::Wait(pid,0,Ok(pid),Some(status)))
}

// The dependency enters here after preparation and SIGPIPE reset. Check
// only the wrapper-owned callback prefix and the saved-state supervisor.
#[verifier::spinoff_prover]
fn run_child_hooks<C:CallerHooks,
    S:crate::signals::SignalIo<Error=i32,Mask=crate::native_delivery::Mask,Child=crate::native_signals::Action>,
>(
    command:native_pipes::Command, child:C, writer:u32,
    setup:&crate::launch::ChildSetup<crate::native_delivery::Mask,crate::native_signals::Action>,
    sampled:&mut Ghost<Option<std::io::Result<Option<i32>>>>, signals:&mut S,
) -> (r:(native_pipes::Command,C,Ghost<Seq<Effect>>,Option<Result<crate::launch::ChildStep,i32>>))
    requires writer >= 3, child.table().contains_key(writer),
        !(child.errno_state() is Pending), command.hooks@.len() > 0,
        command.hooks@.last() == native_pipes::CommandHook::Supervisor(*setup),
        native_parent::owns_prefix(&command,child.table().remove(writer)),
        old(sampled)@ is None,
        old(signals).signal_schedule() is Some,
    ensures r.0.fork_fields() == command.fork_fields(), r.1.pid() == child.pid(),
        hook_frame(&child,&r.1,r.2@,writer),
        native_parent::restore_history(command.fork_fields().1,r.2@,r.1.image()),
        native_parent::no_callers(command.fork_fields().1) ==> r.1.environ() == child.environ(),
        (if r.2@.len() == 0 { r.1.image() } else { r.2@[0]->Hook_3.0 }) == child.image(),
        match r.3 {
            None => r.2@.last() matches Effect::Hook(_,_,_,_,Err(e)) &&
                supervised_command::hook_run(r.2@,(command.hooks@.len()-1) as usize,Err(e))
                && final(sampled)@ is None && *final(signals) == *old(signals),
            Some(step) => supervised_command::hook_run(r.2@,(command.hooks@.len()-1) as usize,Ok(()))
                && (final(sampled)@ matches Some(parent) && crate::linux_hook_abi::registered_parent(parent)
                && crate::launch::child_reply(setup,match parent {
                    Ok(pid) => Ok(pid), Err(error) => Err(crate::std_command::errno(&error)->Some_0),
                },final(signals)) == Some(step)),
        },
{
    proof { native_parent::outside_prefix(&command,child.table().remove(writer),writer); }
    child.observe_restore_frame();
    let (prefix,command,child,hooks) = native_parent::run_native_hooks::<_,true>(command,child,Ghost(Some(writer)));
    let step = if prefix.is_ok() {
        let parent = crate::child_hook::registered_parent();
        *sampled = Ghost(Some(parent));
        let observed = match parent { Ok(pid) => Ok(pid), Err(error) => Err(error.raw_os_error().unwrap()) };
        Some(crate::launch::before_exec(observed,signals,setup))
    } else { None };
    (command,child,hooks,step)
}

spec fn hook_input<C:Child>(child:&C, hooks:Seq<Effect>) -> DescriptorTable {
    if hooks.len() == 0 { child.table() } else { hooks[0]->Hook_3.0.0 }
}

// The table entering the first hook is the prepared table. Compare
// the private writer's binding before and after dispatch.
pub(crate) closed spec fn hook_frame<C:Child>(ready:&C, child:&C, hooks:Seq<Effect>, writer:u32) -> bool {
    &&& hook_input(child,hooks) == ready.table()
    &&& ready.table().contains_key(writer) ==> child.table().contains_key(writer)
        && child.table()[writer] == ready.table()[writer]
}

spec fn installed_hooks<C:Child>(child:&C, fork:native_pipes::ForkFields, hooks:Seq<supervised_command::Effect>) -> bool {
    if hooks.len() == 0 { supervised_command::installed_image(child).4 == native_invocation::libc::SIG_DFL } else {
        let pipe = hooks.last()->Hook_3.1.1;
        &&& hooks[0]->Hook_3.0.1 == native_invocation::libc::SIG_DFL
        &&& native_parent::restore_history(fork.1,hooks,(child.table(),pipe))
        &&& supervised_command::installed_image(child).4 == crate::execvp::installed_pipe(pipe)
    }
}

// A Tool may install one startup restoration followed by any number of
// staged inputs or borrowed leases. Arbitrary callbacks have no such law.
spec fn builtins(captures:Seq<Capture>, fd:u32) -> bool {
    forall|i:int| 0 <= i < captures.len()-1 ==> match #[trigger] captures[i] {
        Capture::Restore(_) => i == 0,
        Capture::Lease(files) => !crate::inheritance::captured(files,fd),
        _ => false,
    }
}
spec fn caller_pipe(captures:Seq<Capture>) -> usize {
    if captures.len() > 1 && (captures[0] matches Capture::Restore(state) && state.sigpipe_ignored) {
        native_invocation::libc::SIG_IGN
    } else { native_invocation::libc::SIG_DFL }
}
spec fn caller_closed(captures:Seq<Capture>, fd:u32) -> bool {
    captures.len() > 1 && (captures[0] matches Capture::Restore(state) && state.closed_stdio@[fd as int])
}
proof fn tool_registration(command:&native_pipes::Command, captures:Seq<Capture>, state:crate::caller::CallerState,
    table:DescriptorTable, fd:u32)
    requires fd < 3, captures.len() > 0, captures.drop_last() == command.fork_fields().1,
        command.tool_caller(if crate::caller::restore_needed(state) {Some(state)} else {None}),
        crate::inheritance::captured_bindings(command.captures(),table),
    ensures builtins(captures,fd), caller_closed(captures,fd) == state.closed_stdio@[fd as int],
        caller_pipe(captures) == if state.sigpipe_ignored { native_invocation::libc::SIG_IGN }
            else { native_invocation::libc::SIG_DFL },
{
    let first = if crate::caller::restore_needed(state) { 1int } else { 0int };
    assert forall|i:int| 0 <= i < captures.len()-1 implies match #[trigger] captures[i] {
        Capture::Restore(_) => i == 0,
        Capture::Lease(files) => !crate::inheritance::captured(files,fd),
        _ => false,
    } by {
        assert(captures[i] == command.fork_fields().1[i]);
        if i >= first {
            let files = command.captures()[i-first];
            assert(captures[i] == Capture::Lease(files));
            assert forall|j:int| 0 <= j < files.len() implies (#[trigger] files[j].slot()) >= 3 by {
                assert(command.captures()[i-first][j].slot() >= 3);
            }
        }
    }
    if captures.len() > 1 { assert(captures[0] == command.fork_fields().1[0]); }
}
proof fn builtin_prefix(captures:Seq<Capture>, log:Seq<Effect>, end:native_invocation::Image,
    count:usize, i:int, fd:u32)
    requires fd < 3, 0 <= i < log.len(), builtins(captures,fd), count + 1 == captures.len(),
        supervised_command::hook_run(log,count,Ok(())),
        native_parent::restore_history(captures,log,end),
        log[0]->Hook_3.0.1 == native_invocation::libc::SIG_DFL,
    ensures log[i]->Hook_3.1.1 == caller_pipe(captures),
        after_exec(fd,log[i]->Hook_3.1.0) == if caller_closed(captures,fd) { None }
            else { after_exec(fd,log[0]->Hook_3.0.0) },
    decreases i,
{
    reveal(native_parent::restore_history);
    reveal(native_parent::callback_effect);
    supervised_command::successful_hooks(log,count);
    assert(log[i]->Hook_0 == i && log[i]->Hook_4 is Ok);
    if i > 0 {
        builtin_prefix(captures,log,end,count,i-1,fd);
        assert(log[i-1]->Hook_3.1 == log[i]->Hook_3.0);
    }
    match captures[i] {
        Capture::Restore(_) => { assert(i == 0); },
        Capture::Lease(files) => {
            let (before,after) = log[i]->Hook_3;
            assert(!crate::inheritance::captured(files,fd));
            assert(before.0.contains_key(fd) ==> after.0[fd] == before.0[fd]);
        },
        _ => { assert(false); },
    }
}
proof fn installed_caller<C:Child>(child:&C, fork:native_pipes::ForkFields, hooks:Seq<Effect>, count:usize, fd:u32)
    requires fd < 3, builtins(fork.1,fd), count + 1 == fork.1.len(),
        supervised_command::hook_run(hooks,count,Ok(())),
        installed_hooks(child,fork,hooks), installed_from_command(child,fork),
    ensures supervised_command::installed_image(child).4 == caller_pipe(fork.1),
        crate::exec_runtime::installed_fd(supervised_command::installed_image(child).3,fd) ==
            if caller_closed(fork.1,fd) { None } else { after_exec(fd,hook_input(child,hooks)) },
{
    supervised_command::successful_hooks(hooks,count);
    let image = supervised_command::installed_image(child);
    crate::exec_runtime::installed_descriptor(image,(child.table(),image.4),image.5,fd);
    if hooks.len() > 0 {
        let end = (child.table(),hooks.last()->Hook_3.1.1);
        builtin_prefix(fork.1,hooks,end,count,hooks.len()-1,fd);
        reveal(native_parent::restore_history);
        assert(hooks.last()->Hook_3.1 == end);
    }
}
pub(crate) closed spec fn installed_writer<C:Child>(child:&C, fd:i32, inherited:DescriptorTable) -> bool {
    let writer = inherited[fd as u32];
    crate::exec_runtime::installed_fd(supervised_command::installed_image(child).3,fd as u32)
        == if writer.close_on_exec { None } else { Some(writer.description) }
}
spec fn installed_from_command<C:Child>(child: &C,fork: native_pipes::ForkFields) -> bool {
    &&& supervised_command::successful_replacement(child,fork.2.1)
    &&& child.trace().last()->Exec_0 == fork.2.0
}

pub(super) open spec fn borrowed(env: Option<&supervised_command::Env>) -> Option<supervised_command::Env> {
    match env { Some(rows) => Some(*rows), None => None }
}
spec fn installed_override<C:Child>(child: &C,env: Option<supervised_command::Env>) -> bool {
    env matches Some(rows) ==>
        supervised_command::environment_replaced(supervised_command::installed_image(child),rows@)
}

// A returning std branch closes its read endpoint after EOF, or after
// receiving an errno packet and successfully waiting on the same child.
spec fn returned_by(read:Seq<Event>, trace:Seq<Event>, input:i32, pid:i32, result:Outcome) -> bool {
    match result {
        Outcome::Admit(seen) => seen == pid && read.last() == Event::Receive(input,0,Ok(0),None)
            && trace == read.push(Event::Close(input)),
        Outcome::Error(e) => {
            &&& read.last() matches Event::Receive(fd,0,Ok(8),Some(bytes)) && fd == input
                && bytes.len() == 8 && valid_packet_footer(bytes) && packet_errno(bytes) == e
            &&& trace.len() > 0 && trace.last() == Event::Close(input)
            &&& exists|word:i32| #[trigger] waited(trace.drop_last(),read,pid,word)
        },
    }
}

spec fn returned_report(start:Seq<Event>, trace:Seq<Event>, input:i32, output:i32, pid:i32, result:Outcome) -> bool {
    exists|read:Seq<Event>| #[trigger] returned_by(read,trace,input,pid,result)
        && completed(read,start.push(Event::Close(output)),Event::Receive(input,0,Err(EINTR),None),read.last())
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
                Event::Fork(Err(e),None,Some(mask)) => side == LaunchSide::Parent(Outcome::Error(e))
                    && reports_fork(mask,Err(e))
                    && trace == guarded.push(Event::Fork(Err(e),None,Some(mask))).push(Event::Unlock(environment))
                        .push(Event::Close(output)).push(Event::Close(input)),
                Event::Fork(Ok(0),Some(origin),None) => side == LaunchSide::Child { output }
                    && origin.3 == environment
                    && trace == guarded.push(Event::Fork(Ok(0),Some(origin),None)).push(Event::AlwaysAbort)
                        .push(Event::ForgetLock(environment)).push(Event::Close(input)),
                Event::Fork(Ok(pid),Some(origin),Some(mask)) => pid > 0 && origin.0.1 == pid && origin.3 == environment
                    && reports_fork(mask,Ok(pid))
                    && (side matches LaunchSide::Parent(reply)
                        && returned_report(guarded.push(Event::Fork(Ok(pid),Some(origin),Some(mask))).push(Event::Unlock(environment)),
                            trace,input,output,pid,reply)),
                _ => false,
            }
        },
        _ => false,
    }
}

proof fn failed_restore_route(target:Target, origin:ForkOrigin, rejected:bool) -> (trace:Seq<Event>)
    requires !rejected ==> origin.0.1 == 2,
    ensures launch_trace(seq![],trace,LaunchSide::Parent(
        if rejected { Outcome::Error(11) } else { Outcome::Admit(2) })),
        channel_mask(seq![],trace) matches Some(e) && e.target == target && fork_mask::saved(e)
            && e.entry == crate::native_delivery::watched_mask() && e.entry != e.returned,
{
    let e = fork_mask::failed_restore(target,rejected);
    let pair = Event::SocketPair(AF_UNIX,SOCK_SEQPACKET|SOCK_CLOEXEC,0,Ok((3,4)));
    let ready = seq![].push(pair).push(Event::ReadLock(origin.3))
        .push(Event::Fork(e.fork.1,if rejected {None} else {Some(origin)},Some(e)))
        .push(Event::Unlock(origin.3));
    let closed = ready.push(Event::Close(4));
    if rejected { return closed.push(Event::Close(3)); }
    let read = closed.push(Event::Receive(3,0,Ok(0),None));
    let reply = read.push(Event::Close(3));
    assert(completed(read,closed,Event::Receive(3,0,Err(EINTR),None),read.last()));
    assert(returned_by(read,reply,3,2,Outcome::Admit(2)));
    read.push(Event::Close(3))
}

pub(super) open spec fn channel_origin(start: Seq<Event>, trace: Seq<Event>) -> Option<ForkOrigin> {
    if trace.len() >= start.len() + 3 {
        match trace[start.len() as int + 2] { Event::Fork(_,origin,_) => origin, _ => None }
    } else { None }
}

pub(super) open spec fn mask_of(event:Event) -> Option<fork_mask::Receipt> {
    match event { Event::Fork(_,_,mask) => mask, _ => None }
}

pub(super) open spec fn channel_mask(start:Seq<Event>, trace:Seq<Event>) -> Option<fork_mask::Receipt> {
    if trace.len() >= start.len() + 3 { mask_of(trace[start.len() as int + 2]) } else { None }
}

pub(super) open spec fn channel_endpoints(start: Seq<Event>, trace: Seq<Event>) -> Option<(i32,i32)> {
    if trace.len() > start.len() {
        match trace[start.len() as int] { Event::SocketPair(_,_,_,Ok(pair)) => Some(pair), _ => None }
    } else { None }
}

// There is at most one packet. Exec, exit without a packet and a failed
// write leave the reader unable to distinguish these outcomes on EOF.
spec fn queued(cut:Seq<Event>, child:Seq<Event>) -> Option<Seq<u8>> {
    if cut.len() == child.len() { None } else {
        match child.last() { Event::Send(_,record,Ok(_)) => Some(record), _ => None }
    }
}

// The first returning error supplies the packet, even if the send fails.
// Caller errors have already undergone std's raw_os_error fallback.
pub(super) enum Path {
    Preparation(crate::child_setup::Failure), Caller(i32), Supervisor(i32),
    Exit(i32), Exec(Result<(),i32>),
}
impl Path {
    spec fn errno(self) -> Option<i32> {
        match self {
            Self::Preparation((_,e)) | Self::Caller(e) | Self::Supervisor(e) | Self::Exec(Err(e)) => Some(e),
            _ => None,
        }
    }
    pub(super) open spec fn supervisor(self) -> Option<Result<ChildStep,i32>> {
        match self {
            Self::Preparation(_) | Self::Caller(_) => None,
            Self::Supervisor(e) => Some(Err(e)),
            Self::Exit(code) => Some(Ok(ChildStep::Exit(code))),
            Self::Exec(_) => Some(Ok(ChildStep::Exec)),
        }
    }
}
pub(super) struct ChildObservation {
    pub(super) at_fork: Seq<Event>,
    pub(super) end: Seq<Event>,
    pub(super) path: Path,
    pub(super) termination: Option<ChildEnd>,
}

impl ChildObservation {
    spec fn writer(self,output:i32) -> bool {
        match self.path.errno() {
            None => self.end == self.at_fork && match self.termination {
                None => self.path == Path::Exec(Ok(())),
                Some(ChildEnd::Exit(127)) => self.path == Path::Exit(127),
                _ => false,
            },
            Some(e) => self.end.len() == self.at_fork.len()+1 && self.end.drop_last() == self.at_fork
                && (self.end.last() matches Event::Send(fd,bytes,reply) && fd == output && packet(bytes,e)
                    && (reply is Ok ==> reply == Ok(8))
                    && self.termination == Some(if reply is Ok { ChildEnd::Exit(1) } else { ChildEnd::Abort })),
        }
    }
}

// Only successful reads constrain delivery on the isolated channel.
#[verifier::opaque]
pub(super) closed spec fn paired(channel:Channel) -> bool {
    let start = channel.begin;
    let parent = channel.end;
    channel.child matches Some(child) ==> {
        let ends = channel_endpoints(start,parent);
        let (input,output) = ends->Some_0;
        &&& channel.origin() is Some && channel_origin(start,child.at_fork) == channel.origin()
        &&& ends is Some && channel_endpoints(start,child.at_fork) == ends
        &&& launch_trace(start,child.at_fork,LaunchSide::Child { output })
        &&& child.writer(output)
        &&& forall|i:int| start.len() <= i < parent.len() ==> match #[trigger] parent[i] {
            Event::Receive(fd,_,Ok(n),data) if fd == input => data == queued(child.at_fork,child.end)
                && n == match data { Some(bytes) => bytes.len(), None => 0nat },
            _ => true,
        }
    }
}

// Rust tests only the success of wait(). An exclusive, untraced wait
// additionally supplies the Linux terminal encoding for this child.
spec fn packet_wait(trace:Seq<Event>, pid:i32) -> bool {
    &&& trace.len() >= 2
    &&& trace.drop_last().last() matches Event::Wait(target,0,Ok(seen),Some(word))
        && target == pid && seen == pid
        && (crate::native_wait::terminal_encoding(word) ==>
            crate::child::decoded(word) == Some(crate::child::Child::Exited(crate::child::WaitStatus(word))))
}

// The successful receive and wait precede retirement of the reader.
pub(super) closed spec fn delivered(channel:Channel,errno:i32) -> bool {
    let reader = channel_endpoints(channel.begin,channel.end)->Some_0.0;
    let log = channel.end;
    &&& log.last() == Event::Close(reader)
    &&& packet_wait(log,channel.origin()->Some_0.0.1)
    &&& exists|i:int| channel.begin.len() <= i < log.len()-2
        && (#[trigger] log[i] matches Event::Receive(fd,0,Ok(8),Some(bytes)) && fd == reader && packet(bytes,errno))
}

#[verifier::spinoff_prover]
proof fn paired_reply(channel:Channel, observation:ChildObservation, origin:ForkOrigin, result:Outcome)
    requires paired(channel), channel.child == Some(observation), channel.origin() == Some(origin),
        launch_trace(channel.begin,channel.end,LaunchSide::Parent(result)),
    ensures match result {
        Outcome::Admit(pid) => queued(observation.at_fork,observation.end) is None && pid == origin.0.1,
        Outcome::Error(e) => queued(observation.at_fork,observation.end) is Some
            && observation.termination == Some(ChildEnd::Exit(1)) && observation.path.errno() == Some(e)
            && delivered(channel,e),
    },
{
    reveal(paired);
    let (start,parent) = (channel.begin,channel.end);
    let (cut,child) = (observation.at_fork,observation.end);
    let (input,output) = channel_endpoints(start,parent)->Some_0;
    let k = start.len() as int;
    let unlocked = start.push(parent[k]).push(parent[k+1]).push(parent[k+2]).push(Event::Unlock(origin.3));
    let pid = origin.0.1;
    let message = queued(cut,child);
    assert(returned_report(unlocked,parent,input,output,pid,result));
    let receiving = unlocked.push(Event::Close(output));
    let read = choose|read:Seq<Event>| #[trigger] returned_by(read,parent,input,pid,result)
        && completed(read,receiving,Event::Receive(input,0,Err(EINTR),None),read.last());
    if let Outcome::Error(e) = result {
        let settled = parent.drop_last();
        let word = choose|word:i32| #[trigger] waited(settled,read,pid,word);
        assert(read.is_prefix_of(settled.drop_last()));
        assert(settled.drop_last().is_prefix_of(settled));
        assert(settled.is_prefix_of(parent));
        assert(read.is_prefix_of(parent));
        assert(parent[read.len()-1] == read.last());
        let bytes = read.last()->Receive_3->Some_0;
        assert(message == Some(bytes));
        assert(child.last() matches Event::Send(_,bytes,Ok(8)));
        packet_roundtrip(bytes,observation.path.errno()->Some_0);
        if crate::native_wait::terminal_encoding(word) { crate::native_wait::terminal_decode(word); }
        assert(start.len() <= read.len()-1 < parent.len()-2);
        assert(delivered(channel,e));
    } else {
        assert(parent[read.len()-1] == read.last());
    }
}

// A successful wait on a traced child can describe a stop. Rust still
// closes the reader and returns the child's setup error.
proof fn traced_stop(bytes:Seq<u8>, errno:i32)
    requires packet(bytes,errno),
    ensures returned_report(seq![],seq![Event::Close(4),Event::Receive(3,0,Ok(8),Some(bytes)),
            Event::Wait(2,0,Ok(2),Some(0x137f)),Event::Close(3)],3,4,2,Outcome::Error(errno)),
        crate::child::decoded(0x137f) == Some(crate::child::Child::Stopped(19)),
        !crate::native_wait::terminal_encoding(0x137f),
{
    packet_roundtrip(bytes,errno);
    assert(0x137fi32 as u8 == 127u8 && ((0x137fi32 >> 8) as u8) == 19u8
        && (((0x137fi32 >> 8) & 255i32) << 8) == 0x1300i32) by(bit_vector);
    let read = seq![Event::Close(4),Event::Receive(3,0,Ok(8),Some(bytes))];
    let settled = read.push(Event::Wait(2,0,Ok(2),Some(0x137f)));
    let trace = settled.push(Event::Close(3));
    assert(bytes.len() == 8);
    assert(trace.drop_last() =~= settled);
    assert(waited(trace.drop_last(),read,2,0x137f));
    assert(trace =~= seq![Event::Close(4),Event::Receive(3,0,Ok(8),Some(bytes)),
        Event::Wait(2,0,Ok(2),Some(0x137f)),Event::Close(3)]);
    assert(returned_by(read,trace,3,2,Outcome::Error(errno)));
}
spec fn exit_observed(a:crate::supervision::Admission, history:Seq<crate::wake::Observation>,
    report:crate::launch::Report<crate::native_wait::Error>, word:crate::child::WaitStatus) -> bool {
    &&& (report.outcome == crate::launch::CommandResult::Exited(word) <==>
        a.pipes() == (false,false) && crate::primary::no_fault(a.first,history))
    &&& forall|w| #[trigger] crate::primary::reports(report.outcome,w) ==> w == word
    &&& report.result() != Ok(crate::child::Outcome::Exited(crate::child::WaitStatus(0)))
}
// Apply the packet law to the one child branch paired with this public report.
#[verifier::opaque]
pub(super) closed spec fn child_report<K:native_parent::ForkTimeline,S:SignalIo<Mask=signals::Mask,Error=crate::native_wait::Error>>(
    before:&K, release:&native_parent::ParentRelease<S,K>, report:crate::launch::Report<crate::native_wait::Error>,
) -> bool {
    let channel = crate::native_stdio_guard::last_channel(&release.supervised);
    if crate::native_stdio_guard::born(before,&release.supervised) && channel.child is Some {
        let origin = channel.origin()->Some_0;
        let child = channel.child->Some_0;
        &&& channel_origin(channel.begin,child.at_fork) == Some(origin)
        &&& channel_endpoints(channel.begin,child.at_fork) == channel_endpoints(channel.begin,channel.end)
        &&& if child.termination == Some(ChildEnd::Exit(1)) {
            let e = child.path.errno()->Some_0;
            &&& child.path.errno() is Some
            &&& queued(child.at_fork,child.end) is Some
            &&& delivered(channel,e)
            &&& release.stage is Failed
            &&& report.outcome == crate::launch::CommandResult::LaunchFailed(crate::native_wait::Error::Os(e))
            &&& report.result() == Ok(crate::child::Outcome::LaunchFailed(crate::native_wait::Error::Os(e)))
        } else {
            &&& queued(child.at_fork,child.end) is None
            &&& release.stage matches crate::launch::Stage::Spawned(admission,_)
                && origin.0 == (admission.handle,admission.pid)
            &&& child.path.supervisor() matches Some(Ok(ChildStep::Exit(code))) ==> {
                let word = crate::child::WaitStatus(crate::native_wait::exit_word(code));
                let io = &release.restored;
                let a = release.stage->Spawned_0;
                &&& code == 127 && child.termination == Some(ChildEnd::Exit(code))
                &&& a.start.terminal == word ==> exit_observed(a,io.chronology().take(signals::restore_start(io)),report,word)
            }
        }
    } else { true }
}

pub(super) proof fn reported_child<K:native_parent::ForkTimeline,S:SignalIo<Mask=signals::Mask,Error=crate::native_wait::Error>>(
    before:&K, release:&native_parent::ParentRelease<S,K>, report:crate::launch::Report<crate::native_wait::Error>,
)
    requires crate::launch::channel_result(before,&release.supervised,release.stage),
        crate::launch::reported(release.stage,crate::native_delivery::watched_mask(),
            crate::native_wait::Error::ImplicitPipes,report,&release.restored),
    ensures child_report(before,release,report),
{
    reveal(child_report);
    let channel = crate::native_stdio_guard::last_channel(&release.supervised);
    if !crate::native_stdio_guard::born(before,&release.supervised) || channel.child is None { return; }
    reveal(paired);
    reveal(crate::native_stdio_guard::routed);
    let origin = channel.origin()->Some_0;
    let child = channel.child->Some_0;
    let result = match release.supervised.pipe_history().launches.last() {
        Ok(p) => Outcome::Admit(p.key().1),
        Err((error,_)) => Outcome::Error(error->Os_0),
    };
    paired_reply(channel,child,origin,result);
    if let Some(Ok(ChildStep::Exit(code))) = child.path.supervisor() {
        assert(child.end == child.at_fork);
        let word = crate::child::WaitStatus(crate::native_wait::exit_word(code));
        assert(code == 127);
        assert(crate::native_wait::exit_word(127) == 32512) by (compute);
        if let crate::launch::Stage::Spawned(a,_) = release.stage {
            let io = &release.restored;
            if a.start.terminal == word {
                let schedule = signals::restore_schedule(io);
                let history = io.chronology().take(signals::restore_start(io));
                assert(schedule.terminal == word);
                if a.pipes() == (false,false) {
                    let (completed,stop) = report.outcome.supervision()->Some_0;
                    crate::primary::exit_criterion(a,completed,history,schedule,stop);
                }
                assert(exit_observed(a,history,report,word));
            }
        }
    }
}

// A returning preparation failure belongs to the launch even when std
// returned no Child. Identify its native reply before the child drops
// stream owners. Only the private channel is observed through delivery.
#[verifier::spinoff_prover]
pub(crate) proof fn failed_preparation<K,S,C>(
    before:&K, command:&native_pipes::Command, lease:Option<native_pipes::Lease>,
    release:&native_parent::ParentRelease<S,K>, prior:&S, report:crate::launch::Report<crate::native_wait::Error>, after:&K,
    channel:Channel, origin:ForkOrigin, input:i32, output:i32, start:&C, stopped:&C, failure:crate::child_setup::Failure,
)
    where K:native_parent::ForkTimeline + crate::command_drop::Runtime,
        S:SignalIo<Mask=signals::Mask,Child=crate::native_signals::Action,Error=crate::native_wait::Error>,
        C:CallerHooks<Task=K::Task> + crate::command_setup::Linux + crate::native_group::Child,
    requires release.returned(before,command,lease,prior,report,after),
        low::born(before,&release.supervised), channel == low::last_channel(&release.supervised),
        channel.origin() == Some(origin), channel.child matches Some(child) && child.path == Path::Preparation(failure),
        channel_endpoints(channel.begin,channel.end) == Some((input,output)),
        input != output, origin.2.contains_key(input as u32), origin.2.contains_key(output as u32),
        start.table() == origin.2.remove(input as u32),
        crate::child_setup::prepared(origin,start,stopped,Some(failure)),
    ensures ({
        let child = channel.child->Some_0;
        let (step,e) = failure;
        &&& channel_origin(channel.begin,child.at_fork) == Some(origin)
        &&& channel_endpoints(channel.begin,child.at_fork) == Some((input,output))
        &&& origin.1.0 == (command.identity@,release.command.pgroup()) && origin.1.3 == command.fork_fields().3
        &&& stopped.child_birth() == Some(origin.0) && stopped.pid() == origin.0.1
        &&& native_pipes::same_high(start.table(),stopped.table())
        &&& !stopped.table().contains_key(input as u32) && stopped.table().contains_pair(output as u32,origin.2[output as u32])
        &&& match step {
            crate::child_setup::Step::Streams => stopped.moves().len() > start.moves().len() && stopped.moves().last().result == Err(e),
            crate::child_setup::Step::Credentials => stopped.credential_log().len() > start.credential_log().len()
                && stopped.credential_log().last().1 == Err(e),
            crate::child_setup::Step::Directory => stopped.trace().last() == Effect::ChangeDirectory(command.cwd_bytes()->Some_0,Err(e)),
            crate::child_setup::Step::Group => stopped.assignments().last() == (0,release.command.pgroup()->Some_0,Err(e)),
        }
        &&& child.path.supervisor() is None
        &&& child.end.last() matches Event::Send(fd,bytes,reply) && fd == output && packet(bytes,e)
            && if reply is Ok {
                &&& reply == Ok(8) && child.termination == Some(ChildEnd::Exit(1))
                &&& delivered(channel,e)
                &&& report.result() == Ok(crate::child::Outcome::LaunchFailed(crate::native_wait::Error::Os(e)))
            } else {
                &&& child.termination == Some(ChildEnd::Abort)
                &&& release.stage matches crate::launch::Stage::Spawned(a,_) && origin.0 == (a.handle,a.pid)
            }
    }),
{
    reveal(child_report);
    reveal(low::routed);
    reveal(paired);
    let child = channel.child->Some_0;
    assert(child.writer(output));
    assert(input >= 3 && output >= 3);
    native_pipes::routed_streams(origin.5,start,stopped,crate::child_setup::reply(Some(failure),crate::child_setup::Step::Streams));
    if failure.0 is Credentials {
        let log = stopped.credential_log();
        let calls = log.skip(start.credential_log().len() as int);
        crate::command_setup::failed(command.credentials,calls,failure.1);
        assert(calls.last() == log.last());
    }
}

// The channel begins with socketpair and the environment lock. Other
// native calls before the projected fork still occupy their own raw slots.
pub(super) closed spec fn observed_birth<I:Chronicle>(
    before:&I, after:&I, origin:ForkOrigin, pid:i32, mask:Option<fork_mask::Receipt>,
) -> bool {
    exists|at:int| before.history().len() <= at < after.history().len()
        && origin.0.0 == at
        && (#[trigger] after.history()[at]).0 == Call::ForkChannel(Event::Fork(Ok(pid),Some(origin),mask))
        && after.history().take(at).filter_map(|call:(Call,Reply)| event(call)).len() == before.trace().len() + 2
        && origin.2 == descriptors(after.slots_at(at))
}

// What the hooks and replacement record. Descriptor placement is a consequence
// of the preceding preparation, independent of the argument and lease proofs.
#[verifier::opaque]
pub(crate) closed spec fn installed<C:native_parent::CallerHooks>(
    state:(C,native_pipes::Command,Seq<Effect>), origin:ForkOrigin,
) -> bool {
    let (child,invocation,hooks) = state;
    &&& invocation.fork_fields() == origin.1 && child.child_birth() == Some(origin.0)
    &&& supervised_command::hook_run(hooks,(invocation.hooks@.len()-1) as usize,Ok(()))
    &&& installed_hooks(&child,origin.1,hooks)
    &&& installed_from_command(&child,origin.1)
    &&& installed_override(&child,origin.4)
    &&& native_parent::no_callers(origin.1.1) && origin.4 is None ==> child.environ() == origin.3.0
    &&& child.pid() == origin.0.1
    &&& 0 < invocation.hooks@.len() <= usize::MAX
}
// Every hook sequence starts with the assigned stream. Only built-in
// hooks determine whether the replacement still has that binding.
pub(crate) closed spec fn stream_at<C:Child>(
    original:DescriptorTable, origin:ForkOrigin, ready:&C, child:&C, fd:u32,
) -> bool {
    let binding = after_exec(fd,ready.table());
    &&& native_pipes::assigned(origin.5.sources(),fd,original,origin.2,binding)
    &&& builtins(origin.1.1,fd) ==> {
        let image = supervised_command::installed_image(child);
        &&& image.4 == caller_pipe(origin.1.1)
        &&& crate::exec_runtime::installed_fd(image.3,fd) ==
            if caller_closed(origin.1.1,fd) { None } else { binding }
    }
}
proof fn install_observed<C:CallerHooks + crate::command_setup::Linux + crate::native_group::Child>(
    original:DescriptorTable, origin:ForkOrigin, input:i32, output:i32, start:&C, ready:&C,
    state:(C,native_pipes::Command,Seq<Effect>),
)
    requires native_pipes::peers_above_stdio(origin.5),
        crate::stdio_guard::same_stdio(original,origin.2),
        input >= 3, output >= 3, input != output, origin.2.contains_key(output as u32),
        start.table() == origin.2.remove(input as u32),
        crate::child_setup::prepared(origin,start,ready,None),
        hook_frame(ready,&state.0,state.2,output as u32), installed(state,origin),
    ensures native_pipes::same_high(start.table(),ready.table()),
        forall|fd:u32| fd < 3 ==> #[trigger] stream_at(original,origin,ready,&state.0,fd),
        installed_writer(&state.0,output,origin.2),
{
    reveal(installed);
    let (child,command,hooks) = state;
    let image = supervised_command::installed_image(&child);
    native_pipes::routed_streams(origin.5,start,ready,Ok(()));
    crate::exec_runtime::installed_descriptor(image,(child.table(),image.4),image.5,output as u32);
    assert(ready.table().contains_key(output as u32));
    assert forall|fd:u32| fd < 3 implies #[trigger] stream_at(original,origin,ready,&child,fd) by {
        assert(native_pipes::assigned(origin.5.sources(),fd,start.table(),start.table(),after_exec(fd,ready.table())));
        assert(after_exec(fd,origin.2) == after_exec(fd,original));
        if builtins(origin.1.1,fd) {
            installed_caller(&child,origin.1,hooks,(command.hooks@.len()-1) as usize,fd);
        }
    }
}

pub(crate) open spec fn shell_fallback<C:CallerHooks>(child:&C) -> bool {
    child.trace().last() matches Effect::Exec(_,_,lookup,Ok(_)) && lookup.calls.last().origin is Shell
}
pub(crate) open spec fn installed_owner<F:OpenFile,C:Child>(owner:F,child:&C) -> bool {
    &&& crate::inheritance::marked(owner,child.table(),false)
    &&& crate::exec_runtime::installed_fd(supervised_command::installed_image(child).3,owner.slot())
        == Some(owner.description())
}

// Later lease hooks cannot undo a successful pass. A caller hook needs
// the per-slot condition on its own event in native_parent::preserved_later.
pub(crate) proof fn installed_capture<C:CallerHooks>(
    state:(C,native_pipes::Command,Seq<Effect>),origin:ForkOrigin,trailing:int,j:int,
)
    requires installed(state,origin), trailing >= 1,
    ensures native_pipes::captured_lease(origin.1.1,trailing) matches Some(files) ==>
        0 <= j < files.len() && native_parent::preserved_later(origin.1.1,state.2,
            origin.1.1.len()-1-trailing,files[j].slot()) ==> installed_owner(files[j],&state.0),
{
    reveal(installed);
    let (child,command,log) = state;
    let captures = origin.1.1;
    let count = (command.hooks@.len()-1) as usize;
    supervised_command::successful_hooks(log,count);
    if let Some(files) = native_pipes::captured_lease(captures,trailing) {
        let index = captures.len()-1-trailing;
        let end = (child.table(),log.last()->Hook_3.1.1);
        let image = supervised_command::installed_image(&child);
        assert(0 <= index < log.len());
        if 0 <= j < files.len() && native_parent::preserved_later(captures,log,index,files[j].slot()) {
            native_parent::retained_owner(captures,log,end,count,index,j);
            crate::exec_runtime::installed_descriptor(image,(child.table(),image.4),image.5,files[j].slot());
        }
    }
}
pub(crate) proof fn installed_inputs<C:CallerHooks>(
    state:(C,native_pipes::Command,Seq<Effect>),origin:ForkOrigin,
)
    requires installed(state,origin),
    ensures state.1.fork_fields() == origin.1, state.2.len()+1 == origin.1.1.len(),
        ({
            let child = &state.0;
            let image = supervised_command::installed_image(child);
            &&& child.trace().last() matches Effect::Exec(program,argv,lookup,Ok(_)) && {
                &&& (program,argv) == origin.1.2
                &&& lookup.context.envp == child.environ() && image.5.1 == child.directory()
                &&& native_parent::no_callers(origin.1.1) && origin.4 is None ==> lookup.context.envp == origin.3.0
                &&& image.2.map_values(|row:Vec<u8>|row@) == lookup.context.environment
                &&& if shell_fallback(child) {
                    let previous = lookup.calls[lookup.calls.len()-2];
                    &&& supervised_command::family::<C::Task>() is Gnu && lookup.calls.len() >= 2
                    &&& previous.reply() == Err(crate::execvp::ENOEXEC) && image.0 == b"/bin/sh"@
                    &&& crate::quoting::word_bytes(image.1)
                        == seq![b"/bin/sh"@,previous.path] + crate::execvp::remaining_args(argv)
                } else { crate::quoting::word_bytes(image.1) == argv }
            }
            &&& image.5.0 == origin.0.1
            &&& origin.4 matches Some(rows) ==> supervised_command::environment_replaced(image,rows@)
            &&& crate::exec_runtime::install_effects(image,(child.table(),image.4),image.5)
            &&& state.1.lease_hook(1) matches Some(owners) ==>
                forall|i:int| 0 <= i < owners.len() ==> installed_owner(#[trigger] owners[i],child)
        }),
{
    reveal(installed);
    supervised_command::successful_hooks(state.2,(state.1.hooks@.len()-1) as usize);
    let child = &state.0;
    let image = supervised_command::installed_image(child);
    let lookup = child.trace().last()->Exec_2;
    let source = lookup.source;
    crate::execvp::transferred(source.abi,source.observed_path(),origin.1.2.0,origin.1.2.1,
        lookup.context,crate::execvp::stack_limit(source.stackblock_bytes),source.errno,lookup.calls);
    if let Some(owners) = state.1.lease_hook(1) {
        assert forall|i:int| 0 <= i < owners.len() implies installed_owner(#[trigger] owners[i],child) by {
            installed_capture(state,origin,1,i);
        }
    }
}

// process::run_command and Tool::run_then accept arbitrary configured commands.
// As for every pass, SetFd relies on the borrowed binding at F_SETFD.
// The scratch hook is last, so it has no further caller effects to check.
// For an earlier lease, only later callbacks on its own slot matter.
pub(crate) proof fn installed_command<K,S,C>(
    before:&K,command:&native_pipes::Command,lease:Option<native_pipes::Lease>,
    release:&native_parent::ParentRelease<S,K>,prior:&S,report:crate::launch::Report<crate::native_wait::Error>,after:&K,
    channel:Channel, origin:ForkOrigin, input:i32, output:i32, start:&C, ready:&C,
    state:(C,native_pipes::Command,Seq<Effect>),index:int,
)
    where K:native_parent::ForkTimeline + crate::command_drop::Runtime,
        S:SignalIo<Mask=signals::Mask,Child=crate::native_signals::Action,Error=crate::native_wait::Error>,
        C:CallerHooks<Task=K::Task> + crate::command_setup::Linux + crate::native_group::Child,
    requires release.returned(before,command,lease,prior,report,after),
        low::born(before,&release.supervised), channel == low::last_channel(&release.supervised),
        channel.origin() == Some(origin), channel.child matches Some(child) && child.termination is None,
        channel_endpoints(channel.begin,channel.end) == Some((input,output)),
        input != output, origin.2.contains_key(input as u32), origin.2.contains_key(output as u32),
        start.table() == origin.2.remove(input as u32),
        crate::child_setup::prepared(origin,start,ready,None),
        hook_frame(ready,&state.0,state.2,output as u32), installed(state,origin),
    ensures release.stage matches crate::launch::Stage::Spawned(admission,_) && {
            &&& origin.0 == (admission.handle,admission.pid)
            &&& supervised_command::installed_image(&state.0).5.0 == admission.pid
            &&& state.1.pgroup() == Some(admission.group.configured())
            &&& ready.group() == if admission.group.configured() == 0 { admission.pid }
                else { admission.group.configured() }
        },
        report.outcome.supervision() is Some, channel.child->Some_0.at_fork == channel.child->Some_0.end,
        channel.child->Some_0.path.supervisor() == Some(Ok(ChildStep::Exec)),
        native_pipes::same_high(origin.2.remove(input as u32),ready.table()),
        forall|fd:u32| fd < 3 ==> #[trigger] stream_at(before.table(),origin,ready,&state.0,fd),
        supervised_command::directory_change(start,ready,command.cwd_bytes(),Ok(())),
        installed_writer(&state.0,output,origin.2),
        state.1.fork_fields() == origin.1, state.1.identity@ == command.identity@,
        state.1.credentials == command.credentials,
        state.1.cwd_bytes() == command.cwd_bytes(), state.1.env == command.env,
        supervised_command::environment(&command.env,origin.4),
        origin.4 matches Some(rows) ==> supervised_command::environment_replaced(supervised_command::installed_image(&state.0),rows@),
        state.0.trace().last() matches Effect::Exec(program,argv,lookup,Ok(image)) && {
            &&& program == command.line.program() && argv == command.line.argv()
            &&& lookup.context.envp == state.0.environ() && image.5.1 == state.0.directory()
            &&& native_parent::no_callers(origin.1.1) && origin.4 is None ==> lookup.context.envp == origin.3.0
            &&& image.2.map_values(|row:Vec<u8>|row@) == lookup.context.environment
        },
        state.1.hooks@.len() == command.hooks@.len() + (if lease is Some {2int} else {1int}),
        lease matches Some(file) ==> state.1.lease_hook(1) matches Some(extra) && {
            &&& extra == release.command.captures().last() && extra.len() == 1
            &&& crate::staged::duplicate_of(&file,&extra[0])
            &&& crate::inheritance::marked(extra[0],origin.2,true) && installed_owner(extra[0],&state.0)
        },
        0 <= index < command.hooks@.len() ==> {
            let entry = command.hooks@[index].capture();
            &&& state.1.hooks@[index].capture() == entry
            &&& entry matches Capture::Lease(files) ==> forall|j:int| 0 <= j < files.len()
                && native_parent::preserved_later(origin.1.1,state.2,index,(#[trigger] files[j]).slot())
                ==> installed_owner(files[j],&state.0)
        },
{
    reveal(child_report);
    reveal(low::routed);
    reveal(paired);
    assert(release.stage is Spawned);
    assert(channel.admits(origin.0));
    assert(input >= 3 && output >= 3);
    native_pipes::admitted_streams(before,&release.supervised,command,release.stage,origin);
    install_observed(before.table(),origin,input,output,start,ready,state);
    installed_inputs(state,origin);
    let hooks = origin.1.1;
    assert(command.fork_fields().1.len() == command.hooks@.len());
    if lease is Some {
        assert(hooks.drop_last().last() == hooks[hooks.len()-2]);
        assert(hooks.drop_last().drop_last() =~= command.fork_fields().1);
    }
    assert(hooks.len() == command.hooks@.len() + (if lease is Some {2int} else {1int}));
    if 0 <= index < command.hooks@.len() {
        assert(hooks[index] == hooks.drop_last()[index]);
        assert(hooks[index] == command.fork_fields().1[index]);
        assert(state.1.hooks@[index].capture() == hooks[index]);
        assert(command.hooks@[index].capture() == hooks[index]);
        let trailing = hooks.len()-1-index;
        if let Capture::Lease(files) = hooks[index] {
            assert(native_pipes::captured_lease(hooks,trailing) == Some(files));
            assert forall|j:int| 0 <= j < files.len() && native_parent::preserved_later(hooks,state.2,
                index,(#[trigger] files[j]).slot()) implies installed_owner(files[j],&state.0) by {
                installed_capture(state,origin,trailing,j);
            }
        }
    }
}
}
