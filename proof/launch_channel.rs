//! Refine the private Linux channel used by Rust's ordinary supervised fork.
use crate::inheritance::HookTarget;
use crate::inheritance::{DescriptorTable, Table, after_exec, retains};
use crate::native_commit::{
    self, Call, Observations, Reply, carries_slots, current_slots, unchanged_slots,
};
use crate::native_directory::descriptors;
use crate::native_fcntl::Target;
use crate::native_invocation::Running;
use crate::native_pipes::{
    Capture,
    native_parent::{self, CallerHooks},
};
use crate::native_stdio_guard::Bounds;
use crate::native_task::Current;
use crate::pre_exec::{
    encode_error, os_errno, packet, packet_errno, packet_roundtrip, valid_packet_footer,
};
use crate::staged::OpenFile;
use crate::stdio_guard::occupied as reserved_stdio;
use crate::supervised_command::{Child, ChildState, Effect};
use crate::{
    child_setup, command_setup, fork_mask, native_group, native_invocation, native_pipes,
    supervised_command,
};
use std::sync::Arc;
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

pub(super) proof fn project_event(history: Seq<(Call, Reply)>, step: (Call, Reply))
    ensures history.push(step).filter_map(|observation:(Call, Reply)| event(observation))
        == match event(step) {
            Some(value) => history.filter_map(|observation:(Call, Reply)| event(observation)).push(value),
            None => history.filter_map(|observation:(Call, Reply)| event(observation)),
        },
{
    let after = history.push(step);
    after.lemma_filter_map_take_succ(|observation:(Call, Reply)| event(observation), history.len() as int);
    assert(after.take(history.len() as int) =~= history);
    assert(after.take(after.len() as int) =~= after);
}

pub(super) closed spec fn append<I: Observations>(before: &I, after: &I, event: Event, reply: Reply) -> bool {
    after.history() == before.history().push((Call::ForkChannel(event), reply))
        && carries_slots(before,after)
}

pub(super) closed spec fn framed<I: Observations>(before: &I, after: &I, event: Event) -> bool {
    after.history() == before.history().push((Call::ForkChannel(event), Reply::Done))
        && unchanged_slots(before,after)
}

proof fn projected<I: Observations>(before: &I, after: &I, step: Event, reply: Reply)
    requires after.history() == before.history().push((Call::ForkChannel(step), reply)),
    ensures after.trace() == before.trace().push(step),
{
    project_event(before.history(), (Call::ForkChannel(step), reply));
}

pub(super) enum Fault { Footer, Read(i32), Short, Wait(i32) }

pub(super) enum Outcome { Admit(i32), Error(i32), Panic(Fault) }

enum ChildEnd { Exit(i32), Abort }

pub(super) closed spec fn payload(reply: Result<usize,i32>, bytes: Seq<u8>) -> Option<Seq<u8>> {
    match reply { Ok(n) if n > 0 => Some(bytes.take(n as int)), _ => None }
}

// The success branches of one kernel fork identify the same newborn
// process. PID remains the actual libc return on the parent branch.
pub(super) type Birth = (int,i32);

pub(super) type InheritedEnvironment = (usize,crate::execvp::Words);

// Fork clones the prepared child endpoints with the command. The table
// identifies the selected descriptions, including explicit high slots.
pub(super) type ForkInput = (native_pipes::ForkFields,native_pipes::ChildPipes);
pub(super) type ForkOrigin = (Birth,native_pipes::ForkFields,DescriptorTable,InheritedEnvironment,
    Option<supervised_command::Env>,native_pipes::ChildPipes);

pub(super) open spec fn reports_fork(receipt:fork_mask::Receipt,result:Result<i32,i32>) -> bool {
    fork_mask::captured(receipt) && receipt.fork.1 == result
}

pub(super) enum Perspective { Parent(crate::signals::Mask), Child }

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
        &&& observed_fork(Perspective::Parent(entry),self.receipt.fork.1,self.birth)
        &&& self.birth matches Some(id) ==> distinct::<C>(id)
    }

    pub(super) proof fn observed<C:crate::native_task::Execution>(self,entry:crate::signals::Mask)
        requires self.belongs::<C>(entry),
        ensures self.mask().target == crate::native_task::linked(C::musl()), self.mask().entry == entry,
            fork_mask::captured(self.mask()), fork_mask::saved(self.mask()),
            self.newborn() matches Some(id) ==> distinct::<C>(id) && self.mask().fork.1 == Ok(id.1),
    {}
}


pub(super) closed spec fn observed_fork(view: Perspective, reply: Result<i32,i32>, birth: Option<Birth>) -> bool {
    match (view,reply,birth) {
        (Perspective::Parent(_),Ok(pid),Some((_,newborn))) => pid > 0 && newborn == pid,
        (Perspective::Parent(_),Err(_),None) => true,
        (Perspective::Child,Ok(0),Some((_,newborn))) => newborn > 0,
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

    // Standard-library spawn channel on the ordinary fork route. Preserve
    // the result, birth, descriptor and packet observations used by our
    // shared guard, supervision driver, and transfer theorems.
    fn fork_channel(
        &mut self, view: Ghost<Perspective>, issued: &mut Tracked<Option<ParentFork>>, command: Ghost<ForkInput>, env: Ghost<Option<supervised_command::Env>>,
    ) -> (side: LaunchSide)
        requires reserved_stdio(old(self).table(),3),
        ensures
            final(self).pipe_history() == old(self).pipe_history(),
            launch_trace(old(self).trace(),final(self).trace(),side),
            native_commit::retains(old(self),final(self)),
            side matches LaunchSide::Parent(result) && !(result is Panic) ==>
                current_slots(final(self)) == current_slots(old(self)),
            view@ is Parent ==> side is Parent,
            view@ matches Perspective::Parent(entry) ==> match final(issued)@ {
                Some(token) => token.belongs::<Self::Task>(entry)
                    && channel_mask(old(self).trace(),final(self).trace()) == Some(token.mask())
                    && channel_birth(old(self).trace(),final(self).trace()) == token.newborn(),
                None => channel_mask(old(self).trace(),final(self).trace()) is None
                    && channel_birth(old(self).trace(),final(self).trace()) is None,
            },
            channel_origin(old(self).trace(),final(self).trace()) matches Some(origin) ==> {
                &&& (origin.1,origin.5) == command@ && origin.4 == env@ && retains(old(self).table(),origin.2)
                &&& origin.2 == descriptors(final(self).slots_at(fork_cut(old(self),final(self))))
                &&& final(self).history()[fork_cut(old(self),final(self))].0 matches Call::ForkChannel(Event::Fork(_,Some(at_birth),_))
                    && at_birth == origin
            },
            view@ is Child && side is Parent ==> (side matches LaunchSide::Parent(Outcome::Error(_))
                && channel_endpoints(old(self).trace(),final(self).trace()) is None),
            side matches LaunchSide::Parent(Outcome::Admit(pid)) ==>
                channel_origin(old(self).trace(),final(self).trace()) matches Some(origin)
                    && pid > 0 && origin.0.1 == pid
                    && (channel_mask(old(self).trace(),final(self).trace()) matches Some(mask) && reports_fork(mask,Ok(pid))),
            side matches LaunchSide::Parent(result) && !(result is Panic) ==>
                final(self).table() == old(self).table(),
            side matches LaunchSide::Child { output } ==>
                output >= 3 && final(self).table().contains_key(output as u32)
                    && !old(self).table().contains_key(output as u32)
                    && final(self).table() == old(self).table().insert(output as u32,final(self).table()[output as u32])
                    && final(self).table().remove(output as u32) == old(self).table()
                    && (channel_birth(old(self).trace(),final(self).trace()) matches Some((_,child)) && child > 0)
                    && match (channel_endpoints(old(self).trace(),final(self).trace()),
                              channel_origin(old(self).trace(),final(self).trace())) {
                        (Some((input,writer)),Some(origin)) => writer == output && input >= 3
                            && input != output && final(self).table() == origin.2.remove(input as u32),
                        _ => false,
                    };

    fn write(&mut self,fd: i32,bytes: &[u8;8]) -> (r: Result<usize,i32>)
        requires fd >= 0, old(self).table().contains_key(fd as u32),
        ensures final(self).pipe_history() == old(self).pipe_history(),
            framed(old(self),final(self),Event::Send(fd,bytes@,r)),
            r matches Ok(n) ==> n == 8;
}

proof fn preserved<I: Linux>(before: &I, after: &I, event: Event)
    requires framed(before,after,event),
    ensures after.trace() == before.trace().push(event), after.table() == before.table(),
        native_commit::retains(before,after),
{
    projected(before,after,event,Reply::Done);
    before.descriptor_cut();
    after.descriptor_cut();
}

spec fn completed(trace: Seq<Event>, start: Seq<Event>, interrupted: Event, last: Event) -> bool {
    &&& trace.len() > start.len()
    &&& start.is_prefix_of(trace.drop_last())
    &&& forall|i: int| start.len() <= i < trace.len() - 1 ==> #[trigger] trace[i] == interrupted
    &&& trace.last() == last
    &&& last != interrupted
}

spec fn wait_returned(trace: Seq<Event>,start: Seq<Event>,pid: i32,reply: Result<i32,i32>) -> bool {
    let (r,status) = match reply { Ok(word) => (Ok(pid),Some(word)), Err(e) => (Err(e),None) };
    completed(trace,start,Event::Wait(pid,0,Err(EINTR),None),Event::Wait(pid,0,r,status))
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

fn send_error<K: Linux>(io: &mut K, output: i32, raw: Option<i32>) -> (end: ChildEnd)
    requires output >= 0, old(io).table().contains_key(output as u32),
    ensures final(io).pipe_history() == old(io).pipe_history(),
        final(io).table() == old(io).table(), unchanged_slots(old(io),final(io)),
        native_commit::retains(old(io),final(io)),
        final(io).trace().len() == old(io).trace().len() + 1,
        old(io).trace().is_prefix_of(final(io).trace()),
        final(io).trace().last() matches Event::Send(fd, bytes, reply)
            && fd == output && (reply is Ok ==> reply == Ok(8)) && packet(bytes,os_errno(raw))
            && end == if reply == Ok(8usize) { ChildEnd::Exit(1) } else { ChildEnd::Abort },
{
    let bytes = encode_error(raw);
    let reply = io.write(output,&bytes);
    proof { preserved(old(io),io,Event::Send(output,bytes@,reply)); }
    if reply.is_err() { ChildEnd::Abort } else { ChildEnd::Exit(1) }
}

type Failure = (ChildEnd,Ghost<Option<i32>>);
enum HookDisposition { Continue, Terminal(Failure) }

// Record the operation's result independently of the wire representation.
macro_rules! failed {
    ($errno:expr, $send:expr) => { ($send, verus_exec_expr!(Ghost(Some($errno)))) };
}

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
                decision == HookDisposition::Terminal((ChildEnd::Exit(code),Ghost(None)))
                && final(io).trace() == old(io).trace(),
            Some(Err(errno)) => final(io).trace().drop_last() == old(io).trace()
                && final(io).trace().len() == old(io).trace().len() + 1
                && (final(io).trace().last() matches Event::Send(fd, bytes, reply)
                    && fd == output && (reply is Ok ==> reply == Ok(8)) && packet(bytes,errno)
                    && decision == HookDisposition::Terminal((
                        if reply == Ok(8usize) { ChildEnd::Exit(1) } else { ChildEnd::Abort },Ghost(Some(errno))))),
            None => false,
        },
{
    match crate::pre_exec::retained_callback(fork,command,setup,death,signals) {
        Err(errno) => HookDisposition::Terminal(failed!(errno,send_error(io,output,Some(errno)))),
        Ok(crate::launch::ChildStep::Exit(code)) => HookDisposition::Terminal((ChildEnd::Exit(code),Ghost(None))),
        Ok(crate::launch::ChildStep::Exec) => HookDisposition::Continue,
    }
}

spec fn terminal_writer(trace: Seq<Event>, before: Seq<Event>, output: i32,
    end: Option<Failure>, step: Option<Result<crate::launch::ChildStep,i32>>) -> bool {
    if trace == before {
        match end {
            None => step == Some(Ok(crate::launch::ChildStep::Exec)),
            Some((ChildEnd::Exit(code),cause)) => cause@ is None && code == 127
                && step == Some(Ok(crate::launch::ChildStep::Exit(code))),
            Some((ChildEnd::Abort,_)) => false,
        }
    } else {
        &&& trace.drop_last() == before
        &&& !(step matches Some(Ok(crate::launch::ChildStep::Exit(_))))
        &&& trace.last() matches Event::Send(fd,bytes,reply)
            && fd == output && (reply is Ok ==> reply == Ok(8))
            && (step matches Some(Err(errno)) ==> packet(bytes,errno))
            && (end matches Some((stop,cause)) && cause@ is Some && packet(bytes,cause@->Some_0)
                && stop == if reply == Ok(8usize) { ChildEnd::Exit(1) } else { ChildEnd::Abort })
    }
}
enum Stop<C> {
    Setup,
    Pipe,
    Hook(C,Seq<Effect>),
    Supervisor(C,Seq<Effect>),
    Lookup(C,Seq<Effect>,C),
}

// The same initial state, setup effects and first SIGPIPE request matter
// whether ownership transfers or a later operation reports a failure.
struct ChildTransfer<C,G> {
    entry: Ghost<(C,G)>,
    configured: Ghost<(C,G)>,
    reset: Ghost<Option<C>>,
    result: Result<Ghost<(C,native_pipes::Command,Seq<Effect>)>,(Failure,Ghost<Stop<C>>)>,
}
impl<C,G> ChildTransfer<C,G> {
    spec fn failure(&self) -> Option<Failure> {
        match self.result { Err((stop,_)) => Some(stop), Ok(_) => None }
    }
}
spec fn callbacks<C:CallerHooks>(before:&C, child:&C, fork:native_pipes::ForkFields,
    log:Seq<Effect>, result:Result<(),i32>) -> bool {
    &&& 0 < fork.1.len() <= usize::MAX
    &&& supervised_command::hook_run(log,(fork.1.len()-1) as usize,result)
    &&& native_parent::restore_history(fork.1,log,child.image())
    &&& before.image() == if log.len() == 0 { child.image() } else { log[0]->Hook_3.0 }
    &&& child.image().0 == child.table() && child.pid() == before.pid()
    &&& native_parent::no_callers(fork.1) ==> child.directory() == before.directory() && child.environ() == before.environ()
}
spec fn child_prefix<C:CallerHooks + native_pipes::ForkChild,G:native_group::Child,I:command_setup::Linux>(
    end:ChildTransfer<C,G>, inputs:child_setup::Inputs, ids0:&I, ids:&I, env:Option<supervised_command::Env>,
    step:Option<Result<crate::launch::ChildStep,i32>>,
) -> bool {
    let (start,group) = end.entry@;
    let (prepared,assigned) = end.configured@;
    let fork = inputs.command.fork_fields();
    let site = end.result->Err_0.1@;
    let cause = end.result->Err_0.0.1@;
    let error = cause->Some_0;
    let setup_failed = end.result is Err && site is Setup;
    let pipe_failed = end.result is Err && site is Pipe;
    let ready = end.reset@->Some_0;
    &&& start.pid() == group.pid()
    &&& child_setup::prepared(inputs,&start,&prepared,ids0,ids,&group,&assigned,
        if setup_failed { Err(error) } else { Ok(()) })
    &&& if setup_failed { end.reset@ is None } else {
        &&& end.reset@ is Some && ready.pid() == start.pid() && ready.table() == prepared.table()
        &&& ready.directory() == prepared.directory() && ready.environ() == prepared.environ()
        &&& native_invocation::pipe_effect(&prepared,&ready,native_invocation::libc::SIG_DFL,
            if pipe_failed { Err(error) } else { Ok(()) })
    }
    &&& match end.result {
        Ok(state) => step == Some(Ok(crate::launch::ChildStep::Exec))
            && hook_input(&state@.0,state@.2) == ready.table()
            && (native_parent::no_callers(fork.1) ==> state@.0.directory() == prepared.directory()
                && (env is None ==> state@.0.environ() == start.environ())),
        Err((stop,_)) => match site {
            Stop::Setup | Stop::Pipe => cause is Some && step is None,
            Stop::Hook(child,log) => cause is Some && step is None
                && callbacks(&ready,&child,fork,log,Err(error)),
            Stop::Supervisor(child,log) => callbacks(&ready,&child,fork,log,Ok(())) && match step {
                Some(Err(e)) => cause == Some(e),
                Some(Ok(crate::launch::ChildStep::Exit(code))) => cause is None && stop.0 == ChildEnd::Exit(code),
                _ => false,
            },
            Stop::Lookup(child,log,after) => {
                &&& cause is Some && step == Some(Ok(crate::launch::ChildStep::Exec))
                &&& callbacks(&ready,&child,fork,log,Ok(()))
                &&& supervised_command::lookup_from(&child,&after,fork.2,env,Err(error))
            },
        },
    }
}

// Split the pinned Rust closure loop at its registered last slot. The
// invocation receipt ties its group, all preceding slots, and the supervisor
// capture to the command that prepared stdio and will transfer the image.
fn supervised_child_command<
    K: Linux, I: command_setup::Linux,
    C: native_parent::CallerHooks + native_pipes::ForkChild, G: native_group::Child,
    D: crate::launch::ParentDeath<Error = i32>,
    S: crate::signals::SignalIo<
        Error = i32, Mask = crate::native_delivery::Mask, Child = crate::native_signals::Action,
    >,
>(
    io: &mut K, output: i32, prepared: Ghost<ForkInput>, command: native_pipes::Command,
    config: child_setup::Configuration, env: Option<&supervised_command::Env>,
    ids: &mut I, mut directory: C, group: &mut G,
    setup: Ghost<crate::launch::ChildSetup<crate::native_delivery::Mask,crate::native_signals::Action>>,
    death: &mut D, signals: &mut S,
) -> (end: ChildTransfer<C,G>)
    requires child_setup::admissible(child_setup::Inputs { command: &command, config },directory.table()), old(group).pid() > 0,
        prepared@ == (command.fork_fields(),*config.child),
        command.line.live(), supervised_command::live_override(env),
        directory.pid() == old(group).pid(),
        command.hooks@.len() > 0,
        native_parent::owns_prefix(&command,directory.table().remove(output as u32)),
        command.hooks@.last() == native_pipes::CommandHook::Supervisor(setup@),
        old(death).phase() is BeforeRegistration,
        old(signals).phase() == crate::signals::Phase::Ready(setup@.saved().1,setup@.saved().2),
        output >= 3, old(io).table() == directory.table(),
        old(io).table().contains_key(output as u32),
    ensures final(io).table() == old(io).table(),
        final(group).pid() == old(group).pid(),
        terminal_writer(final(io).trace(),old(io).trace(),output,end.failure(),
            crate::launch::child_reply(&setup@,final(death).phase(),final(signals).phase())),
        end.entry@ == (directory,*old(group)), end.configured@.1 == *final(group),
        child_prefix(end,child_setup::Inputs {command:&command,config},old(ids),final(ids),borrowed(env),
            crate::launch::child_reply(&setup@,final(death).phase(),final(signals).phase())),
        end.result matches Ok(state) ==> {
            let (child,invocation,hooks) = state@;
            &&& invocation.fork_fields() == prepared@.0
            &&& 0 < invocation.hooks@.len() <= usize::MAX
            &&& supervised_command::hook_run(hooks,(invocation.hooks@.len()-1) as usize,Ok(()))
            &&& installed_hooks(&child,prepared@.0,hooks)
            &&& forall|fd:u32| fd < 3 ==>
                native_pipes::assigned(prepared@.1.sources(),fd,config.original@,old(io).table(),
                    #[trigger] after_exec(fd,hook_input(&child,hooks)))
            &&& installed_from_command(&child,prepared@.0)
            &&& installed_override(&child,borrowed(env))
            &&& native_parent::no_callers(prepared@.0.1) && env is None ==> child.environ() == directory.environ()
            &&& supervised_command::installed_image(&child).5.0 == directory.pid()
            &&& installed_writer(&child,output,old(io).table())
        },
{
    let fork = Ghost(prepared@.0);
    let ghost entry = (directory,*group);
    macro_rules! finish {
        ($cut:expr, $reset:expr, $result:expr) => {
            ChildTransfer {
                entry: verus_exec_expr!(Ghost(entry)),
                configured: $cut,
                reset: $reset,
                result: $result,
            }
        };
    }
    macro_rules! stopped {
        ($cut:expr,$reset:expr,Stop::$site:ident $( ($($arg:tt)*) )?,$end:expr) => {
            finish!($cut,$reset,Err(($end,verus_exec_expr!(Ghost(Stop::$site $( ($($arg)*) )?)))))
        };
    }
    proof {
        let inherited = directory.table().remove(output as u32);
        native_parent::outside_prefix(&command,inherited,output as u32);
    }
    macro_rules! observe_slot {
        ($reply:expr) => {
            proof! {
                if let Ok(unit) = $reply { assert(unit == ()); }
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
        ($cut:expr, $reset:expr, $child:expr, $command:expr, $argv:expr, $hooks:expr, $early:expr) => {{
            proof! {
                reveal(native_parent::restore_history);
                let state = &$child;
                let invocation = &$command;
                assert(invocation.fork_fields() == fork@);
                assert(invocation.hooks@.len() > 0);
                if let Ok(unit) = $early { assert(unit == ()); }
                assert($early == Ok(()));
                assert(supervised_command::hook_run($hooks@,(invocation.hooks@.len()-1) as usize,$early));
                assert(supervised_command::successful_replacement(state,$argv@.map_values(|word:Vec<u8>| word@)));
                assert(installed_from_command(state,fork@));
                assert(installed_override(state,borrowed(env)));
                let image = supervised_command::installed_image(state);
                crate::exec_runtime::installed_descriptor(
                    image,(state.table(),image.4),image.5,output as u32);
                assert(installed_writer(state,output,old(io).table()));
            }
            finish!($cut,$reset,Ok(verus_exec_expr!(Ghost(($child,$command,$hooks@)))))
        }};
    }
    let input = child_setup::Inputs { command: &command, config };
    let prepared = child_setup::prepare(input,&mut directory,ids,group);
    observe_slot!(prepared);
    let prepared_cut = Ghost((directory,*group));
    if let Err(errno) = prepared {
        return stopped!(prepared_cut,verus_exec_expr!(Ghost(None)),Stop::Setup,failed!(errno,send_error(io,output,Some(errno))));
    }
    directory.observe_restore_frame();
    let pipe = native_invocation::default_pipe(&mut directory);
    directory.observe_restore_frame();
    let reset = Ghost(Some(directory));
    if let Err(errno) = pipe {
        return stopped!(prepared_cut,reset,Stop::Pipe,failed!(errno,send_error(io,output,Some(errno))));
    }
    let (early,command,mut directory,hook_log) =
        native_parent::run_ordered_hooks(command,directory,reset,Ghost(output as u32));
    if let Err(errno) = early {
        return stopped!(prepared_cut,reset,Stop::Hook(directory,hook_log@),
            failed!(errno,send_error(io,output,Some(errno))));
    }
    proof { if let Ok(unit) = early { assert(unit == ()); } }
    match supervisor_terminal(io,output,fork,&command,setup,death,signals) {
        HookDisposition::Terminal(end) =>
            return stopped!(prepared_cut,reset,Stop::Supervisor(directory,hook_log@),end),
        HookDisposition::Continue => {},
    }
    let program = command.line.get_program_cstr();
    let argv = command.line.read_argv();
    let before = Ghost(directory);
    match supervised_command::child_exec(&mut directory,program,&argv,env) {
        Ok(()) => observe_transfer!(prepared_cut,reset,directory,command,argv,hook_log,early),
        Err(errno) => stopped!(prepared_cut,reset,Stop::Lookup(before@,hook_log@,directory),
            failed!(errno,send_error(io,output,Some(errno)))),
    }
}
spec fn hook_input<C:Child>(child:&C, hooks:Seq<Effect>) -> DescriptorTable {
    if hooks.len() == 0 { child.table() } else { hooks[0]->Hook_3.0.0 }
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
spec fn installed_writer<C:Child>(child:&C, fd:i32, inherited:DescriptorTable) -> bool {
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
    &&& bytes.len() == 8
    &&& if needs_wait(r,bytes) {
        exists|w: Result<i32,i32>| #[trigger] wait_returned(trace,start,pid,w)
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
    -> (cuts:(Seq<Event>,Seq<Event>,Result<usize,i32>,Seq<u8>))
    requires report(start,trace,input,output,pid,result),
    ensures start.is_prefix_of(trace),
        ({
            let (read,settled,reply,body) = cuts;
            resolved(read,settled,pid,reply,body,result) &&
            start.len() < read.len() && read.is_prefix_of(trace) && reply != Err(EINTR)
            && read.last() == Event::Receive(input,0,reply,payload(reply,body))
            && (if result is Panic { trace == settled } else { trace == settled.push(Event::Close(input)) })
        }),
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
        let w = choose|w: Result<i32,i32>| #[trigger] wait_returned(settled,read,pid,w)
            && result == observed(reply,body,pid,Some(w));
        assert(read.is_prefix_of(settled.drop_last()));
        assert(settled.drop_last().is_prefix_of(settled));
        assert(read.is_prefix_of(settled));
    } else {
        assert(read == settled);
    }
    assert(start.is_prefix_of(settled));
    assert(settled.is_prefix_of(trace));
    assert(read.is_prefix_of(trace));
    (read,settled,reply,body)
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
                        && report(guarded.push(Event::Fork(Ok(pid),Some(origin),Some(mask))).push(Event::Unlock(environment)),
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
    let body = Seq::new(8,|_| 0u8);
    assert(completed(read,closed,Event::Receive(3,0,Err(EINTR),None),
        Event::Receive(3,0,Ok(0),payload(Ok(0),body))));
    assert(resolved(read,read,2,Ok(0),body,Outcome::Admit(2)));
    assert(report(ready,read.push(Event::Close(3)),3,4,2,Outcome::Admit(2)));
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

pub(super) open spec fn channel_birth(start: Seq<Event>, trace: Seq<Event>) -> Option<Birth> {
    match channel_origin(start,trace) { Some(origin) => Some(origin.0), None => None }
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

spec fn cause(end:Option<Failure>) -> Option<i32> {
    match end { Some((_,error)) => error@, None => None }
}

// Match the two fork observations. The only transport premise is the data
// on a successful read from this isolated channel. A receive can still
// fail, including after an acknowledged send.
spec fn intact(start:Seq<Event>, cut:Seq<Event>, child:Seq<Event>, parent:Seq<Event>,
    origin:ForkOrigin, input:i32, output:i32, end:Option<Failure>,
    step:Option<Result<crate::launch::ChildStep,i32>>) -> bool {
    &&& launch_trace(start,cut,LaunchSide::Child { output })
    &&& channel_origin(start,cut) == Some(origin) && channel_origin(start,parent) == Some(origin)
    &&& channel_endpoints(start,cut) == Some((input,output))
    &&& channel_endpoints(start,parent) == Some((input,output))
    &&& terminal_writer(child,cut,output,end,step)
    &&& forall|i:int| start.len() <= i < parent.len() ==> match #[trigger] parent[i] {
        Event::Receive(fd,_,Ok(n),data) if fd == input => data == queued(cut,child)
            && n == match data { Some(bytes) => bytes.len(), None => 0nat },
        _ => true,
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

proof fn paired_reply(start:Seq<Event>, cut:Seq<Event>, child:Seq<Event>, parent:Seq<Event>,
    origin:ForkOrigin, input:i32, output:i32, end:Option<Failure>,
    step:Option<Result<crate::launch::ChildStep,i32>>, result:Outcome)
    requires intact(start,cut,child,parent,origin,input,output,end,step),
        launch_trace(start,parent,LaunchSide::Parent(result)),
    ensures match result {
        Outcome::Admit(pid) => queued(cut,child) is None && pid == origin.0.1,
        Outcome::Error(e) => queued(cut,child) is Some && end == Some((ChildEnd::Exit(1),Ghost(Some(e))))
            && packet_wait(parent,origin.0.1),
        Outcome::Panic(Fault::Wait(e)) => parent.last() == Event::Wait(origin.0.1,0,Err(e),None),
        Outcome::Panic(Fault::Read(e)) => e != EINTR
            && exists|i:int| start.len() <= i < parent.len() && #[trigger] parent[i] == Event::Receive(input,0,Err(e),None),
        _ => false,
    },
{
    let k = start.len() as int;
    let unlocked = start.push(parent[k]).push(parent[k+1]).push(parent[k+2]).push(Event::Unlock(origin.3));
    let pid = origin.0.1;
    let message = queued(cut,child);
    assert(report(unlocked,parent,input,output,pid,result));
    let (read,settled,reply,body) = prove_report_prefix(unlocked,parent,input,output,pid,result);
    assert(parent[read.len()-1] == read.last());
    assert(from_peer(message,message is None,reply,body));
    ordinary_receive(message,message is None,cause(end),reply,body);
    if needs_wait(reply,body) {
        let w = choose|w:Result<i32,i32>| #[trigger] wait_returned(settled,read,pid,w) &&
            result == observed(reply,body,pid,Some(w));
        if let Ok(word) = w {
            if crate::native_wait::terminal_encoding(word) { crate::native_wait::terminal_decode(word); }
        }
        if let Err(e) = reply { assert(parent[read.len()-1] == Event::Receive(input,0,Err(e),None)); }
    }
}

// A successful wait on a traced child can describe a stop. It still
// satisfies Rust's success test and propagates the setup error.
proof fn traced_stop(bytes:Seq<u8>, errno:i32)
    requires packet(bytes,errno),
    ensures resolved(seq![],seq![Event::Wait(2,0,Ok(2),Some(0x137f))],2,Ok(8),bytes,Outcome::Error(errno)),
        crate::child::decoded(0x137f) == Some(crate::child::Child::Stopped(19)),
        !crate::native_wait::terminal_encoding(0x137f),
{
    packet_roundtrip(bytes,errno);
    assert(0x137fi32 as u8 == 127u8 && ((0x137fi32 >> 8) as u8) == 19u8
        && (((0x137fi32 >> 8) & 255i32) << 8) == 0x1300i32) by(bit_vector);
    let trace = seq![Event::Wait(2,0,Ok(2),Some(0x137f))];
    assert(wait_returned(trace,seq![],2,Ok(0x137f)));
}
spec fn exit_observed(a:crate::supervision::Admission, done:crate::launch::Finished<crate::native_wait::Error>,
    report:crate::launch::Report<crate::native_wait::Error>, word:crate::child::WaitStatus) -> bool {
    &&& (report.outcome == crate::launch::CommandResult::Exited(word) <==>
        a.pipes() == (false,false) && crate::primary::no_fault(a.first,done.chronology))
    &&& forall|w| #[trigger] crate::primary::reports(report.outcome,w) ==> w == word
    &&& report.result() != Ok(crate::child::Outcome::Exited(crate::child::WaitStatus(0)))
}
spec fn packetless_report(
    stage:crate::launch::Stage<crate::native_delivery::Mask,crate::native_wait::Error>,
    report:crate::launch::Report<crate::native_wait::Error>, code:i32,
) -> bool {
    let word = crate::child::WaitStatus(crate::native_wait::exit_word(code));
    if let crate::launch::Stage::Spawned(a,_,Some(done)) = stage {
        a.start.terminal == word && word.0 != 0
            && crate::launch::reported(stage,crate::native_delivery::watched_mask(),
                crate::native_wait::Error::ImplicitPipes,report)
            ==> exit_observed(a,done,report,word)
    } else { true }
}

// Derive the public branch without assuming either admission or rejection.
proof fn reported_child<K:native_parent::ForkTimeline,S,C,G>(
    before:&K, release:&native_parent::ParentRelease<S,K>, report:crate::launch::Report<crate::native_wait::Error>,
    cut:Seq<Event>, child:Seq<Event>, origin:ForkOrigin, input:i32, output:i32, end:ChildTransfer<C,G>,
    step:Option<Result<crate::launch::ChildStep,i32>>)
    requires
        release.channel_report(before,report),
        !crate::native_stdio_guard::same_launches(before,&release.supervised),
        ({
            let channel = crate::native_stdio_guard::last_channel(&release.supervised);
            intact(channel.begin,cut,child,channel.end,origin,input,output,end.failure(),step)
        }),
    ensures if end.failure() matches Some((ChildEnd::Exit(1),why)) && why@ is Some {
        let e = cause(end.failure())->Some_0;
        &&& queued(cut,child) is Some
        &&& packet_wait(crate::native_stdio_guard::last_channel(&release.supervised).end,origin.0.1)
        &&& release.stage is Failed
        &&& report.outcome == crate::launch::CommandResult::LaunchFailed(crate::native_wait::Error::Os(e))
        &&& report.result() == Ok(crate::child::Outcome::LaunchFailed(crate::native_wait::Error::Os(e)))
    } else {
        &&& queued(cut,child) is None
        &&& release.stage matches crate::launch::Stage::Spawned(admission,_,_)
            && origin.0 == (admission.handle,admission.pid)
        // EOF does not identify the cause. If the child took the hook's
        // _exit and that call determined the kernel's final word, every
        // returned status and the producer gate must agree with it.
        &&& (step matches Some(Ok(crate::launch::ChildStep::Exit(code))) ==> (
            code == 127 && end.failure() == Some((ChildEnd::Exit(code),Ghost(None)))
            && packetless_report(release.stage,report,code)
        ))
    },
{
    let channel = crate::native_stdio_guard::last_channel(&release.supervised);
    let result = match release.supervised.pipe_history().launches.last().1 {
        Ok(p) => Outcome::Admit(p.key().1),
        Err((error,_)) => Outcome::Error(error->Os_0),
    };
    paired_reply(channel.begin,cut,child,channel.end,origin,input,output,end.failure(),step,result);
    if let Some(Ok(crate::launch::ChildStep::Exit(code))) = step {
        assert(terminal_writer(child,cut,output,end.failure(),step));
        assert(child == cut);
        assert(end.failure() == Some((ChildEnd::Exit(code),Ghost(None))));
        let word = crate::child::WaitStatus(crate::native_wait::exit_word(code));
        if let crate::launch::Stage::Spawned(a,_,Some(done)) = release.stage {
            if a.start.terminal == word && word.0 != 0 && crate::launch::reported(release.stage,
                crate::native_delivery::watched_mask(),crate::native_wait::Error::ImplicitPipes,report)
            {
                assert(done.schedule.terminal == word);
                if a.pipes() == (false,false) {
                    crate::primary::exit_criterion(a,done.completed,done.chronology,done.schedule,done.stop);
                }
                assert(exit_observed(a,done,report,word));
            }
        }
        assert(packetless_report(release.stage,report,code));
    }
}

pub(super) open spec fn fork_cut<I:Observations>(before:&I, after:&I) -> int {
    let start = before.history().len() as int;
    start + if event(after.history()[start]) is None { 5int } else { 2int }
}

// Reify the executing child at the zero return from the same fork. This is
// a view of its existing process state, with no second lookup or allocation.
trait ChildProjection: Linux {
    type Child: native_parent::CallerHooks<Task=Self::Task> + native_pipes::ForkChild;
    type Group: native_group::Child;

    // These are the descriptor and group views of the very task that received zero.
    fn child_projection(&self, begin: Ghost<Seq<Event>>, output: i32) -> (r: (Self::Child,Self::Group))
        requires launch_trace(begin@,self.trace(),LaunchSide::Child { output }),
        ensures r.0.table() == self.table(), r.0.pid() == r.1.pid(),
            r.0.pid() == channel_origin(begin@,self.trace())->Some_0.0.1,
            (r.0.exec_context().envp,r.0.exec_context().environment) == channel_origin(begin@,self.trace())->Some_0.3,
            r.0.environ() == r.0.exec_context().envp;
}

// Built-in hooks can restore a closed caller slot. Every other stream
// must come from this fork's prepared source and this fork's table.
spec fn installed_stream(origin:ForkOrigin, fd:u32, installed:Option<int>) -> bool {
    if caller_closed(origin.1.1,fd) { installed is None }
    else { native_pipes::assigned(origin.5.sources(),fd,origin.2,origin.2,installed) }
}
#[verifier::opaque]
pub(crate) closed spec fn installed<C:native_parent::CallerHooks>(
    state:(C,native_pipes::Command,Seq<supervised_command::Effect>), origin:ForkOrigin, output:i32,
) -> bool {
    let (child,invocation,hooks) = state;
    &&& invocation.fork_fields() == origin.1
    &&& supervised_command::hook_run(hooks,(invocation.hooks@.len()-1) as usize,Ok(()))
    &&& installed_hooks(&child,origin.1,hooks)
    &&& forall|fd:u32| fd < 3 && #[trigger] builtins(origin.1.1,fd) ==> {
        let image = supervised_command::installed_image(&child);
        &&& image.4 == caller_pipe(origin.1.1)
        &&& installed_stream(origin,fd,crate::exec_runtime::installed_fd(image.3,fd))
    }
    &&& installed_from_command(&child,origin.1)
    &&& installed_override(&child,origin.4)
    &&& native_parent::no_callers(origin.1.1) && origin.4 is None ==> child.environ() == origin.3.0
    &&& supervised_command::installed_image(&child).5.0 == origin.0.1
    &&& installed_writer(&child,output,origin.2)
    &&& 0 < invocation.hooks@.len() <= usize::MAX
}
pub(crate) open spec fn shell_fallback<C:CallerHooks>(child:&C) -> bool {
    child.trace().last() matches Effect::Exec(_,_,lookup,Ok(_)) && lookup.calls.last().origin is Shell
}
pub(crate) open spec fn installed_owner<F:OpenFile,C:Child>(owner:Arc<F>,child:&C) -> bool {
    &&& crate::inheritance::marked(owner,child.table(),false)
    &&& crate::exec_runtime::installed_fd(supervised_command::installed_image(child).3,owner.slot())
        == Some(owner.description())
}

// Later lease hooks cannot undo a successful pass. A caller hook needs
// the per-slot condition on its own event in native_parent::preserved_later.
pub(crate) proof fn installed_capture<C:CallerHooks>(
    state:(C,native_pipes::Command,Seq<Effect>),origin:ForkOrigin,output:i32,trailing:int,j:int,
)
    requires installed(state,origin,output), trailing >= 1,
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
    state:(C,native_pipes::Command,Seq<Effect>),origin:ForkOrigin,output:i32,
)
    requires installed(state,origin,output),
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
            installed_capture(state,origin,output,1,i);
        }
    }
}

// Tool::run_command and Tool::run_then accept arbitrary configured commands.
// As for every pass, SetFd relies on the borrowed binding at F_SETFD.
// The scratch hook is last, so it has no further caller effects to check.
// For an earlier lease, only later callbacks on its own slot matter.
pub(crate) proof fn installed_command<K:native_parent::ForkTimeline,S,C:CallerHooks<Task=K::Task>>(
    before:&K,command:&native_pipes::Command,lease:Option<native_pipes::Lease>,
    release:&native_parent::ParentRelease<S,K>,admission:crate::supervision::Admission,
    origin:ForkOrigin,state:(C,native_pipes::Command,Seq<Effect>),output:i32,index:int,
)
    requires native_parent::launched(before,command,lease,release,admission),
        crate::native_stdio_guard::last_origin(&release.retiring) == Some(origin), installed(state,origin,output),
    ensures state.1.fork_fields() == origin.1, origin.0 == (admission.handle,admission.pid),
        state.1.identity@ == command.identity@, supervised_command::installed_image(&state.0).5.0 == admission.pid,
        state.1.pgroup == Some(admission.group.configured()), state.1.credentials == command.credentials,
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
            &&& crate::staged::duplicate_of(&file,&*extra[0])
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
    installed_inputs(state,origin,output);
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
                installed_capture(state,origin,output,trailing,j);
            }
        }
    }
}
enum ChildSide<C,G> { NoChild(i32), Terminal(i32,Ghost<Seq<Event>>,ChildTransfer<C,G>) }
fn fork_child<
    K: ChildProjection, I: command_setup::Linux,
    D: crate::launch::ParentDeath<Error = i32>,
    S: crate::signals::SignalIo<
        Error = i32, Mask = crate::native_delivery::Mask, Child = crate::native_signals::Action,
    >,
>(
    io: &mut K, command: native_pipes::Command, config: child_setup::Configuration,
    env: Option<&supervised_command::Env>,
    ids: &mut I,
    setup: Ghost<crate::launch::ChildSetup<crate::native_delivery::Mask,crate::native_signals::Action>>,
    death: &mut D, signals: &mut S,
) -> (result: ChildSide<K::Child,K::Group>)
    requires child_setup::admissible(child_setup::Inputs { command: &command, config },old(io).table()),
        command.line.live(), supervised_command::live_override(env),
        command.hooks@.len() > 0, native_parent::owns_prefix(&command,old(io).table()),
        command.hooks@.last() == native_pipes::CommandHook::Supervisor(setup@),
        old(death).phase() is BeforeRegistration,
        old(signals).phase() == crate::signals::Phase::Ready(setup@.saved().1,setup@.saved().2),
    ensures match result {
        ChildSide::NoChild(errno) => launch_trace(old(io).trace(),final(io).trace(),
            LaunchSide::Parent(Outcome::Error(errno))) && channel_endpoints(old(io).trace(),final(io).trace()) is None,
        ChildSide::Terminal(output,cut,end) => {
            let origin = channel_origin(old(io).trace(),cut@);
            &&& launch_trace(old(io).trace(),cut@,LaunchSide::Child { output })
            &&& origin is Some
            &&& origin->Some_0.1 == command.fork_fields() && origin->Some_0.5 == *config.child
            &&& origin->Some_0.1.1.len() > 0 && origin->Some_0.1.1.last() == Capture::Supervisor(setup@)
            &&& origin->Some_0.4 == borrowed(env)
            &&& terminal_writer(final(io).trace(),cut@,output,end.failure(),
                crate::launch::child_reply(&setup@,final(death).phase(),final(signals).phase()))
            &&& end.entry@.0.pid() == origin->Some_0.0.1 && end.entry@.0.table() == final(io).table()
            &&& child_prefix(end,child_setup::Inputs {command:&command,config},old(ids),final(ids),origin->Some_0.4,
                crate::launch::child_reply(&setup@,final(death).phase(),final(signals).phase()))
            &&& end.result matches Ok(state) ==> installed(state@,origin->Some_0,output)
        },
    },
{
    let ghost begin = io.trace();
    let mut issued = Tracked(None);
    let choice = Linux::fork_channel(io,Ghost(Perspective::Child),&mut issued,
        Ghost((command.fork_fields(),*config.child)),Ghost(borrowed(env)));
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
                assert(command.hooks@[command.hooks@.len()-1] == native_pipes::CommandHook::Supervisor(setup@));
                assert(origin.1.1.len() == command.hooks@.len());
                assert(origin.1.1.last() == Capture::Supervisor(setup@));
                assert forall|fd:u32| fd < 3 implies
                    #[trigger] io.table().contains_key(fd) && io.table()[fd] == old(io).table()[fd]
                by {}
            }
            let end = supervised_child_command(io,output,Ghost((origin.1,origin.5)),command,config,env,
                ids,child,&mut group,setup,death,signals);
            proof {
                if let Ok(ref state) = end.result {
                    let (child,invocation,hooks) = state@;
                    assert(0 < invocation.hooks@.len() <= usize::MAX);
                    assert(invocation.fork_fields() == origin.1);
                    assert(origin.1.1.len() == invocation.hooks@.len());
                    assert(supervised_command::installed_image(&child).5.0 == origin.0.1);
                    assert(supervised_command::hook_run(hooks,(invocation.hooks@.len()-1) as usize,Ok(())));
                    assert forall|fd:u32| fd < 3 && #[trigger] builtins(origin.1.1,fd) implies {
                        let image = supervised_command::installed_image(&child);
                        &&& image.4 == caller_pipe(origin.1.1)
                        &&& installed_stream(origin,fd,crate::exec_runtime::installed_fd(image.3,fd))
                    } by {
                        installed_caller(&child,origin.1,hooks,(invocation.hooks@.len()-1) as usize,fd);
                        assert(native_pipes::assigned(config.child.sources(),fd,config.original@,io.table(),
                            after_exec(fd,hook_input(&child,hooks))));
                        assert(old(io).table().contains_key(fd));
                        assert(origin.2.contains_key(fd));
                        if !config.original@.contains_key(fd) {
                            assert(origin.2[fd].close_on_exec);
                        }
                    }
                    assert(installed(state@,origin,output)) by { reveal(installed); }
                }
            }
            ChildSide::Terminal(output,Ghost(cut),end)
        }
        _ => unreachable!(),
    }
}

}
