//! Refine the private Linux channel used by Rust's ordinary supervised fork.

#[cfg(pinned_response)]
use crate::inheritance::HookTarget;
use crate::inheritance::{DescriptorTable, Table, after_exec, retains};
use crate::native_commit::{
    self, Call, Observations, Reply, carries_slots, current_slots, unchanged_slots,
};
use crate::native_direct_output::close_call;
use crate::native_directory::{Slots, descriptors, has_slot, marked};
use crate::native_fcntl::{self, Target};
#[cfg(pinned_response)]
use crate::native_invocation::Running;
#[cfg(pinned_response)]
use crate::native_pipes::{
    Capture,
    native_parent::{self, CallerHooks},
};
use crate::native_stdio_guard::Bounds;
use crate::native_task::Current;
use crate::pre_exec::{
    decode_error, encode_error, frame_footer, os_errno, packet, packet_errno, packet_roundtrip,
    valid_packet_footer,
};
#[cfg(pinned_response)]
use crate::staged::OpenFile;
use crate::stdio_guard::occupied as reserved_stdio;
#[cfg(pinned_response)]
use crate::supervised_command::{Child, ChildState, Effect};
use crate::{
    child_setup, command_setup, fork_mask, native_group, native_invocation, native_pipes,
    supervised_command,
};
#[cfg(pinned_response)]
use std::sync::Arc;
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

pub(super) closed spec fn received(reply: Result<i32,i32>, word: i32) -> Option<i32> {
    if reply is Ok { Some(word) } else { None }
}

spec fn pair_at(table: DescriptorTable, input: i32, output: i32) -> bool {
    &&& input >= 0 && output >= 0 && input != output
    &&& table.contains_key(input as u32)
    &&& table.contains_key(output as u32)
    &&& table[input as u32].description != table[output as u32].description
}

pub(super) closed spec fn added_pair(before: DescriptorTable, after: DescriptorTable,
    r: Result<(i32,i32),i32>) -> bool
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
            &&& after == before.insert(input as u32,after[input as u32])
                .insert(output as u32,after[output as u32])
        },
    }
}

pub(super) closed spec fn paired_slots(before: Slots, after: Slots, read_marked: bool, write_marked: bool, r: Result<(i32,i32),i32>) -> bool {
    match r {
        Err(_) => after == before,
        Ok((input,output)) => {
            let reader = after[input as u32];
            let writer = after[output as u32];
            &&& input >= 0 && output >= 0 && input != output
            &&& !before.contains_key(input as u32) && !before.contains_key(output as u32)
            &&& reader.directory is None && writer.directory is None
            &&& reader.descriptor.close_on_exec == read_marked
            &&& writer.descriptor.close_on_exec == write_marked
            &&& reader.descriptor.description != writer.descriptor.description
            &&& forall|fd:u32| #[trigger] before.contains_key(fd) ==>
                before[fd].descriptor.description != reader.descriptor.description
                && before[fd].descriptor.description != writer.descriptor.description
            &&& after == before.insert(input as u32,reader).insert(output as u32,writer)
        },
    }
}

proof fn project_pair(before: Slots, after: Slots, read_marked: bool, write_marked: bool, r: Result<(i32,i32),i32>)
    requires paired_slots(before,after,read_marked,write_marked,r),
    ensures added_pair(descriptors(before),descriptors(after),r),
{
    if let Ok((input,output)) = r {
        assert(descriptors(after) =~= descriptors(before).insert(input as u32,after[input as u32].descriptor)
            .insert(output as u32,after[output as u32].descriptor));
    }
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


pub(super) closed spec fn fork_masks(target:Target,view:Perspective, reply:Result<i32,i32>, mask:Option<fork_mask::Receipt>) -> bool {
    match (view,mask) {
        (Perspective::Parent(entry),Some(receipt)) => reports_fork(receipt,reply)
            && receipt.entry == entry && receipt.target == target
            && fork_mask::saved(receipt),
        (Perspective::Child,None) => true,
        _ => false,
    }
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

// OwnedFd can sample F_GETFD when Rust enables the ownership check. The
// nonreturning invalid-descriptor check and cancellation have separate scopes.
pub(super) closed spec fn close_observation<I:Observations>(before:&I,after:&I,
    target:Target,fd:i32,raw:i64) -> bool {
    let close = (Call::ForkChannelClose(close_call(target.abi(),fd)->Close_0,fd),native_commit::unit_word(raw));
    let prefix = after.history().drop_last();
    let probe = native_fcntl::call(target.abi(),fd,1,0);
    &&& after.history() == prefix.push(close)
    &&& (prefix == before.history() || {
        let reply = prefix.last().1;
        &&& prefix == before.history().push((Call::StatusFlags(probe.opcode,fd,1),reply))
        &&& after.slots_at(prefix.len() as int) == current_slots(before)
        &&& ((reply matches Reply::Flags(flags) && flags ==
                if current_slots(before)[fd as u32].descriptor.close_on_exec { 1u32 } else { 0u32 })
            || (reply matches Reply::Error(errno) && 0 < errno <= 4095 && errno != 9))
    })
    &&& native_commit::carrying_close(before,after,fd,native_commit::unit_word(raw))
}

pub(super) trait Linux: Bounds + Chronicle + Sized + crate::native_task::Participant {
    type History;
    type EnvGuard;
    spec fn pipe_history(&self) -> Self::History;
    spec fn locked_environment(guard: &Self::EnvGuard) -> InheritedEnvironment;
    spec fn recv_interrupts(&self) -> nat;
    spec fn wait_interrupts(&self) -> nat;

    fn open_target(&self) -> (target: Target) ensures target == self.target();

    fn raw_socketpair(&mut self, opcode:u32, family:i32, flags:i32, protocol:i32, fds:&mut [i32;2]) -> (raw:i64)
        requires family == AF_UNIX, protocol == 0, opcode == socket_opcode(old(self).target()),
            flags == (SOCK_SEQPACKET | SOCK_CLOEXEC) || old(self).target() is Musl && flags == SOCK_SEQPACKET,
        ensures -4095 <= raw <= 0,
            final(self).history() == old(self).history().push((
                Call::SocketPair(old(self).target(),opcode,family,flags,protocol),pair_reply(*final(fds),raw))),
            carries_slots(old(self),final(self)),
            paired_slots(current_slots(old(self)),current_slots(final(self)),flags != SOCK_SEQPACKET,
                flags != SOCK_SEQPACKET,pair_value(pair_reply(*final(fds),raw))),
            final(self).pipe_history() == old(self).pipe_history();

    fn raw_socket_setfd(&mut self, request: native_fcntl::Request) -> (raw:i64)
        requires old(self).target() is Musl, has_slot(current_slots(old(self)),request.fd),
            request == native_fcntl::call(old(self).target().abi(),request.fd,2,1),
        ensures -4095 <= raw <= 0,
            final(self).history() == old(self).history().push((
                Call::SetFlags(request.opcode,request.fd,request.argument),native_commit::unit_word(raw))),
            carries_slots(old(self),final(self)),
            current_slots(final(self)) == marked(current_slots(old(self)),request.fd,raw),
            final(self).pipe_history() == old(self).pipe_history();

    fn env_read_lock(&mut self) -> (guard: Self::EnvGuard)
        ensures final(self).pipe_history() == old(self).pipe_history(),
            framed(old(self),final(self),Event::ReadLock(Self::locked_environment(&guard)));

    fn unlock_environment(&mut self, guard: Self::EnvGuard)
        ensures final(self).pipe_history() == old(self).pipe_history(),
            framed(old(self),final(self),Event::Unlock(Self::locked_environment(&guard)));

    fn always_abort(&mut self)
        ensures final(self).pipe_history() == old(self).pipe_history(),
            framed(old(self),final(self),Event::AlwaysAbort);

    fn forget_environment(&mut self, guard: Self::EnvGuard)
        ensures final(self).pipe_history() == old(self).pipe_history(),
            framed(old(self),final(self),Event::ForgetLock(Self::locked_environment(&guard)));

    // Atfork handlers and other participants preserve all represented slots
    // through the birth sample and return. Linux clones those bindings at birth.
    fn raw_fork(&mut self, view: Ghost<Perspective>, command: Ghost<ForkInput>,
        override_env: Ghost<Option<supervised_command::Env>>, guard: &Self::EnvGuard)
        -> (r: Result<i32,i32>)
        requires old(self).trace().last() == Event::ReadLock(Self::locked_environment(guard)),
        ensures final(self).pipe_history() == old(self).pipe_history(),
            ({
                let entry = final(self).history().last().0->ForkChannel_0;
                let origin = entry->Fork_1;
                let mask = entry->Fork_2;
                &&& framed(old(self),final(self),Event::Fork(r,origin,mask))
                &&& observed_fork(view@,r,match origin { Some(fields) => Some(fields.0), None => None })
                &&& view@ is Parent ==> (origin matches Some(fields) ==> distinct::<Self::Task>(fields.0))
                &&& origin matches Some(fields) ==> (fields.1,fields.5) == command@
                    && fields.2 == descriptors(current_slots(old(self)))
                    && fields.3 == Self::locked_environment(guard) && fields.4 == override_env@
                &&& fork_masks(old(self).target(),view@,r,mask)
            });

    fn raw_release(&mut self,fd: i32) -> (raw: i64)
        requires fd >= 0, current_slots(old(self)).contains_key(fd as u32),
        ensures final(self).pipe_history() == old(self).pipe_history(),
            -4095 <= raw <= 0,
            close_observation(old(self),final(self),old(self).target(),fd,raw);

    fn recv(&mut self,fd: i32, bytes: &mut [u8;8], flags: i32) -> (r: Result<usize,i32>)
        ensures final(self).pipe_history() == old(self).pipe_history(),
            framed(old(self),final(self),Event::Receive(fd,flags,r,payload(r,final(bytes)@))),
            r matches Ok(n) ==> n <= 8,
            r == Err(EINTR) ==> final(self).recv_interrupts() < old(self).recv_interrupts();

    fn waitpid(&mut self,pid: i32,status: &mut i32,flags: i32) -> (r: Result<i32,i32>)
        requires pid > 0, flags == 0,
        ensures final(self).pipe_history() == old(self).pipe_history(),
            framed(old(self),final(self),Event::Wait(pid,flags,r,received(r,*final(status)))),
            r matches Ok(observed) ==> observed == pid,
            r == Err(EINTR) ==> final(self).wait_interrupts() < old(self).wait_interrupts();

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

pub(super) open spec fn socket_opcode(target: Target) -> u32 {
    if target.abi() is Arm { 199 } else { 53 }
}

pub(super) open spec fn pair_value(reply: Reply) -> Result<(i32,i32),i32> {
    match reply { Reply::SocketPair(input,output) => Ok((input,output)), _ => Err(reply->Error_0) }
}

pub(super) open spec fn pair_reply(fds:[i32;2],raw:i64) -> Reply {
    if raw == 0 { Reply::SocketPair(fds@[0],fds@[1]) } else { native_commit::unit_word(raw) }
}

spec fn pair_call(target:Target, flags:i32) -> Call {
    Call::SocketPair(target,socket_opcode(target),AF_UNIX,flags,0)
}

spec fn setfd_call(target:Target, fd:i32) -> Call {
    let call = native_fcntl::call(target.abi(),fd,2,1);
    Call::SetFlags(call.opcode,fd,call.argument)
}

spec fn socket_retry(flags:i32,raw:i64) -> bool {
    -4095 <= raw < 0 && musl_socketpair_fallback(flags,(-(raw as int)) as i32)
}

// All cuts refer to the same actor history. A legacy success may escape
// close-on-exec independently on either end because musl ignores both errors.
pub(super) closed spec fn pair_route<K:Linux>(before:&K, after:&K, r:Result<(i32,i32),i32>) -> bool {
    let cut = before.history().len() as int;
    let primary = after.history()[cut];
    let target = before.target();
    let flags = SOCK_SEQPACKET | SOCK_CLOEXEC;
    &&& native_commit::retains(before,after)
    &&& primary.0 == pair_call(target,flags)
    &&& after.trace() == before.trace().push(Event::SocketPair(AF_UNIX,flags,0,r))
    &&& if event(primary) is None {
        let legacy = after.history()[cut+1];
        &&& target is Musl
        &&& primary.1 matches Reply::Error(e) && musl_socketpair_fallback(flags,e)
        &&& legacy.0 == pair_call(target,SOCK_SEQPACKET) && pair_value(legacy.1) == r
        &&& after.slots_at(cut+1) == current_slots(before)
        &&& paired_slots(current_slots(before),after.slots_at(cut+2),false,false,r)
        &&& match r {
            Ok((input,output)) => {
                let set_input = after.history()[cut+2];
                let set_output = after.history()[cut+3];
                &&& after.history().len() == cut + 4
                &&& set_input.0 == setfd_call(target,input)
                &&& set_output.0 == setfd_call(target,output)
                &&& after.slots_at(cut+3) == marked(after.slots_at(cut+2),input,
                    if set_input.1 is Done { 0i64 } else { -1i64 })
                &&& after.slots_at(cut+4) == marked(after.slots_at(cut+3),output,
                    if set_output.1 is Done { 0i64 } else { -1i64 })
                &&& paired_slots(current_slots(before),current_slots(after),
                    set_input.1 is Done,set_output.1 is Done,r)
            },
            Err(_) => after.history().len() == cut + 2 && current_slots(after) == current_slots(before),
        }
    } else {
        &&& pair_value(primary.1) == r && after.history().len() == cut + 1
        &&& paired_slots(current_slots(before),current_slots(after),true,true,r)
    }
}

proof fn pair_shape<K:Linux>(before:&K, after:&K, r:Result<(i32,i32),i32>)
    requires pair_route(before,after,r),
    ensures added_pair(before.table(),after.table(),r),
        r is Ok ==> after.history().len() + 1 == fork_cut(before,after),
{
    before.descriptor_cut();
    after.descriptor_cut();
    let cut = before.history().len() as int;
    if event(after.history()[cut]) is None && r is Ok {
        project_pair(current_slots(before),current_slots(after),
            after.history()[cut+2].1 is Done,after.history()[cut+3].1 is Done,r);
    } else if event(after.history()[cut]) is Some {
        project_pair(current_slots(before),current_slots(after),true,true,r);
    }
}

proof fn mark_pair(before:Slots, opened:Slots, input:i32, output:i32, read:i64, write:i64)
    requires paired_slots(before,opened,false,false,Ok((input,output))),
    ensures paired_slots(before,marked(marked(opened,input,read),output,write),
        read == 0,write == 0,Ok((input,output))),
{
    let after = marked(marked(opened,input,read),output,write);
    assert(after =~= before.insert(input as u32,after[input as u32])
        .insert(output as u32,after[output as u32]));
}

proof fn legacy_marked<K:Linux>(before:&K, refused:&K, opened:&K, first:&K, after:&K,
    input:i32, output:i32, read:i64, write:i64)
    requires native_commit::retains(before,refused), native_commit::retains(refused,opened),
        native_commit::retains(opened,first), native_commit::retains(first,after),
        current_slots(refused) == current_slots(before),
        paired_slots(current_slots(refused),current_slots(opened),false,false,Ok((input,output))),
        current_slots(first) == marked(current_slots(opened),input,read),
        current_slots(after) == marked(current_slots(first),output,write),
    ensures native_commit::retains(before,after), native_commit::retains(opened,after),
        paired_slots(current_slots(before),current_slots(after),read == 0,write == 0,Ok((input,output))),
{
    native_commit::retain(before,refused,opened);
    native_commit::retain(opened,first,after);
    native_commit::retain(before,opened,after);
    mark_pair(current_slots(before),current_slots(opened),input,output,read,write);
}

fn set_socket_flag<K:Linux>(io:&mut K,target:Target,fd:i32,command:i32,value:i32) -> (raw:i64)
    requires target == old(io).target(), target is Musl,
        has_slot(current_slots(old(io)),fd), command == 2, value == 1,
    ensures -4095 <= raw <= 0, native_commit::retains(old(io),final(io)),
        final(io).history() == old(io).history().push((setfd_call(target,fd),native_commit::unit_word(raw))),
        current_slots(final(io)) == marked(current_slots(old(io)),fd,raw),
        final(io).trace() == old(io).trace(), final(io).pipe_history() == old(io).pipe_history(),
        final(io).target() == target,
{
    let request = native_fcntl::request(target,fd,command,value);
    let result = io.raw_socket_setfd(request);
    proof { project_event(old(io).history(),io.history().last()); }
    result
}

fn pair_attempt<K:Linux>(io:&mut K,target:Target,opcode:u32,family:i32,flags:i32,protocol:i32,fds:&mut [i32;2])
    -> (reply: (i64,Result<(i32,i32),i32>))
    requires target == old(io).target(), opcode == socket_opcode(target),
        family == AF_UNIX, protocol == 0,
        flags == (SOCK_SEQPACKET | SOCK_CLOEXEC) || target is Musl && flags == SOCK_SEQPACKET,
    ensures -4095 <= reply.0 <= 0, reply.1 == pair_value(pair_reply(*final(fds),reply.0)),
        (reply.0 == 0 ==> reply.1 == Ok((final(fds)@[0],final(fds)@[1]))),
        (reply.0 < 0 ==> reply.1 == Err((-(reply.0 as int)) as i32)),
        native_commit::retains(old(io),final(io)),
        final(io).history() == old(io).history().push((pair_call(target,flags),pair_reply(*final(fds),reply.0))),
        final(io).trace() == if target is Musl && socket_retry(flags,reply.0) { old(io).trace() }
            else { old(io).trace().push(Event::SocketPair(family,flags|SOCK_CLOEXEC,protocol,reply.1)) },
        paired_slots(current_slots(old(io)),current_slots(final(io)),flags != SOCK_SEQPACKET,
            flags != SOCK_SEQPACKET,reply.1),
        final(io).target() == target, final(io).pipe_history() == old(io).pipe_history(),
{
    let raw = io.raw_socketpair(opcode,family,flags,protocol,fds);
    let (value,err) = native_fcntl::finish(target,raw);
    let r = if let Some(errno) = err { Err(errno) } else { Ok((fds[0],fds[1])) };
    proof {
        assert(r == pair_value(pair_reply(*fds,raw)));
        project_event(old(io).history(),io.history().last());
    }
    (raw,r)
}

fn pair_raw<K:Linux>(io:&mut K,target:Target,family:i32,flags:i32,protocol:i32) -> (r:Result<(i32,i32),i32>)
    requires target == old(io).target(), family == AF_UNIX, flags == (SOCK_SEQPACKET | SOCK_CLOEXEC), protocol == 0,
    ensures pair_route(old(io),final(io),r),
        final(io).pipe_history() == old(io).pipe_history(),
{
    proof_decl! { let ghost before = *io; }
    let mut fds = [-1i32;2];
    let opcode = if matches!(target.architecture(),native_commit::Abi::Arm) { 199 } else { 53 };
    proof {
        assert((SOCK_SEQPACKET | SOCK_CLOEXEC) & !(SOCK_CLOEXEC | SOCK_NONBLOCK) == SOCK_SEQPACKET) by (bit_vector);
        assert((SOCK_SEQPACKET | SOCK_CLOEXEC) & (SOCK_CLOEXEC | SOCK_NONBLOCK) == SOCK_CLOEXEC) by (bit_vector);
        assert(SOCK_SEQPACKET & (SOCK_CLOEXEC | SOCK_NONBLOCK) == 0) by (bit_vector);
        assert((SOCK_SEQPACKET | SOCK_CLOEXEC) & SOCK_CLOEXEC == SOCK_CLOEXEC) by (bit_vector);
        assert((SOCK_SEQPACKET | SOCK_CLOEXEC) & SOCK_NONBLOCK == 0) by (bit_vector);
        assert((SOCK_SEQPACKET | SOCK_CLOEXEC) | SOCK_CLOEXEC == (SOCK_SEQPACKET | SOCK_CLOEXEC)) by (bit_vector);
    }
    match target {
        Target::Gnu(_) => pinned!("gnu-socketpair"),
        Target::Musl(_) => pinned!("musl-socketpair"),
    }
}

fn allocate_pair<K: Linux>(io: &mut K, family: i32, flags: i32, protocol: i32)
    -> (r: Result<(i32,i32),i32>)
    requires family == AF_UNIX, flags == (SOCK_SEQPACKET | SOCK_CLOEXEC), protocol == 0,
    ensures final(io).pipe_history() == old(io).pipe_history(),
        final(io).trace() == old(io).trace().push(Event::SocketPair(family,flags,protocol,r)),
        native_commit::retains(old(io),final(io)),
        added_pair(old(io).table(),final(io).table(),r), pair_route(old(io),final(io),r),
        r is Ok ==> final(io).history().len() + 1 == fork_cut(old(io),final(io)),
        (r is Err ==> current_slots(final(io)) == current_slots(old(io))),
{
    let target = io.open_target();
    let result = pair_raw(io,target,family,flags,protocol);
    proof { pair_shape(old(io),io,result); }
    result
}

fn release<K: Linux>(io: &mut K, fd: i32)
    requires fd >= 0, old(io).table().contains_key(fd as u32),
    ensures final(io).pipe_history() == old(io).pipe_history(),
        final(io).trace() == old(io).trace().push(Event::Close(fd)),
        native_commit::retains(old(io),final(io)),
        current_slots(final(io)) == current_slots(old(io)).remove(fd as u32),
        final(io).table() == old(io).table().remove(fd as u32),
{
    proof { old(io).descriptor_cut(); }
    let raw = io.raw_release(fd);
    proof {
        let prefix = io.history().drop_last();
        if prefix != old(io).history() {
            project_event(old(io).history(),prefix.last());
            assert(prefix.last().0 is StatusFlags);
        }
        project_event(prefix,io.history().last());
        assert(io.history().take(old(io).history().len() as int) =~= old(io).history());
        io.descriptor_cut();
        assert(io.table() =~= old(io).table().remove(fd as u32));
    }
}

fn lock_environment<K:Linux>(io: &mut K) -> (guard:K::EnvGuard)
    ensures final(io).pipe_history() == old(io).pipe_history(),
        final(io).trace() == old(io).trace().push(Event::ReadLock(K::locked_environment(&guard))),
        final(io).history().len() == old(io).history().len() + 1,
        final(io).table() == old(io).table(), native_commit::retains(old(io),final(io)),
        unchanged_slots(old(io),final(io)),
{
    let guard = io.env_read_lock();
    proof { preserved(old(io),io,Event::ReadLock(K::locked_environment(&guard))); }
    guard
}

fn unlock<K:Linux>(io: &mut K, guard:K::EnvGuard)
    ensures final(io).pipe_history() == old(io).pipe_history(),
        final(io).trace() == old(io).trace().push(Event::Unlock(K::locked_environment(&guard))),
        final(io).table() == old(io).table(), native_commit::retains(old(io),final(io)),
        unchanged_slots(old(io),final(io)),
{
    let ghost environment = K::locked_environment(&guard);
    io.unlock_environment(guard);
    proof { preserved(old(io),io,Event::Unlock(environment)); }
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
    requires fam == AF_UNIX, ty == SOCK_SEQPACKET,
    ensures final(io).pipe_history() == old(io).pipe_history(),
        final(io).trace() == old(io).trace().push(
        Event::SocketPair(fam,ty|SOCK_CLOEXEC,0,r)),
        added_pair(old(io).table(),final(io).table(),r),
        pair_route(old(io),final(io),r),
        native_commit::retains(old(io),final(io)),
        r is Ok ==> final(io).history().len() + 1 == fork_cut(old(io),final(io)),
        r is Err ==> current_slots(final(io)) == current_slots(old(io)),
{
    pinned!("socketpair")
}

fn allocate<K: Linux>(io: &mut K) -> (r: Result<(i32,i32),i32>)
    ensures final(io).pipe_history() == old(io).pipe_history(),
        final(io).trace() == old(io).trace().push(
        Event::SocketPair(AF_UNIX,SOCK_SEQPACKET|SOCK_CLOEXEC,0,r)),
        added_pair(old(io).table(),final(io).table(),r),
        pair_route(old(io),final(io),r),
        native_commit::retains(old(io),final(io)),
        r is Ok ==> final(io).history().len() + 1 == fork_cut(old(io),final(io)),
        r is Err ==> current_slots(final(io)) == current_slots(old(io)),
        r matches Ok((input,output)) ==> pair_at(final(io).table(),input,output),
{
    pinned!("allocate")
}

fn fork<K: Linux>(io: &mut K, view: Ghost<Perspective>, command: Ghost<ForkInput>,
    override_env: Ghost<Option<supervised_command::Env>>, guard: &K::EnvGuard)
    -> (r: Result<i32,i32>)
    requires old(io).trace().last() == Event::ReadLock(K::locked_environment(guard)),
    ensures final(io).pipe_history() == old(io).pipe_history(),
        ({
            let origin = final(io).trace().last()->Fork_1;
            let mask = final(io).trace().last()->Fork_2;
            &&& final(io).trace() == old(io).trace().push(Event::Fork(r,origin,mask))
            &&& final(io).history() == old(io).history().push((Call::ForkChannel(Event::Fork(r,origin,mask)),Reply::Done))
            &&& observed_fork(view@,r,match origin { Some(fields) => Some(fields.0), None => None })
            &&& view@ is Parent ==> (origin matches Some(fields) ==> distinct::<K::Task>(fields.0))
            &&& origin matches Some(fields) ==> (fields.1,fields.5) == command@
                && fields.2 == descriptors(current_slots(old(io)))
                && fields.3 == K::locked_environment(guard) && fields.4 == override_env@
            &&& fork_masks(old(io).target(),view@,r,mask)
        }),
        final(io).table() == old(io).table(), unchanged_slots(old(io),final(io)),
        native_commit::retains(old(io),final(io)),
{
    let result = pinned!("fork");
    proof {
        old(io).descriptor_cut();
        let event = io.history().last().0->ForkChannel_0;
        preserved(old(io),io,Event::Fork(result,event->Fork_1,event->Fork_2));
    }
    result
}

fn read<K: Linux>(io: &mut K, input: i32, bytes: &mut [u8;8]) -> (r: Result<usize,i32>)
    ensures final(io).pipe_history() == old(io).pipe_history(),
        final(io).table() == old(io).table(), unchanged_slots(old(io),final(io)),
        native_commit::retains(old(io),final(io)),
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
        final(io).table() == old(io).table(), unchanged_slots(old(io),final(io)),
        native_commit::retains(old(io),final(io)),
        completed(final(io).trace(),old(io).trace(),Event::Wait(pid,flags,Err(EINTR),None),
            Event::Wait(pid,flags,r,received(r,*final(status)))),
        r matches Ok(observed) ==> observed == pid,
{
    let ghost start = io.trace();
    pinned!("wait-retry")
}

spec fn wait_returned(trace: Seq<Event>,start: Seq<Event>,pid: i32,reply: Result<i32,i32>) -> bool {
    let (r,status) = match reply { Ok(word) => (Ok(pid),Some(word)), Err(e) => (Err(e),None) };
    completed(trace,start,Event::Wait(pid,0,Err(EINTR),None),Event::Wait(pid,0,r,status))
}

fn reap<K: Linux>(io: &mut K,pid: i32) -> (r: Result<i32,i32>)
    requires pid > 0,
    ensures final(io).pipe_history() == old(io).pipe_history(),
        final(io).table() == old(io).table(), wait_returned(final(io).trace(),old(io).trace(),pid,r),
        unchanged_slots(old(io),final(io)), native_commit::retains(old(io),final(io)),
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
        final(io).table() == old(io).table(), unchanged_slots(old(io),final(io)),
        native_commit::retains(old(io),final(io)),
        if needs_wait(read,bytes@) {
            exists|w: Result<i32,i32>| #[trigger] wait_returned(final(io).trace(),old(io).trace(),pid,w)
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
        final(io).table() == old(io).table(), unchanged_slots(old(io),final(io)),
        native_commit::retains(old(io),final(io)),
        final(io).trace().len() == old(io).trace().len() + 1,
        old(io).trace().is_prefix_of(final(io).trace()),
        final(io).trace().last() matches Event::Send(fd, bytes, reply)
            && fd == output && (reply is Ok ==> reply == Ok(8)) && packet(bytes,os_errno(raw))
            && end == if reply == Ok(8usize) { ChildEnd::Exit(1) } else { ChildEnd::Abort },
{
    let bytes = encode_error(raw);
    pinned!("send")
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

#[cfg(pinned_response)]
enum Stop<C> {
    Setup,
    Pipe,
    Hook(C,Seq<Effect>),
    Supervisor(C,Seq<Effect>),
    Lookup(C,Seq<Effect>,C),
}

// The same initial state, setup effects and first SIGPIPE request matter
// whether ownership transfers or a later operation reports a failure.
#[cfg(pinned_response)]
struct ChildTransfer<C,G> {
    entry: Ghost<(C,G)>,
    configured: Ghost<(C,G)>,
    reset: Ghost<Option<C>>,
    result: Result<Ghost<(C,native_pipes::Command,Seq<Effect>)>,(Failure,Ghost<Stop<C>>)>,
}

#[cfg(pinned_response)]
impl<C,G> ChildTransfer<C,G> {
    spec fn failure(&self) -> Option<Failure> {
        match self.result { Err((stop,_)) => Some(stop), Ok(_) => None }
    }
}

#[cfg(pinned_response)]
spec fn callbacks<C:CallerHooks>(before:&C, child:&C, fork:native_pipes::ForkFields,
    log:Seq<Effect>, result:Result<(),i32>) -> bool {
    &&& 0 < fork.1.len() <= usize::MAX
    &&& supervised_command::hook_run(log,(fork.1.len()-1) as usize,result)
    &&& native_parent::restore_history(fork.1,log,child.image())
    &&& before.image() == if log.len() == 0 { child.image() } else { log[0]->Hook_3.0 }
    &&& child.image().0 == child.table() && child.pid() == before.pid()
    &&& native_parent::no_callers(fork.1) ==> child.directory() == before.directory() && child.environ() == before.environ()
}

#[cfg(pinned_response)]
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
#[cfg(pinned_response)]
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
    include!(concat!(env!("RUST_EXEC_TAIL"), "/supervised-fork-command.rs"))
}

#[cfg(pinned_response)]
spec fn hook_input<C:Child>(child:&C, hooks:Seq<Effect>) -> DescriptorTable {
    if hooks.len() == 0 { child.table() } else { hooks[0]->Hook_3.0.0 }
}

#[cfg(pinned_response)]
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
#[cfg(pinned_response)]
spec fn builtins(captures:Seq<Capture>, fd:u32) -> bool {
    forall|i:int| 0 <= i < captures.len()-1 ==> match #[trigger] captures[i] {
        Capture::Restore(_) => i == 0,
        Capture::Lease(files) => !crate::inheritance::captured(files,fd),
        _ => false,
    }
}

#[cfg(pinned_response)]
spec fn caller_pipe(captures:Seq<Capture>) -> usize {
    if captures.len() > 1 && (captures[0] matches Capture::Restore(state) && state.sigpipe_ignored) {
        native_invocation::libc::SIG_IGN
    } else { native_invocation::libc::SIG_DFL }
}

#[cfg(pinned_response)]
spec fn caller_closed(captures:Seq<Capture>, fd:u32) -> bool {
    captures.len() > 1 && (captures[0] matches Capture::Restore(state) && state.closed_stdio@[fd as int])
}

#[cfg(pinned_response)]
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

#[cfg(pinned_response)]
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

#[cfg(pinned_response)]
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

#[cfg(pinned_response)]
spec fn installed_writer<C:Child>(child:&C, fd:i32, inherited:DescriptorTable) -> bool {
    let writer = inherited[fd as u32];
    crate::exec_runtime::installed_fd(supervised_command::installed_image(child).3,fd as u32)
        == if writer.close_on_exec { None } else { Some(writer.description) }
}

#[cfg(pinned_response)]
spec fn installed_from_command<C:Child>(child: &C,fork: native_pipes::ForkFields) -> bool {
    &&& supervised_command::successful_replacement(child,fork.2.1)
    &&& child.trace().last()->Exec_0 == fork.2.0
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

fn parent_close<K: Linux>(io: &mut K, output: i32)
    requires output >= 0, old(io).table().contains_key(output as u32),
    ensures final(io).pipe_history() == old(io).pipe_history(),
        final(io).trace() == old(io).trace().push(Event::Close(output)),
        final(io).table() == old(io).table().remove(output as u32),
        native_commit::retains(old(io),final(io)),
        current_slots(final(io)) == current_slots(old(io)).remove(output as u32),
{
    pinned!("parent-close");
}

fn child_close<K: Linux>(io: &mut K, input: i32)
    requires input >= 0, old(io).table().contains_key(input as u32),
    ensures final(io).pipe_history() == old(io).pipe_history(),
        final(io).trace() == old(io).trace().push(Event::Close(input)),
        final(io).table() == old(io).table().remove(input as u32),
        native_commit::retains(old(io),final(io)),
        current_slots(final(io)) == current_slots(old(io)).remove(input as u32),
{
    pinned!("child-close");
}

fn parent_channel<K: Linux>(io: &mut K,input: i32,output: i32,pid: i32)
    -> (result: Outcome)
    requires pair_at(old(io).table(),input,output), pid > 0,
    ensures final(io).pipe_history() == old(io).pipe_history(),
        report(old(io).trace(),final(io).trace(),input,output,pid,result),
        native_commit::retains(old(io),final(io)),
        current_slots(final(io)) == if result is Panic { current_slots(old(io)).remove(output as u32) }
            else { current_slots(old(io)).remove(output as u32).remove(input as u32) },
        result is Admit ==> result == Outcome::Admit(pid),
        final(io).table() == if result is Panic { old(io).table().remove(output as u32) }
            else { old(io).table().remove(output as u32).remove(input as u32) },
{
    let ghost start = io.trace();
    parent_close(io,output);
    let ghost closed = *io;
    let mut bytes = pinned!("receive-buffer");
    let read = read(io,input,&mut bytes);
    let ghost read_at = *io;
    let ghost after_read = io.trace();
    let result = resolve(io,pid,read,&bytes);
    let ghost resolved_at = *io;
    let ghost after_resolve = io.trace();
    proof {
        native_commit::retain(old(io),&closed,&read_at);
        native_commit::retain(old(io),&read_at,io);
        assert(resolved(after_read,after_resolve,pid,read,bytes@,result));
        if result is Admit {
            assert(result == Outcome::Admit(pid));
        }
    }
    // The ordinary return drops input. Exceptional unwinding and abort have
    // separate runtime contracts and the observable prefix ends at panic.
    if let Outcome::Panic(_) = result {
    } else {
        release(io,input);
    }
    proof {
        native_commit::retain(old(io),&resolved_at,io);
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
        native_commit::retains(old(io),final(io)),
        current_slots(final(io)) == current_slots(old(io)).remove(output as u32).remove(input as u32),
{
    release(io,output);
    let ghost closed = *io;
    release(io,input);
    proof { native_commit::retain(old(io),&closed,io); }
}

proof fn unpair(before: DescriptorTable, after: DescriptorTable, input: i32,output: i32)
    requires added_pair(before,after,Ok((input,output))),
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

fn in_child(pid: i32) -> (r: bool)
    ensures r == (pid == 0),
{
    pinned!("child-branch")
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

#[cfg(pinned_response)]
spec fn exit_observed(a:crate::supervision::Admission, done:crate::launch::Finished<crate::native_wait::Error>,
    report:crate::launch::Report<crate::native_wait::Error>, word:crate::child::WaitStatus) -> bool {
    &&& (report.outcome == crate::launch::CommandResult::Exited(word) <==>
        a.pipes() == (false,false) && crate::primary::no_fault(a.first,done.chronology))
    &&& forall|w| #[trigger] crate::primary::reports(report.outcome,w) ==> w == word
    &&& report.result() != Ok(crate::child::Outcome::Exited(crate::child::WaitStatus(0)))
}

#[cfg(pinned_response)]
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
#[cfg(pinned_response)]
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

proof fn retain_birth<I:Linux>(before:&I,locked:&I,forked:&I,after:&I,reply:Result<i32,i32>,origin:ForkOrigin,mask:Option<fork_mask::Receipt>)
    requires before.history().len() < locked.history().len(),
        locked.history().len() == fork_cut(before,locked),
        native_commit::retains(before,locked),
        forked.history() == locked.history().push((Call::ForkChannel(Event::Fork(reply,Some(origin),mask)),Reply::Done)),
        origin.2 == descriptors(current_slots(locked)),
        native_commit::retains(locked,forked), native_commit::retains(forked,after),
    ensures origin.2 == descriptors(after.slots_at(fork_cut(before,after))),
        after.history()[fork_cut(before,after)].0 == Call::ForkChannel(Event::Fork(reply,Some(origin),mask)),
{
    native_commit::retain(locked,forked,after);
    assert(after.history()[before.history().len() as int] == locked.history()[before.history().len() as int]);
    assert(after.history()[fork_cut(before,after)] == forked.history()[fork_cut(before,after)]);
}

#[verifier::rlimit(20)]
pub(super) fn ordinary_fork<K: Linux>(
    io: &mut K, view: Ghost<Perspective>, issued: &mut Tracked<Option<ParentFork>>, command: Ghost<ForkInput>, env: Ghost<Option<supervised_command::Env>>,
) -> (side: LaunchSide)
    requires reserved_stdio(old(io).table(),3),
    ensures
        final(io).pipe_history() == old(io).pipe_history(),
        launch_trace(old(io).trace(),final(io).trace(),side),
        native_commit::retains(old(io),final(io)),
        side matches LaunchSide::Parent(result) && !(result is Panic) ==>
            current_slots(final(io)) == current_slots(old(io)),
        view@ is Parent ==> side is Parent,
        view@ matches Perspective::Parent(entry) ==> match final(issued)@ {
            Some(token) => token.belongs::<K::Task>(entry)
                && channel_mask(old(io).trace(),final(io).trace()) == Some(token.mask())
                && channel_birth(old(io).trace(),final(io).trace()) == token.newborn(),
            None => channel_mask(old(io).trace(),final(io).trace()) is None
                && channel_birth(old(io).trace(),final(io).trace()) is None,
        },
        channel_origin(old(io).trace(),final(io).trace()) matches Some(origin) ==> {
            &&& (origin.1,origin.5) == command@ && origin.4 == env@ && retains(old(io).table(),origin.2)
            &&& origin.2 == descriptors(final(io).slots_at(fork_cut(old(io),final(io))))
            &&& final(io).history()[fork_cut(old(io),final(io))].0 matches Call::ForkChannel(Event::Fork(_,Some(at_birth),_))
                && at_birth == origin
        },
        view@ is Child && side is Parent ==> (side matches LaunchSide::Parent(Outcome::Error(_))
            && channel_endpoints(old(io).trace(),final(io).trace()) is None),
        side matches LaunchSide::Parent(Outcome::Admit(pid)) ==>
            channel_origin(old(io).trace(),final(io).trace()) matches Some(origin)
                && pid > 0 && origin.0.1 == pid
                && (channel_mask(old(io).trace(),final(io).trace()) matches Some(mask) && reports_fork(mask,Ok(pid))),
        side matches LaunchSide::Parent(result) && !(result is Panic) ==>
            final(io).table() == old(io).table(),
        side matches LaunchSide::Child { output } ==>
            output >= 3 && final(io).table().contains_key(output as u32)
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
    *issued = Tracked(None);
    let ghost before = io.table();
    let ghost start = io.trace();
    let (input,output) = match allocate(io) {
        Ok(pair) => pair,
        Err(e) => return LaunchSide::Parent(Outcome::Error(e)),
    };
    let ghost allocated = *io;
    let ghost paired = io.table();
    proof {
        if input < 3 { assert(before.contains_key(input as u32)); }
        if output < 3 { assert(before.contains_key(output as u32)); }
        assert(input >= 3 && output >= 3);
    }
    let guard = pinned!("environment-lock");
    let ghost locked = *io;
    let reply = fork(io,view,command,env,&guard);
    let ghost forked = *io;
    proof {
        if view@ is Parent {
            let event = io.trace().last();
            <K::Task as crate::native_task::Execution>::live();
            *issued = Tracked(Some(ParentFork {
                thread:(io.caller(),io.caller_tid()), receipt:event->Fork_2->Some_0,
                birth:match event->Fork_1 { Some(origin) => Some(origin.0), None => None },
            }));
        }
    }
    proof {
        native_commit::retain(old(io),&allocated,&locked);
        assert(locked.history()[old(io).history().len() as int]
            == allocated.history()[old(io).history().len() as int]);
        native_commit::retain(old(io),&locked,io);
    }
    let pid = match reply {
        Ok(pid) => pid,
        Err(e) => {
            // A failing `?` drops the later-declared environment guard first.
            unlock(io,guard);
            let ghost unlocked = *io;
            drop_pair(io,input,output);
            proof {
                native_commit::retain(old(io),&forked,&unlocked);
                native_commit::retain(old(io),&unlocked,io);
                unpair(before,paired,input,output);
                assert(current_slots(io) =~= current_slots(old(io)));
            }
            return LaunchSide::Parent(Outcome::Error(e));
        }
    };
    proof { locked.descriptor_cut(); assert(retains(before,paired)); }
    if in_child(pid) {
        let ghost just_forked = io.trace();
        pinned!("child-isolate");
        let ghost isolated = *io;
        child_close(io,input);
        proof {
            native_commit::retain(old(io),&isolated,io);
            native_commit::retain(&forked,&isolated,io);
            retain_birth(old(io),&locked,&forked,io,reply,just_forked.last()->Fork_1->Some_0,just_forked.last()->Fork_2);
            assert(io.table() =~= before.insert(output as u32,paired[output as u32]));
            assert(io.table().remove(output as u32) =~= before);
            assert(channel_origin(start,io.trace()) == just_forked.last()->Fork_1);
        }
        LaunchSide::Child { output }
    } else {
        let ghost just_forked = io.trace();
        pinned!("environment-unlock");
        let ghost unlocked = io.trace();
        let ghost unlock_at = *io;
        let parent = parent_channel(io,input,output,pid);
        proof {
            native_commit::retain(old(io),&forked,&unlock_at);
            native_commit::retain(old(io),&unlock_at,io);
            native_commit::retain(&forked,&unlock_at,io);
            retain_birth(old(io),&locked,&forked,io,reply,just_forked.last()->Fork_1->Some_0,just_forked.last()->Fork_2);
            if !(parent is Panic) {
                assert(current_slots(io) =~= current_slots(old(io)));
            }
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
#[cfg(pinned_response)]
spec fn installed_stream(origin:ForkOrigin, fd:u32, installed:Option<int>) -> bool {
    if caller_closed(origin.1.1,fd) { installed is None }
    else { native_pipes::assigned(origin.5.sources(),fd,origin.2,origin.2,installed) }
}

#[cfg(pinned_response)]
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

#[cfg(pinned_response)]
pub(crate) open spec fn shell_fallback<C:CallerHooks>(child:&C) -> bool {
    child.trace().last() matches Effect::Exec(_,_,lookup,Ok(_)) && lookup.calls.last().origin is Shell
}

#[cfg(pinned_response)]
pub(crate) open spec fn installed_owner<F:OpenFile,C:Child>(owner:Arc<F>,child:&C) -> bool {
    &&& crate::inheritance::marked(owner,child.table(),false)
    &&& crate::exec_runtime::installed_fd(supervised_command::installed_image(child).3,owner.slot())
        == Some(owner.description())
}

// Later lease hooks cannot undo a successful pass. A caller hook needs
// the per-slot condition on its own event in native_parent::preserved_later.
#[cfg(pinned_response)]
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

#[cfg(pinned_response)]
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
#[cfg(pinned_response)]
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

#[cfg(pinned_response)]
enum ChildSide<C,G> { NoChild(i32), Terminal(i32,Ghost<Seq<Event>>,ChildTransfer<C,G>) }

#[cfg(pinned_response)]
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
    let choice = ordinary_fork(io,Ghost(Perspective::Child),&mut issued,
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
