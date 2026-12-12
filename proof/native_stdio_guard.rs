//! Refine the stdio reservation scope to native descriptor effects.

use super::inheritance::{Descriptor, DescriptorTable, Table};
use super::native_commit::{
    self, Abi, Call, Observations, OpenRequest, Reply, arm, carrying_close, current_slots, fd_word,
    musl_return, open_request, opening, owned_fd, retains, unchanged_history, unchanged_slots,
    unit_word, x86,
};
use super::native_direct_output::close_call;
use super::native_directory::{descriptors, has_slot, project_close};
use super::native_dirstream::EINTR;
use super::native_fcntl as fcntl;
use super::native_invocation::libc;
use super::native_pipes::{ChildPipes, FileDesc, Process};
use super::stdio_guard::occupied;
use crate::child::WaitError;
use crate::launch_channel::{self, Event};
use crate::native_task::Current;
use vstd::iset::ISet;
use vstd::prelude::*;

macro_rules! close_source {
    ($name:literal) => {
        include!(concat!(env!("NATIVE_DIRSTREAM"), "/", $name))
    };
}

pub(super) const EBADF: i32 = 9;
pub(super) const PATH_FLAG: u32 = 0o10000000;
pub(super) const CLOEXEC_FLAG: u32 = 0o2000000;
// Used solely if a syscall violates exclusive lowest-slot allocation.
pub(super) const CONFLICT: i32 = -1;

verus! {

pub(super) struct Holder {
    slot: u32,
    descriptor: Ghost<Descriptor>,
}

impl Holder {
    #[verifier::type_invariant]
    spec fn standard_slot(&self) -> bool { self.slot < 3 }

    pub(super) closed spec fn identity(&self) -> (u32,Descriptor) { (self.slot,self.descriptor@) }

    fn as_raw_fd(&self) -> (n: i32)
        ensures n == self.slot,
    {
        proof { use_type_invariant(self); }
        self.slot as i32
    }
}

// The error type, not the syscall actor, determines the meaning of an errno.
pub(super) trait LaunchError: WaitError {
    spec fn embedded_nul() -> Self;
    spec fn os_errno(self) -> Option<i32>;
    fn from_errno(errno:i32) -> (r:Self)
        ensures r == Self::os(errno), r.os_errno() == Some(errno);
    fn invalid_command() -> (r:Self)
        ensures r == Self::embedded_nul(), r.os_errno() is None;
}

impl LaunchError for crate::native_wait::Error {
    open spec fn embedded_nul() -> Self { Self::EmbeddedNul }
    open spec fn os_errno(self) -> Option<i32> {
        match self { Self::Os(n) => Some(n), _ => None }
    }
    fn from_errno(errno:i32) -> Self { Self::Os(errno) }
    fn invalid_command() -> Self { Self::EmbeddedNul }
}

// Strip only cleanup and the zero-minimum duplicate probe. A libc
// fallback that actually supplies the answer remains decisive.
pub(super) open spec fn decision(h:Seq<(Call,Reply)>, checked:bool) -> (r:(int,Call,Reply))
    decreases h.len(),
{
    let i = (h.len()-1) as int;
    let (call,reply) = h.last();
    if i >= 0 && call is Close {
        decision(h.take(if checked && i > 0 && h[i-1].0 is StatusFlags { i-1 } else { i }),checked)
    } else if i >= 0 && (call matches Call::Duplicate(_,_,_,0)) {
        decision(h.take(i),checked)
    } else { (i,call,reply) }
}

pub(super) open spec fn descriptor_failure<K:Linux>(from:nat, after:&K, error:K::Error) -> bool {
    let (at,call,reply) = decision(after.history(),after.checks_ub());
    &&& from <= at
    &&& error.os_errno() matches Some(n) && reply == Reply::Error(n) && match call {
        Call::StatusFlags(_,fd,1) => 0 <= fd < 3 && n != EBADF,
        Call::Open(_,_,path,_,_) => path == b"/"@ || path == b"/dev/null"@,
        Call::Pipe(_) | Call::Pipe2(_,_) | Call::Duplicate(_,_,_,3) => true,
        _ => false,
    }
}

pub(super) open spec fn reservation_failed<K:Linux>(io:&K,slot:u32) -> bool {
    let call = decision(io.history(),io.checks_ub()).1;
    call == status_flags(io.target(),slot as i32) || call == reservation_call(io.target().abi())
}

pub(super) open spec fn reserved<K:Linux>(from:nat, io:&K, slot:u32) -> bool {
    let (at,call,reply) = decision(io.history(),io.checks_ub());
    from <= at && match call {
        Call::StatusFlags(_,fd,1) => fd == slot && reply is Flags,
        Call::Open(_,_,path,_,_) => path == b"/"@ && reply == Reply::Opened(slot as i32),
        _ => false,
    }
}

pub(super) open spec fn early<K:Linux>(from:nat, after:&K, error:K::Error, nul:bool) -> bool {
    descriptor_failure(from,after,error) ||
        (nul && reserved(from,after,2) && error.os_errno() is None && error == K::Error::embedded_nul())
}

pub(super) open spec fn setup_error<K:Linux>(before:&K, after:&K, error:K::Error, nul:bool) -> bool {
    same_launches(before,after) ==> early(before.history().len(),after,error,nul)
}

// These cuts are the actual parent observations bracketing ordinary_fork.
pub(super) struct Channel {
    pub(super) begin: Seq<Event>,
    pub(super) end: Seq<Event>,
}

impl Channel {
    pub(super) open spec fn mask(self) -> Option<crate::fork_mask::Receipt> {
        launch_channel::channel_mask(self.begin,self.end)
    }

    pub(super) open spec fn origin(self) -> Option<launch_channel::ForkOrigin> {
        launch_channel::channel_origin(self.begin,self.end)
    }

    pub(super) open spec fn admits(self,child:launch_channel::Birth) -> bool {
        &&& self.origin() matches Some(origin) && origin.0 == child
        &&& launch_channel::launch_trace(self.begin,self.end,
            launch_channel::LaunchSide::Parent(launch_channel::Outcome::Admit(child.1)))
    }

    pub(super) open spec fn reports<E:LaunchError>(self,error:E) -> bool {
        error.os_errno() matches Some(n) && launch_channel::launch_trace(self.begin,self.end,
            launch_channel::LaunchSide::Parent(launch_channel::Outcome::Error(n)))
    }
}

pub(super) struct PipeHistory<E> {
    pub(super) allocated: Seq<int>,
    pub(super) closed_input: Seq<FileDesc>,
    // An error can precede fork (no mask operations), be the fork error,
    // or arrive over the private channel after a successful fork.
    pub(super) launches: Seq<(ChildPipes,Result<Process,(E,Channel)>)>,
}

pub(super) open spec fn same_launches<K:Linux>(before:&K,after:&K) -> bool {
    before.pipe_history().launches == after.pipe_history().launches
}

// A child may have sent a setup error before the parent obtained a handle.
pub(super) open spec fn last_channel<K:Linux>(actor:&K) -> Channel {
    match actor.pipe_history().launches.last().1 {
        Ok(child) => child.channel(),
        Err((_,channel)) => channel,
    }
}

pub(super) open spec fn last_origin<K:Linux>(actor:&K) -> Option<launch_channel::ForkOrigin> {
    if actor.pipe_history().launches.len() == 0 { None } else { last_channel(actor).origin() }
}

pub(super) open spec fn routed<K:Linux>(before:&K,after:&K,result:Option<Result<(int,i32),K::Error>>) -> bool {
    let log = after.pipe_history().launches;
    if same_launches(before,after) { !(result matches Some(Ok(_))) } else {
        &&& log == before.pipe_history().launches.push(log.last())
        &&& match log.last().1 {
            Ok(child) => result == Some(Ok(child.key())) && child.channel().admits(child.key()),
            Err((e,channel)) => result == Some(Err(e)) && channel.reports(e),
        }
    }
}

pub(super) open spec fn born<K:Linux>(before:&K,after:&K) -> bool {
    !same_launches(before,after) && last_origin(after) is Some
}

// Before fork, no mask scope has run. After fork, even an error can
// leave the caller with the mask returned by libc's last restore attempt.
pub(super) open spec fn handoff<K:Linux>(before:&K,after:&K,result:Result<(int,i32),K::Error>,
    entry:ISet<i32>, returned:ISet<i32>) -> bool
{
    &&& routed(before,after,Some(result))
    &&& match if same_launches(before,after) { None } else { last_channel(after).mask() } {
        None => returned == entry,
        Some(m) => crate::fork_mask::captured(m) && crate::fork_mask::saved(m)
            && m.entry.members() == entry && m.returned.members() == returned,
    }
}

pub(super) open spec fn first_hole(table: DescriptorTable, slot: u32) -> bool {
    slot < 3 && occupied(table,slot) && !table.contains_key(slot)
}

pub(super) open spec fn reservation_call(abi: Abi) -> Call {
    match abi {
        Abi::Arm => Call::Open(56,Some(-100i32),b"/"@,0o12400000,0),
        Abi::X86 => Call::Open(2,None,b"/"@,0o12100000,0),
    }
}

pub(super) trait Bounds: Table + Observations {
    proof fn descriptor_cut(&self)
        ensures self.table() == descriptors(current_slots(self));
}

pub(super) open spec fn gets_flags(target: fcntl::Target, request: fcntl::Request) -> bool {
    &&& request.fd >= 0
    &&& request.command == libc::F_GETFD
    &&& request.opcode == fcntl::call(target.abi(),request.fd,libc::F_GETFD,0).opcode
}

pub(super) trait Linux: Sized + Bounds + crate::launch_channel::Linux<History=PipeHistory<Self::Error>> {
    type Error: LaunchError;
    fn error_number(&self, error: &Self::Error) -> (r: i32)
        requires error.os_errno() is Some,
        ensures error.os_errno() == Some(r);
    spec fn error(&self) -> i32;

    spec fn checks_ub(&self) -> bool;
    fn library_ub_checks(&self) -> (enabled: bool) ensures enabled == self.checks_ub();
    fn errno_word(&self) -> (errno: i32) ensures errno == self.error();
    // The library's two-argument variadic call leaves these ABI bits unspecified.
    // Linux F_GETFD ignores this argument.
    fn unused_fcntl_word(&self) -> u64;

    fn raw_getfd(&mut self, request: fcntl::Request) -> (raw: i64)
        requires gets_flags(old(self).target(),request),
        ensures fcntl::effect(old(self).table(),old(self).table(),request.fd,request.command,raw),
            final(self).history() == old(self).history().push((
                Call::StatusFlags(request.opcode,request.fd,request.command as u32),
                if raw < 0 { unit_word(raw) } else { Reply::Flags(raw as u32) },
            )),
            unchanged_slots(old(self),final(self)),
            final(self).pipe_history() == old(self).pipe_history(),
            final(self).error() == old(self).error(),
            final(self).checks_ub() == old(self).checks_ub();

    fn write_fcntl_error(&mut self, errno: i32)
        ensures final(self).error() == errno, unchanged_history(old(self),final(self)),
            final(self).pipe_history() == old(self).pipe_history(),
            final(self).checks_ub() == old(self).checks_ub();

    fn last_error(&self) -> (r: Self::Error)
        ensures r.os_errno() == Some(self.error());

    fn conflict(&self, message: i32) -> (r: Self::Error)
        requires message == CONFLICT;

    fn open_placeholder(&mut self, request: OpenRequest<'_>) -> (raw: i64)
        requires request.call() == reservation_call(old(self).target().abi()),
            exists|slot: u32| #[trigger] first_hole(old(self).table(),slot),
        ensures -4095 <= raw <= i32::MAX,
            final(self).pipe_history() == old(self).pipe_history(),
            final(self).history() == old(self).history().push((request.call(),fd_word(raw))),
            opening(old(self),final(self),request.call(),fd_word(raw)),
            raw >= 0 ==> first_hole(old(self).table(),raw as u32)
                && current_slots(final(self))[raw as u32].directory is Some;

    fn kernel_close(&mut self, opcode:u32, fd:i32) -> (raw:i64)
        ensures -4095 <= raw <= 0,
            final(self).history() == old(self).history().push((Call::Close(opcode,fd),unit_word(raw))),
            carrying_close(old(self),final(self),fd,unit_word(raw)),
            final(self).pipe_history() == old(self).pipe_history(),
            final(self).checks_ub() == old(self).checks_ub();

}

pub(super) open spec fn status_flags(target: fcntl::Target, fd: i32) -> Call {
    Call::StatusFlags(fcntl::call(target.abi(),fd,1,0).opcode,fd,1)
}

spec fn sampled_flags<K: Linux>(before:&K, after:&K, fd:i32) -> bool {
    &&& retains(before,after)
    &&& current_slots(after) == current_slots(before)
    &&& after.checks_ub() == before.checks_ub()
    &&& after.history() == before.history().push((
        status_flags(before.target(),fd),after.history().last().1))
}

spec fn observed_flags<K: Linux>(before:&K, after:&K, fd:i32, value:i32) -> bool {
    &&& sampled_flags(before,after,fd)
    &&& after.table() == before.table()
    &&& after.pipe_history() == before.pipe_history()
    &&& value < 0 ==> after.history().last().1 == Reply::Error(after.error())
    &&& value >= 0 ==> after.history().last().1 is Flags && before.table().contains_key(fd as u32)
    &&& value < 0 && after.error() == EBADF ==> !before.table().contains_key(fd as u32)
}

fn read_flags<K: Linux>(kernel: &mut K, target: fcntl::Target, request: fcntl::Request) -> (value: i32)
    requires target == old(kernel).target(), gets_flags(target,request),
    ensures observed_flags(old(kernel),final(kernel),request.fd,value),
{
    let ghost before = *kernel;
    proof { kernel.descriptor_cut(); }
    let raw = kernel.raw_getfd(request);
    let ghost read = *kernel;
    let (value,error) = fcntl::finish(target,raw);
    if let Some(errno) = error { kernel.write_fcntl_error(errno); }
    proof {
        assert(read.history().is_prefix_of(kernel.history()));
        assert(kernel.slots_at(kernel.history().len() as int) == current_slots(&read));
        native_commit::retain(&before,&read,kernel);
        kernel.descriptor_cut();
    }
    value
}

fn fcntl<K: Linux>(kernel: &mut K, fd: i32, command: i32, flags: i32) -> (value: i32)
    requires 0 <= fd < 3, command == libc::F_GETFD, flags == 0,
    ensures observed_flags(old(kernel),final(kernel),fd,value),
{
    let target = kernel.open_target();
    read_flags(kernel,target,fcntl::request(target,fd,command,flags))
}

fn library_getfd<K: Linux>(io: &mut K, fd:i32) -> (value:i32)
    requires fd >= 0,
    ensures observed_flags(old(io),final(io),fd,value),
{
    let target = io.open_target();
    let request = fcntl::request(target,fd,libc::F_GETFD,0);
    let argument = io.unused_fcntl_word();
    read_flags(io,target,fcntl::Request { argument, ..request })
}

fn descriptor_flags<K: Linux>(kernel: &mut K, fd: i32) -> (r: i32)
    requires 0 <= fd < 3,
    ensures observed_flags(old(kernel),final(kernel),fd,r),
{ include!(concat!(env!("NATIVE_INVOCATION"), "/get.rs")) }

proof fn unique_hole(table: DescriptorTable, slot: u32, actual: u32)
    requires first_hole(table,slot), first_hole(table,actual),
    ensures slot == actual,
{
    if slot < actual { assert(table.contains_key(slot)); }
    if actual < slot { assert(table.contains_key(actual)); }
}

fn open_root<K: Linux>(io: &mut K, origin: Ghost<K>, expected: u32, path: &[u8], flags: u32, mode: u32)
    -> (r: Result<Holder,K::Error>)
    requires path@ == b"/"@, flags == PATH_FLAG | CLOEXEC_FLAG, mode == 0,
        first_hole(old(io).table(),expected), retains(&origin@,old(io)),
    ensures retains(&origin@,final(io)),
        final(io).pipe_history() == old(io).pipe_history(), match r {
        Ok(owner) => {
            &&& reserved(origin@.history().len(),final(io),expected)
            &&& owner.slot == expected
            &&& owner.descriptor@.close_on_exec
            &&& current_slots(final(io)) == current_slots(old(io)).insert(
                owner.slot,current_slots(final(io))[owner.slot])
            &&& current_slots(final(io))[owner.slot].descriptor == owner.descriptor@
            &&& final(io).table() == old(io).table().insert(owner.slot,owner.descriptor@)
        },
        Err(error) => descriptor_failure(origin@.history().len(),final(io),error)
            && decision(final(io).history(),final(io).checks_ub()).1 == reservation_call(final(io).target().abi())
            && (error.os_errno() matches Some(n) && 1 <= n <= 4095) && final(io).table() == old(io).table()
            && current_slots(final(io)) == current_slots(old(io)),
    },
{
    let ghost before = *io;
    proof { io.descriptor_cut(); }
    let abi = io.open_target().architecture();
    let request = open_request(abi,path,flags,mode);
    let ghost call = request.call();
    assert((flags | 0o400000u32) == 0o12400000u32 &&
        (flags | 0o100000u32) == 0o12100000u32) by (bit_vector)
        requires flags == 0o10000000u32 | 0o2000000u32;
    assert(exists|slot: u32| #[trigger] first_hole(before.table(),slot));
    let raw = io.open_placeholder(request);
    proof {
        io.descriptor_cut();
        native_commit::retain(&origin@,&before,io);
    }
    match owned_fd(raw) {
        Ok(slot) => {
            let slot = slot as u32;
            proof {
                unique_hole(before.table(),expected,slot);
                let slots = current_slots(io);
                assert(slots == current_slots(&before).insert(slot,slots[slot]));
                assert((0o12400000u32 & 0o2000000u32) != 0
                    && (0o12100000u32 & 0o2000000u32) != 0) by (bit_vector);
                assert(call->Open_3 & 0o2000000u32 != 0);
                assert(slots[slot].descriptor.close_on_exec);
                assert(descriptors(slots) =~= before.table().insert(slot,slots[slot].descriptor));
                assert(io.table()[slot] == slots[slot].descriptor);
            }
            Ok(Holder { slot, descriptor: Ghost(io.table()[slot]) })
        },
        Err(errno) => Err(K::Error::from_errno(errno)),
    }
}

fn aio_slot(fd:i32) -> (r:i32)
    ensures r == fd,
{
    close_source!("stream-close-aio.rs")
}

fn close_raw<K: Linux>(io:&mut K,target:fcntl::Target,fd:i32) -> (raw:i64)
    ensures final(io).history() == old(io).history().push((close_call(target.abi(),fd),unit_word(raw))),
        carrying_close(old(io),final(io),fd,unit_word(raw)),
        final(io).checks_ub() == old(io).checks_ub(),
        final(io).pipe_history() == old(io).pipe_history(),
{
    let opcode = match target {
        fcntl::Target::Gnu(Abi::Arm) | fcntl::Target::Musl(Abi::Arm) => arm::__NR_CLOSE,
        fcntl::Target::Gnu(Abi::X86) | fcntl::Target::Musl(Abi::X86) => x86::__NR_CLOSE,
    };
    match target {
        fcntl::Target::Gnu(_) => close_source!("gnu-raw-close-syscall.rs"),
        fcntl::Target::Musl(_) => {
            let reply: (i64,i32,i32) = close_source!("musl-stream-close-syscall.rs");
            reply.0
        },
    }
}

pub(super) open spec fn retired<K: Linux>(before:&K, after:&K, fd:i32) -> bool {
    let count: nat = if before.checks_ub() { 2 } else { 1 };
    &&& retains(before,after)
    &&& decision(before.history(),before.checks_ub()) == decision(after.history(),after.checks_ub())
    &&& after.checks_ub() == before.checks_ub()
    &&& current_slots(after) == current_slots(before).remove(fd as u32)
    &&& after.history().last().0 == close_call(before.target().abi(),fd)
    &&& after.history().len() == before.history().len() + count
    &&& before.checks_ub() ==> after.history()[before.history().len() as int].0
        == status_flags(before.target(),fd)
}

}

#[verus_spec(
    requires fd >= 0, old(io).table().contains_key(fd as u32),
    ensures if old(io).checks_ub() { sampled_flags(old(io),final(io),fd) } else { *final(io)==*old(io) },
        final(io).pipe_history() == old(io).pipe_history(),
)]
fn check_open<K: Linux>(io: &mut K, fd: i32) {
    include!(concat!(env!("NATIVE_PIPES"), "/guard-ub-check.rs"))
}

#[verus_spec(
    requires fd >= 0, old(io).table().contains_key(fd as u32),
    ensures final(io).table() == old(io).table().remove(fd as u32),
        retired(old(io),final(io),fd),
        final(io).pipe_history() == old(io).pipe_history(),
)]
pub(super) fn close_owned<K: Linux>(io: &mut K, fd: i32) {
    proof_decl! { let ghost before = *io; }
    let target = io.open_target();
    proof! {
        io.descriptor_cut();
        assert(has_slot(current_slots(io),fd));
        project_close(current_slots(io),fd);
    }
    include!(concat!(env!("NATIVE_PIPES"), "/guard-owner-check.rs"));
    proof_decl! { let ghost checked = *io; }
    let _ = close_source!("drop-raw-owner.rs");
    proof! {
        native_commit::retain(&before,&checked,io);
        if before.checks_ub() {
            assert(io.history()[before.history().len() as int] == checked.history().last());
        }
        io.descriptor_cut();
        assert(io.history().take(before.history().len() as int) == before.history());
    }
}

#[verus_spec(
    requires old(io).table().contains_pair(owner.slot,owner.descriptor@),
    ensures final(io).table() == old(io).table().remove(owner.slot),
        retired(old(io),final(io),owner.slot as i32),
        final(io).pipe_history() == old(io).pipe_history(),
)]
fn close_holder<K: Linux>(io: &mut K, owner: Holder) {
    let fd = owner.as_raw_fd();
    proof! { use_type_invariant(&owner); }
    close_owned(io, fd);
}

#[verus_spec(r =>
    requires slot < 3, occupied(old(io).table(),slot),
    ensures r is Ok ==> reserved(old(io).history().len(),final(io),slot), retains(old(io),final(io)),
        final(io).pipe_history() == old(io).pipe_history(), match r {
        Ok(Some(owner)) => owner.identity().0 == slot && owner.identity().1.close_on_exec
            && !old(io).table().contains_key(slot)
            && final(io).table() == old(io).table().insert(slot,owner.identity().1)
            && current_slots(final(io)) == current_slots(old(io)).insert(
                slot,current_slots(final(io))[slot]),
        Ok(None) => old(io).table().contains_key(slot) && final(io).table() == old(io).table()
            && current_slots(final(io)) == current_slots(old(io)),
        Err(error) => reservation_failed(final(io),slot) && descriptor_failure(old(io).history().len(),final(io),error)
            && final(io).table() == old(io).table()
            && current_slots(final(io)) == current_slots(old(io)),
    },
)]
pub(super) fn reserve<K: Linux>(io: &mut K, slot: u32) -> Result<Option<Holder>, K::Error> {
    proof_decl! { let ghost before = *io; }
    include!(concat!(env!("NATIVE_PIPES"), "/reserve-stdio.rs"))
}

#[verus_spec(
    requires old(io).table().contains_pair(owner.identity().0,owner.identity().1),
    ensures final(io).table() == old(io).table().remove(owner.identity().0),
        retired(old(io),final(io),owner.identity().0 as i32),
        final(io).pipe_history() == old(io).pipe_history(),
)]
pub(super) fn release<K: Linux>(io: &mut K, owner: Holder) {
    include!(concat!(env!("NATIVE_PIPES"), "/release-stdio.rs"))
}
