//! Refine the stdio reservation scope to native descriptor effects.

use super::inheritance::{Descriptor, DescriptorTable, Table};
use super::native_commit::{self, Abi, Call, Observations, Reply, current_slots, retains};
use super::native_direct_output::close_call;
use super::native_directory::descriptors;
use super::native_fcntl as fcntl;
use super::native_pipes::{ChildPipes, FileDesc, Process};
use super::stdio_guard::{self, Reservation, occupied};
use crate::child::WaitError;
use crate::launch_channel::{self, Event};
use crate::native_task::Current;
use vstd::iset::ISet;
use vstd::prelude::*;

pub(super) const EBADF: i32 = 9;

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
        ensures n == self.slot, 0 <= n,
    {
        proof { use_type_invariant(self); }
        self.slot as i32
    }
}

// The error type, not the syscall actor, determines the meaning of an errno.
pub(super) trait LaunchError: WaitError {
    spec fn embedded_nul() -> Self;
    spec fn os_errno(self) -> Option<i32>;
    fn number(&self) -> (r: Option<i32>) ensures r == self.os_errno();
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
    fn number(&self) -> Option<i32> {
        match self { Self::Os(n) => Some(*n), _ => None }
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

pub(super) trait Linux: Sized + Bounds + crate::launch_channel::Linux<History=PipeHistory<Self::Error>> {
    type Error: LaunchError;
    spec fn checks_ub(&self) -> bool;

    // Returning libc F_GETFD, with the error observed on the calling thread.
    // Only EBADF reports a vacancy. Other errors leave admission failed.
    fn probe_standard(&mut self, slot: u32) -> (r: Result<(),Self::Error>)
        requires slot < 3,
        ensures retains(old(self),final(self)),
            current_slots(final(self)) == current_slots(old(self)),
            final(self).table() == old(self).table(),
            final(self).pipe_history() == old(self).pipe_history(),
            final(self).checks_ub() == old(self).checks_ub(),
            final(self).history() == old(self).history().push((
                status_flags(old(self).target(),slot as i32),final(self).history().last().1)),
            match r {
                Ok(()) => final(self).history().last().1 is Flags && old(self).table().contains_key(slot),
                Err(e) => e.os_errno() matches Some(n) && 0 < n <= 4095
                    && final(self).history().last().1 == Reply::Error(n)
                    && (n == EBADF ==> !old(self).table().contains_key(slot)),
            };

    // Rustix opens "/" with O_PATH | O_CLOEXEC. On success the owner
    // denotes the lowest available slot, under exclusive descriptor work.
    fn open_standard(&mut self, slot: u32) -> (r: Result<Holder,Self::Error>)
        requires first_hole(old(self).table(),slot),
        ensures retains(old(self),final(self)),
            final(self).pipe_history() == old(self).pipe_history(),
            final(self).checks_ub() == old(self).checks_ub(),
            final(self).history() == old(self).history().push((
                reservation_call(old(self).target().abi()),final(self).history().last().1)),
            match r {
                Ok(owner) => owner.identity().0 == slot && owner.identity().1.close_on_exec
                    && final(self).history().last().1 == Reply::Opened(slot as i32)
                    && final(self).table() == old(self).table().insert(slot,owner.identity().1)
                    && current_slots(final(self)) == current_slots(old(self)).insert(
                        slot,current_slots(final(self))[slot])
                    && current_slots(final(self))[slot].directory is Some
                    && current_slots(final(self))[slot].descriptor == owner.identity().1,
                Err(e) => e.os_errno() matches Some(n) && 0 < n <= 4095
                    && final(self).history().last().1 == Reply::Error(n)
                    && final(self).table() == old(self).table()
                    && current_slots(final(self)) == current_slots(old(self)),
            };

    // Dropping one OwnedFd closes that live slot once, regardless of a
    // late close error. A checked std build can first query the same slot.
    fn drop_descriptor(&mut self, fd: i32) -> (r: ())
        requires fd >= 0, old(self).table().contains_key(fd as u32),
        ensures retired_trace(old(self),final(self),old(self).target(),old(self).checks_ub(),fd),
            final(self).checks_ub() == old(self).checks_ub(),
            final(self).table() == old(self).table().remove(fd as u32),
            final(self).pipe_history() == old(self).pipe_history();

}

pub(super) open spec fn status_flags(target: fcntl::Target, fd: i32) -> Call {
    Call::StatusFlags(fcntl::call(target.abi(),fd,1,0).opcode,fd,1)
}

pub(super) open spec fn retired<K: Linux>(before:&K, after:&K, fd:i32) -> bool {
    &&& retired_trace(before,after,before.target(),before.checks_ub(),fd)
    &&& after.checks_ub() == before.checks_ub()
}

pub(super) open spec fn retired_trace<K: Observations>(before:&K, after:&K, target:fcntl::Target, checked:bool, fd:i32) -> bool {
    let count: nat = if checked { 2 } else { 1 };
    &&& retains(before,after)
    &&& decision(before.history(),checked) == decision(after.history(),checked)
    &&& current_slots(after) == current_slots(before).remove(fd as u32)
    &&& after.history().last().0 == close_call(target.abi(),fd)
    &&& after.history().len() == before.history().len() + count
    &&& checked ==> after.history()[before.history().len() as int].0 == status_flags(target,fd)
}


pub(super) open spec fn reserved_slot<K:Linux>(before:&K, after:&K, slot:u32, r:Result<Option<Holder>,K::Error>) -> bool {
    &&& r is Ok ==> reserved(before.history().len(),after,slot)
    &&& retains(before,after)
    &&& after.pipe_history() == before.pipe_history()
    &&& match r {
        Ok(Some(owner)) => owner.identity().0 == slot && owner.identity().1.close_on_exec
            && !before.table().contains_key(slot)
            && after.table() == before.table().insert(slot,owner.identity().1)
            && current_slots(after) == current_slots(before).insert(slot,current_slots(after)[slot]),
        Ok(None) => before.table().contains_key(slot) && after.table() == before.table()
            && current_slots(after) == current_slots(before),
        Err(error) => reservation_failed(after,slot) && descriptor_failure(before.history().len(),after,error)
            && after.table() == before.table() && current_slots(after) == current_slots(before),
    }
}

impl<K:Linux> Reservation for K {
    type Owner = Holder;
    type Error = K::Error;

    closed spec fn ready(&self, slot:u32) -> bool {
        slot < 3 && occupied(self.table(),slot)
    }

    closed spec fn missing(origin:&Self, current:&Self, slot:u32) -> bool {
        &&& first_hole(current.table(),slot)
        &&& retains(origin,current)
        &&& current_slots(origin) == current_slots(current)
        &&& origin.table() == current.table()
        &&& origin.pipe_history() == current.pipe_history()
    }

    closed spec fn finished(origin:&Self, current:&Self, slot:u32, r:Result<Option<Holder>,K::Error>) -> bool {
        reserved_slot(origin,current,slot,r)
    }

    closed spec fn slot(owner:Holder) -> i32 {
        owner.identity().0 as i32
    }

    closed spec fn vacant(error:&K::Error) -> bool {
        error.os_errno() == Some(EBADF)
    }

    fn probe(&mut self, slot:u32) -> Result<(),K::Error> {
        self.probe_standard(slot)
    }

    fn open_root(&mut self, slot:u32, Ghost(origin):Ghost<Self>) -> Result<Holder,K::Error> {
        let ghost checked = *self;
        let result = self.open_standard(slot);
        proof { native_commit::retain(&origin,&checked,self); }
        result
    }

    fn number(owner:&Holder) -> i32 {
        owner.as_raw_fd()
    }

    fn is_missing(error:&K::Error) -> bool {
        K::Error::number(error) == Some(EBADF)
    }

    fn conflict(&mut self, _owner:Holder) -> K::Error {
        proof { assert(false); }
        unreachable!()
    }
}

pub(super) fn close_owned<K:Linux>(io:&mut K, fd:i32)
    requires fd >= 0, old(io).table().contains_key(fd as u32),
    ensures retired(old(io),final(io),fd),
        final(io).table() == old(io).table().remove(fd as u32),
        final(io).pipe_history() == old(io).pipe_history(),
{
    io.drop_descriptor(fd);
}

pub(super) fn reserve<K:Linux>(io:&mut K, slot:u32) -> (r:Result<Option<Holder>,K::Error>)
    requires slot < 3, occupied(old(io).table(),slot),
    ensures reserved_slot(old(io),final(io),slot,r),
{
    stdio_guard::reserve_slot(io,slot)
}

pub(super) fn release<K:Linux>(io:&mut K, owner:Holder)
    requires old(io).table().contains_pair(owner.identity().0,owner.identity().1),
    ensures retired(old(io),final(io),owner.identity().0 as i32),
        final(io).table() == old(io).table().remove(owner.identity().0),
        final(io).pipe_history() == old(io).pipe_history(),
{
    close_owned(io,owner.as_raw_fd());
}

}
