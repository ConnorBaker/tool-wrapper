//! Refine the last directory stream's destructor to the native release.

use crate::native_commit::{self, Abi, Call, arm, musl_return, x86};
use crate::native_direct_output::close_call;
use crate::native_directory::{Allocations, Physical, has_slot};
use crate::native_dirstream::{EINTR, close_continues};
use crate::native_fcntl::Target;
use crate::native_pipes::gnu_return;
use vstd::prelude::*;

macro_rules! pinned {
    ($file:literal) => {
        include!(concat!(env!("NATIVE_DIRSTREAM"), "/", $file))
    };
}

verus! {

pub(crate) enum Event {
    Free(usize, i32),
    Close(Call, i64),
}

pub(crate) enum Destructor {
    Returned,
    Panicking(i32),
}

pub(crate) struct Report {
    pub raw: i64,
    pub status: Result<(),i32>,
    pub destructor: Destructor,
}

pub(crate) open spec fn status(target: Target, raw: i64) -> Result<(),i32> {
    if raw == 0 || (target is Musl && raw == -(EINTR as i64)) {
        Ok(())
    } else {
        Err((-(raw as int)) as i32)
    }
}

pub(crate) open spec fn release_order(
    target: Target, dir: usize, fd: i32, raw: i64,
) -> Seq<Event> {
    let close = Event::Close(close_call(target.abi(),fd),raw);
    match target {
        Target::Gnu(_) => seq![Event::Free(dir,fd), close],
        Target::Musl(_) => seq![close, Event::Free(dir,fd)],
    }
}

pub(crate) open spec fn observed_close<I:Physical + ?Sized>(before:&I, after:&I, call:Call, raw:i64)->bool {
    &&& call is Close
    &&& after.history()==before.history().push((call,native_commit::unit_word(raw)))
    &&& native_commit::carrying_close(before,after,call->Close_1,native_commit::unit_word(raw))
    &&& native_commit::current_slots(after)==after.slots()
}

// GNU has just freed this stream, while musl still owns it. In either
// case the close must name the descriptor from that same allocation.
pub(crate) open spec fn releasing(owners:Allocations, events:Seq<Event>, stream:Option<usize>, fd:i32)->bool {
    stream matches Some(dir) ==> dir != 0 && (owners.contains_pair(dir,fd)
        || (events.len()>0 && events.last()==Event::Free(dir,fd)))
}

pub(crate) trait Streams: Physical {
    // Resource identities for initialized and uniquely owned DIR allocations
    // come from the same slots used by the acquisition route.
    spec fn events(&self) -> Seq<Event>;

    fn stored(&self, dir: usize) -> (fd:i32)
        requires self.allocations().contains_key(dir),
        ensures fd == self.allocations()[dir];

    // The allocator may retain pages. Its contract ends ownership of this
    // DIR allocation and preserves the observable close errno.
    fn free_stream(&mut self, dir: usize, errno:i32) -> (kept:i32)
        requires old(self).allocations().contains_key(dir),
        ensures native_commit::unchanged_history(old(self),final(self)),
            final(self).allocations() == old(self).allocations().remove(dir),
            final(self).slots() == old(self).slots(), kept == errno,
            final(self).events() == old(self).events().push(Event::Free(dir,old(self).allocations()[dir])),
            final(self).frame() == old(self).frame(),
            final(self).returning_context() == old(self).returning_context();

    // Linux releases a still-owned descriptor even when close reports EINTR.
    // Normal traversal assumes success or EINTR only at the actual close
    // from closedir. The ghost handle identifies its owning stream. Plain
    // rollback and unrestricted destructor calls admit every close errno.
    fn kernel_close(&mut self, opcode:u32, fd:i32, stream:Ghost<Option<usize>>) -> (raw:i64)
        requires has_slot(old(self).slots(),fd), releasing(old(self).allocations(),old(self).events(),stream@,fd),
        ensures -4095 <= raw <= 0,
            old(self).returning_context() && stream@ is Some ==> raw == 0 || raw == -(EINTR as i64),
            observed_close(old(self),final(self),Call::Close(opcode,fd),raw),
            final(self).slots() == old(self).slots().remove(fd as u32),
            final(self).allocations() == old(self).allocations(),
            final(self).events() == old(self).events().push(Event::Close(Call::Close(opcode,fd),raw)),
            final(self).frame() == old(self).frame(),
            final(self).returning_context() == old(self).returning_context();
}

fn syscall_gnu<I:Streams>(io:&mut I, abi:Abi, fd:i32, stream:Ghost<Option<usize>>) -> (r:(i64,i32,i32))
    requires has_slot(old(io).slots(),fd), releasing(old(io).allocations(),old(io).events(),stream@,fd),
    ensures
        -4095 <= r.0 <= 0, if r.0 == 0 { r.1 == 0 } else { r.1 == -1 && r.2 == -(r.0 as int) },
        final(io).slots() == old(io).slots().remove(fd as u32),
        final(io).allocations() == old(io).allocations(),
        final(io).events() == old(io).events().push(Event::Close(close_call(abi,fd),r.0)),
        observed_close(old(io),final(io),close_call(abi,fd),r.0),
        old(io).returning_context() && stream@ is Some ==> r.0 == 0 || r.0 == -(EINTR as i64),
        final(io).frame() == old(io).frame(),
        final(io).returning_context() == old(io).returning_context(),
{
    let opcode = if matches!(abi,Abi::Arm) { arm::__NR_CLOSE } else { x86::__NR_CLOSE };
    let raw = pinned!("gnu-stream-close-scoped.rs");
    let (r,errno) = gnu_return(raw);
    (raw,r,errno)
}

fn aio_slot(fd:i32) -> (r:i32)
    ensures r == fd,
{ pinned!("stream-close-aio.rs") }

fn dirfd<I:Streams>(io:&I,target:Target,dir:usize) -> (fd:i32)
    requires io.allocations().contains_key(dir),
    ensures fd == io.allocations()[dir],
{
    match target {
        Target::Gnu(_) => pinned!("gnu-stream-dirfd.rs"),
        Target::Musl(_) => pinned!("musl-stream-dirfd.rs"),
    }
}

fn syscall_musl<I:Streams>(io:&mut I, abi:Abi, fd:i32, stream:Ghost<Option<usize>>) -> (r:(i64,i32,i32))
    requires has_slot(old(io).slots(),fd), releasing(old(io).allocations(),old(io).events(),stream@,fd),
    ensures
        -4095 <= r.0 <= 0,
        if r.0 == 0 || r.0 == -(EINTR as i64) { r.1 == 0 }
        else { r.1 == -1 && r.2 == -(r.0 as int) },
        final(io).slots() == old(io).slots().remove(fd as u32),
        final(io).allocations() == old(io).allocations(),
        final(io).events() == old(io).events().push(Event::Close(close_call(abi,fd),r.0)),
        observed_close(old(io),final(io),close_call(abi,fd),r.0),
        old(io).returning_context() && stream@ is Some ==> r.0 == 0 || r.0 == -(EINTR as i64),
        final(io).frame() == old(io).frame(),
        final(io).returning_context() == old(io).returning_context(),
{
    let opcode = if matches!(abi,Abi::Arm) { arm::__NR_CLOSE } else { x86::__NR_CLOSE };
    pinned!("musl-stream-close-scoped.rs")
}

fn closedir<I:Streams>(io:&mut I, target:Target, dir:usize) -> (r:(i64,i32,i32))
    requires dir != 0,
        old(io).allocations().contains_key(dir),
        has_slot(old(io).slots(),old(io).allocations()[dir]),
    ensures
        -4095 <= r.0 <= 0,
        (if r.1 == 0 { Ok(()) } else { Err(r.2) }) == status(target,r.0),
        r.1 == 0 || r.1 == -1,
        old(io).returning_context() ==> r.0 == 0 || r.0 == -(EINTR as i64),
        final(io).allocations() == old(io).allocations().remove(dir),
        final(io).slots() == old(io).slots().remove(old(io).allocations()[dir] as u32),
        final(io).events() == old(io).events() + release_order(target,dir,old(io).allocations()[dir],r.0),
        observed_close(old(io),final(io),close_call(target.abi(),old(io).allocations()[dir]),r.0),
        final(io).frame() == old(io).frame(),
        final(io).returning_context() == old(io).returning_context(),
{
    let ghost start = io.events();
    let result = match target {
        Target::Gnu(abi) => pinned!("gnu-closedir.rs"),
        Target::Musl(abi) => pinned!("musl-closedir.rs"),
    };
    assert(io.events() =~= start + release_order(target,dir,old(io).allocations()[dir],result.0));
    result
}

pub(crate) fn drop_directory<I:Streams>(io:&mut I, target:Target, dir:usize) -> (r:Report)
    requires dir != 0,
        old(io).allocations().contains_key(dir),
        has_slot(old(io).slots(),old(io).allocations()[dir]),
    ensures
        -4095 <= r.raw <= 0,
        r.status == status(target,r.raw),
        old(io).returning_context() ==> r.destructor == Destructor::Returned,
        r.destructor == match r.status {
            Ok(()) => Destructor::Returned,
            Err(err) => if err == EINTR { Destructor::Returned } else { Destructor::Panicking(err) },
        },
        final(io).allocations() == old(io).allocations().remove(dir),
        final(io).slots() == old(io).slots().remove(old(io).allocations()[dir] as u32),
        final(io).events() == old(io).events() + release_order(target,dir,old(io).allocations()[dir],r.raw),
        observed_close(old(io),final(io),close_call(target.abi(),old(io).allocations()[dir]),r.raw),
        final(io).frame() == old(io).frame(),
        final(io).returning_context() == old(io).returning_context(),
{
    let fd = dirfd(io,target,dir);
    assert(has_slot(io.slots(),fd));
    let (raw, value, errno) = closedir(io,target,dir);
    let status = if value == 0 { Ok(()) } else { Err(errno) };
    let destructor = if close_continues(value,errno) {
        Destructor::Returned
    } else {
        Destructor::Panicking(errno)
    };
    Report {raw,status,destructor}
}

// The returning plain close route takes the same descriptor and uses the
// same kernel argument as closedir. GNU uses the cancellation wrapper in
// this branch. The Rust OwnedFd destructor discards the status.
fn close_raw<I:Streams>(io:&mut I, target:Target, fd:i32) -> (raw:i64)
    requires has_slot(old(io).slots(),fd), old(io).returning_context(),
    ensures -4095 <= raw <= 0,
        final(io).slots() == old(io).slots().remove(fd as u32),
        final(io).allocations() == old(io).allocations(),
        final(io).events() == old(io).events().push(Event::Close(close_call(target.abi(),fd),raw)),
        observed_close(old(io),final(io),close_call(target.abi(),fd),raw),
        final(io).frame() == old(io).frame(), final(io).returning_context(),
{
    match target {
        Target::Gnu(abi) => {
            let opcode = if matches!(abi,Abi::Arm) { arm::__NR_CLOSE } else { x86::__NR_CLOSE };
            let stream=Ghost(None);
            pinned!("gnu-raw-close-scoped.rs")
        },
        Target::Musl(abi) => syscall_musl(io,abi,fd,Ghost(None)).0,
    }
}

pub(crate) fn drop_raw_owner<I:Streams>(io:&mut I, target:Target, fd:i32) -> (raw:i64)
    requires has_slot(old(io).slots(),fd), old(io).returning_context(),
    ensures -4095 <= raw <= 0,
        final(io).slots() == old(io).slots().remove(fd as u32),
        final(io).allocations() == old(io).allocations(),
        final(io).events() == old(io).events().push(Event::Close(close_call(target.abi(),fd),raw)),
        observed_close(old(io),final(io),close_call(target.abi(),fd),raw),
        final(io).frame() == old(io).frame(), final(io).returning_context(),
{ pinned!("drop-raw-owner.rs") }

} // verus!
