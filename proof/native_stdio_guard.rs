//! Refine the stdio reservation scope to native descriptor effects.

use super::inheritance::{Descriptor, DescriptorTable};
use super::native_commit::{Abi, Call, OpenRequest, open_request, owned_fd};
use super::native_fcntl as fcntl;
use super::native_invocation::libc;
use super::native_pipes::{ChildPipes, FileDesc, Process};
use super::stdio_guard::occupied;
use vstd::prelude::*;

pub(super) const EBADF: i32 = 9;
pub(super) const PATH_FLAG: u32 = 0o10000000;
pub(super) const CLOEXEC_FLAG: u32 = 0o2000000;
// Used solely if a syscall violates exclusive lowest-slot allocation.
pub(super) const CONFLICT: i32 = -1;

verus! {

pub(super) struct Holder {
    pub(super) slot: u32,
    pub(super) descriptor: Ghost<Descriptor>,
}

impl Holder {
    fn as_raw_fd(&self) -> (n: i32)
        requires self.slot <= i32::MAX,
        ensures n == self.slot,
    {
        self.slot as i32
    }
}

pub(super) struct PipeHistory<E> {
    pub(super) allocated: Seq<int>,
    pub(super) closed_input: Seq<FileDesc>,
    pub(super) launches: Seq<(ChildPipes,Result<Process,E>)>,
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

pub(super) trait Linux {
    type Error;
    spec fn raw_errno(error: Self::Error) -> i32;
    fn error_number(&self, error: &Self::Error) -> (r: i32)
        ensures r == Self::raw_errno(*error);
    spec fn stdio(&self) -> DescriptorTable;
    spec fn error(&self) -> i32;
    spec fn pipe_history(&self) -> PipeHistory<Self::Error>;

    spec fn target(&self) -> fcntl::Target;
    fn open_target(&self) -> (target: fcntl::Target) ensures target == self.target();

    fn raw_getfd(&mut self, request: fcntl::Request) -> (raw: i64)
        requires fcntl::admitted(old(self).target(),request), request.command == libc::F_GETFD,
        ensures fcntl::effect(old(self).stdio(),final(self).stdio(),request.fd,request.command,raw),
            final(self).pipe_history() == old(self).pipe_history(),
            final(self).error() == old(self).error();

    fn write_fcntl_error(&mut self, errno: i32)
        ensures final(self).error() == errno, final(self).stdio() == old(self).stdio(),
            final(self).pipe_history() == old(self).pipe_history();

    fn last_error(&self) -> (r: Self::Error)
        ensures Self::raw_errno(r) == self.error();

    fn conflict(&self, message: i32) -> (r: Self::Error)
        requires message == CONFLICT;

    spec fn root_description(&self) -> int;

    fn open_placeholder(&mut self, request: OpenRequest<'_>) -> (raw: i64)
        requires request.call() == reservation_call(old(self).target().abi()),
            exists|slot: u32| #[trigger] first_hole(old(self).stdio(),slot),
        ensures -4095 <= raw <= i32::MAX,
            final(self).pipe_history() == old(self).pipe_history(),
            if raw < 0 {
                final(self).stdio() == old(self).stdio()
            } else {
                let slot = raw as u32;
                &&& first_hole(old(self).stdio(),slot)
                &&& final(self).stdio() == old(self).stdio().insert(slot,
                    Descriptor { description: old(self).root_description(), close_on_exec: true })
            };

    fn placeholder_error(&self, errno: i32) -> (r: Self::Error)
        ensures Self::raw_errno(r) == errno;

    fn close_holder(&mut self, owner: Holder)
        requires old(self).stdio().contains_pair(owner.slot,owner.descriptor@),
        ensures final(self).stdio() == old(self).stdio().remove(owner.slot),
            final(self).pipe_history() == old(self).pipe_history();

}

fn fcntl<K: Linux>(kernel: &mut K, fd: i32, command: i32, flags: i32) -> (value: i32)
    requires 0 <= fd < 3, command == libc::F_GETFD, flags == 0,
    ensures final(kernel).stdio() == old(kernel).stdio(),
        final(kernel).pipe_history() == old(kernel).pipe_history(),
        value >= 0 ==> old(kernel).stdio().contains_key(fd as u32),
        value < 0 && final(kernel).error() == EBADF ==> !old(kernel).stdio().contains_key(fd as u32),
{
    let target = kernel.open_target();
    let raw = kernel.raw_getfd(fcntl::request(target,fd,command,flags));
    let (value,error) = fcntl::finish(target,raw);
    if let Some(errno) = error { kernel.write_fcntl_error(errno); }
    value
}

fn descriptor_flags<K: Linux>(kernel: &mut K, fd: i32) -> (r: i32)
    requires 0 <= fd < 3,
    ensures final(kernel).stdio() == old(kernel).stdio(),
        final(kernel).pipe_history() == old(kernel).pipe_history(),
        r >= 0 ==> old(kernel).stdio().contains_key(fd as u32),
        r < 0 && final(kernel).error() == EBADF ==> !old(kernel).stdio().contains_key(fd as u32),
{ include!(concat!(env!("NATIVE_INVOCATION"), "/get.rs")) }

proof fn unique_hole(table: DescriptorTable, slot: u32, actual: u32)
    requires first_hole(table,slot), first_hole(table,actual),
    ensures slot == actual,
{
    if slot < actual { assert(table.contains_key(slot)); }
    if actual < slot { assert(table.contains_key(actual)); }
}

fn open_root<K: Linux>(io: &mut K, expected: u32, path: &[u8], flags: u32, mode: u32)
    -> (r: Result<Holder,K::Error>)
    requires path@ == b"/"@, flags == PATH_FLAG | CLOEXEC_FLAG, mode == 0,
        first_hole(old(io).stdio(),expected),
    ensures final(io).pipe_history() == old(io).pipe_history(), match r {
        Ok(owner) => {
            &&& owner.slot == expected
            &&& owner.descriptor@.close_on_exec
            &&& owner.descriptor@.description == old(io).root_description()
            &&& final(io).stdio() == old(io).stdio().insert(owner.slot,owner.descriptor@)
        },
        Err(error) => 1 <= K::raw_errno(error) <= 4095 && final(io).stdio() == old(io).stdio(),
    },
{
    let ghost before = io.stdio();
    let abi = io.open_target().architecture();
    let request = open_request(abi,path,flags,mode);
    assert((flags | 0o400000u32) == 0o12400000u32 &&
        (flags | 0o100000u32) == 0o12100000u32) by (bit_vector)
        requires flags == 0o10000000u32 | 0o2000000u32;
    assert(exists|slot: u32| #[trigger] first_hole(before,slot));
    let raw = io.open_placeholder(request);
    match owned_fd(raw) {
        Ok(slot) => {
            let slot = slot as u32;
            proof { unique_hole(before,expected,slot); }
            Ok(Holder { slot, descriptor: Ghost(io.stdio()[slot]) })
        },
        Err(errno) => Err(io.placeholder_error(errno)),
    }
}

}

#[verus_spec(
    requires old(io).stdio().contains_pair(owner.slot,owner.descriptor@),
    ensures final(io).stdio() == old(io).stdio().remove(owner.slot),
        final(io).pipe_history() == old(io).pipe_history(),
)]
fn close_holder<K: Linux>(io: &mut K, owner: Holder) {
    // Same OwnedFd destructor as the captured ChildStdin handle.
    include!(concat!(env!("NATIVE_PIPES"), "/holder-drop.rs"))
}

#[verus_spec(r =>
    requires slot < 3, occupied(old(io).stdio(),slot),
    ensures final(io).pipe_history() == old(io).pipe_history(), match r {
        Ok(Some(owner)) => owner.slot == slot && owner.descriptor@.close_on_exec
            && !old(io).stdio().contains_key(slot)
            && final(io).stdio() == old(io).stdio().insert(slot,owner.descriptor@),
        Ok(None) => old(io).stdio().contains_key(slot) && final(io).stdio() == old(io).stdio(),
        Err(_) => final(io).stdio() == old(io).stdio(),
    },
)]
pub(super) fn reserve<K: Linux>(io: &mut K, slot: u32) -> Result<Option<Holder>, K::Error> {
    include!(concat!(env!("NATIVE_PIPES"), "/reserve-stdio.rs"))
}

#[verus_spec(
    requires old(io).stdio().contains_pair(owner.slot,owner.descriptor@),
    ensures final(io).stdio() == old(io).stdio().remove(owner.slot),
        final(io).pipe_history() == old(io).pipe_history(),
)]
pub(super) fn release<K: Linux>(io: &mut K, owner: Holder) {
    include!(concat!(env!("NATIVE_PIPES"), "/release-stdio.rs"))
}
