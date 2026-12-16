//! Linux fcntl request and return contract for the GNU and musl LP64 adapters.

use super::inheritance::{DescriptorTable, set_bit};
use super::native_commit::{Abi, arm, x86};
use vstd::prelude::*;

verus! {

#[derive(Clone,Copy)]
pub(super) enum Target { Gnu(Abi), Musl(Abi) }

impl Target {
    pub(super) open spec fn abi(self) -> Abi {
        match self { Self::Gnu(abi) | Self::Musl(abi) => abi }
    }

    pub(super) fn architecture(self) -> (abi: Abi)
        ensures abi == self.abi(),
        no_unwind
    {
        match self { Self::Gnu(abi) | Self::Musl(abi) => abi }
    }
}

pub(super) struct Request {
    pub(super) opcode: u32,
    pub(super) fd: i32,
    pub(super) command: i32,
    pub(super) argument: u64,
}

pub(super) open spec fn call(abi: Abi, fd: i32, command: i32, value: i32) -> Request {
    Request {
        opcode: if abi is Arm { 25 } else { 72 },
        fd, command, argument: value as u32 as u64,
    }
}

pub(super) open spec fn admitted(target: Target, request: Request) -> bool {
    &&& 0 <= request.fd < 3
    &&& if request.command == 1 {
        request == call(target.abi(),request.fd,1,0)
    } else {
        request == call(target.abi(),request.fd,2,1)
    }
}

pub(super) open spec fn effect(before: DescriptorTable, after: DescriptorTable, fd: i32,
    command: i32, raw: i64) -> bool {
    let slot = fd as u32;
    &&& -4095 <= raw <= 1
    &&& raw >= 0 ==> before.contains_key(slot)
    &&& raw == -9 ==> !before.contains_key(slot)
    &&& if command == 1 {
        after == before && (raw >= 0 ==> raw == if before[slot].close_on_exec { 1i64 } else { 0i64 })
    } else {
        raw <= 0 && after == set_bit(before,slot,true,if raw == 0 { Ok(()) } else { Err(()) })
    }
}

pub(super) fn request(target: Target, fd: i32, command: i32, value: i32) -> (r: Request)
    requires 1 <= command <= 3, value >= 0,
    ensures r == call(target.abi(),fd,command,value),
    no_unwind
{
    let abi = target.architecture();
    let opcode = match abi { Abi::Arm => arm::__NR_FCNTL, Abi::X86 => x86::__NR_FCNTL };
    // Both pinned libcs transmit these same low word bits to Linux. GNU
    // accepts a void* variadic operand; musl accepts an unsigned long.
    let argument = value as u32 as u64;
    Request { opcode,fd,command,argument }
}

pub(super) open spec fn decoded(raw: i64) -> (i32,Option<i32>) {
    if raw < 0 { (-1i32,Some((-(raw as int)) as i32)) } else { (raw as i32,None) }
}

// The libc call returns its success value, or -1 with the matching errno
// set by the wrapper. The raw value here is the signed Linux syscall reply.
pub(super) fn finish(_target: Target, raw: i64) -> (r: (i32,Option<i32>))
    requires -4095 <= raw <= 1,
    ensures r == decoded(raw),
    no_unwind
{
    if raw < 0 { (-1,Some((-raw) as i32)) } else { (raw as i32,None) }
}

}
