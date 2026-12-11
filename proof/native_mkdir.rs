//! Nonrecursive directory creation through the pinned std and libc.
use crate::{
    native_commit::Abi,
    native_fcntl::{self, Target},
};
use vstd::prelude::*;

macro_rules! pinned {
    ($name:literal) => {
        include!(concat!(env!("NATIVE_RESERVATION"), "/", $name))
    };
}

verus! {

pub(super) const EEXIST:i32 = pinned!("mkdir-eexist.rs");
pub(super) const EADDRINUSE:i32 = pinned!("mkdir-eaddrinuse.rs");

pub(super) enum Error {
    InvalidPath,
    Os(i32),
}

pub(super) struct Request {
    pub(super) opcode:u32,
    pub(super) base:Option<i32>,
    pub(super) mode:u32,
}

pub(super) open spec fn arguments(abi:Abi, mode:u32) -> Request {
    match abi {
        Abi::Arm => Request { opcode:34, base:Some(-100i32), mode },
        Abi::X86 => Request { opcode:83, base:None, mode },
    }
}

pub(super) open spec fn result(raw:i64) -> Result<(),Error> {
    if raw == 0 { Ok(()) } else { Err(Error::Os((-(raw as int)) as i32)) }
}

pub(super) fn request(target:Target, mode:u32) -> (r:Request)
    ensures r == arguments(target.abi(),mode),
{
    match target {
        Target::Gnu(Abi::Arm) => pinned!("mkdir-gnu-aarch64.rs"),
        Target::Gnu(Abi::X86) => pinned!("mkdir-gnu-x86_64.rs"),
        Target::Musl(Abi::Arm) => pinned!("mkdir-musl-aarch64.rs"),
        Target::Musl(Abi::X86) => pinned!("mkdir-musl-x86_64.rs"),
    }
}

pub(super) fn finish(target:Target, raw:i64) -> (r:Result<(),Error>)
    requires -4095 <= raw <= 0,
    ensures r == result(raw),
{
    let (word,errno) = native_fcntl::finish(target,raw);
    pinned!("mkdir-cvt.rs")
}

pub(super) trait Kernel {
    spec fn history(&self) -> Seq<(Request,Seq<u8>,i64)>;
    fn create_directory(&mut self, request:Request, path:&[u8]) -> (raw:i64)
        requires !path@.contains(0),
        ensures -4095 <= raw <= 0,
            final(self).history() == old(self).history().push((request,path@,raw));
}

pub(super) fn create<K:Kernel>(kernel:&mut K, target:Target, path:&[u8], mode:u32) -> (r:Result<(),Error>)
    ensures if path@.contains(0) {
        r == Err(Error::InvalidPath) && final(kernel).history() == old(kernel).history()
    } else {
        let raw = final(kernel).history().last().2;
        final(kernel).history() == old(kernel).history().push((arguments(target.abi(),mode),path@,raw))
            && -4095 <= raw <= 0 && r == result(raw)
    },
{
    if path.contains(&0) { return Err(Error::InvalidPath); }
    let request = request(target,mode);
    let raw = kernel.create_directory(request,path);
    finish(target,raw)
}

}
