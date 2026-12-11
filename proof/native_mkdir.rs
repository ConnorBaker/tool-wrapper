//! Nonrecursive directory creation through the pinned std and libc.
use crate::{
    native_commit::{self, Abi},
    native_directory::Physical,
    native_dirstream::{DirectoryScope, addressed},
    native_fcntl::{self, Target},
    native_unlink::{Entries, Name, NamespaceFrame},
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

#[derive(Clone, Copy)]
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

pub(super) struct Observation {
    pub request:Request,
    pub path:Seq<u8>,
    pub raw:i64,
    pub selected:Option<Name>,
    pub before:Entries,
    pub after:Entries,
    pub local:bool,
}

pub(super) open spec fn inserted(event:Observation) -> bool {
    &&& event.raw == 0
    &&& event.selected matches Some(key)
    &&& !event.before.contains_key(key) && event.after.contains_key(key)
    &&& event.after == event.before.insert(key,event.after[key])
    &&& forall|existing:Name| #[trigger] event.before.contains_key(existing) ==>
        event.before[existing] != event.after[key]
}

pub(super) trait History: Physical<Frame=NamespaceFrame<Self::MkdirScope>> {
    type MkdirScope: DirectoryScope;
    spec fn mkdirs(&self) -> Seq<Observation>;
    // One returning local creation with no intervening namespace changes.
    spec fn local_create(&self,request:Request,path:Seq<u8>) -> bool;
}

pub(super) open spec fn at_latest<K:History+?Sized>(io:&K) -> bool {
    let observed = io.mkdirs().last();
    &&& io.mkdirs().len() > 0 && observed.after == io.frame().entries
    &&& (observed.local && observed.raw == 0) ==> {
        &&& inserted(observed)
        &&& io.frame().scope.root(observed.path) == Some((observed.path,observed.selected.unwrap()))
        &&& io.frame().scope.directories().contains(observed.after[observed.selected.unwrap()])
    }
}

pub(super) open spec fn returned<K:History+?Sized>(
    before:&K, after:&K, request:Request, path:Seq<u8>, raw:i64,
) -> bool {
    &&& -4095 <= raw <= 0
    &&& native_commit::unchanged_history(before,after)
    &&& before.slots() == after.slots() && before.allocations() == after.allocations()
    &&& before.frame().unlinks == after.frame().unlinks
    &&& before.frame().listing == after.frame().listing
    &&& before.returning_context() == after.returning_context()
    &&& after.mkdirs() == before.mkdirs().push(Observation {
        request,path,raw,selected:addressed(Map::empty(),None,path,after.frame().scope.root(path)),
        before:before.frame().entries,after:after.frame().entries,
        local:before.local_create(request,path),
    })
    &&& at_latest(after)
}

pub(super) trait Kernel: History {
    fn create_directory(&mut self, request:Request, path:&[u8]) -> (raw:i64)
        requires !path@.contains(0),
        ensures returned(old(self),final(self),request,path@,raw);
}

pub(super) fn create<K:Kernel>(kernel:&mut K, target:Target, path:&[u8], mode:u32) -> (r:Result<(),Error>)
    ensures if path@.contains(0) {
        r == Err(Error::InvalidPath) && *final(kernel) == *old(kernel)
    } else {
        let raw = final(kernel).mkdirs().last().raw;
        returned(old(kernel),final(kernel),arguments(target.abi(),mode),path@,raw)
            && r == result(raw)
    },
{
    if path.contains(&0) { return Err(Error::InvalidPath); }
    let request = request(target,mode);
    let raw = kernel.create_directory(request,path);
    proof { assert(kernel.mkdirs().last().raw == raw); }
    finish(target,raw)
}

}
