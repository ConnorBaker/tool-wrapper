//! Returning nonrecursive Linux directory creation.
use crate::std_wait::io_errno;
use crate::{
    native_commit::{self, Abi},
    native_directory::Physical,
    native_dirstream::{DirectoryScope, addressed},
    native_fcntl::Target,
    native_unlink::{Entries, Name, NamespaceFrame},
};
use std::io;
use vstd::prelude::*;

verus! {

pub(super) const EEXIST:i32 = 17;
pub(super) const EADDRINUSE:i32 = 98;

#[derive(Clone, Copy)]
#[verus::trusted]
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
    &&& before.returning_context() == after.returning_context()
    &&& after.mkdirs() == before.mkdirs().push(Observation {
        request,path,raw,selected:addressed(Map::empty(),None,path,after.frame().scope.root(path)),
        before:before.frame().entries,after:after.frame().entries,
        local:before.local_create(request,path),
    })
    &&& at_latest(after)
}

pub(super) open spec fn report<T>(r:io::Result<T>) -> Result<T,Error> {
    match r {
        Ok(value) => Ok(value),
        Err(error) => Err(match io_errno(&error) { Some(n) => Error::Os(n), None => Error::InvalidPath }),
    }
}

pub(super) trait Kernel: History {
    // std rejects an embedded NUL before calling mkdir.
    fn invalid_path() -> (e:io::Error) ensures io_errno(&e) is None;
    fn create_directory(&mut self, request:Request, path:&[u8]) -> (raw:i64)
        requires !path@.contains(0),
        ensures returned(old(self),final(self),request,path@,raw);
}

pub(super) fn create<K:Kernel>(kernel:&mut K,target:Target,path:&[u8],mode:u32) -> (r:io::Result<()>)
    ensures if path@.contains(0) {
        report(r) == Err(Error::InvalidPath) && *final(kernel) == *old(kernel)
    } else {
        let raw = final(kernel).mkdirs().last().raw;
        returned(old(kernel),final(kernel),arguments(target.abi(),mode),path@,raw)
            && report(r) == result(raw)
    },
{
    if path.contains(&0) { return Err(K::invalid_path()); }
    let request = match target.architecture() {
        Abi::Arm => Request { opcode:34, base:Some(-100), mode },
        Abi::X86 => Request { opcode:83, base:None, mode },
    };
    let raw = kernel.create_directory(request,path);
    if raw == 0 { Ok(()) } else { Err(io::Error::from_raw_os_error((-raw) as i32)) }
}

}
