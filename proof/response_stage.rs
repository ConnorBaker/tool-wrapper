//! Refine staged response ownership at the pinned Rustix/std handoff.

use crate::artifact_exact_write::{
    Error,
    pwrite::{self, Scoped, fill_file},
};
use crate::native_forward::{errno, error_bits};
use crate::staged::{self, Duplicate, OpenFile, Owners, Storage};
use std::sync::Arc;
use vstd::prelude::*;

verus! {
const MEMFD: u32 = include!(concat!(env!("RUST_RESPONSE_STAGE"), "/__NR_memfd_create.rs"));
const FCNTL: u32 = include!(concat!(env!("RUST_RESPONSE_STAGE"), "/__NR_fcntl.rs"));
const MFD_CLOEXEC: u32 = include!(concat!(env!("RUST_RESPONSE_STAGE"), "/MFD_CLOEXEC.rs"));
const F_DUPFD_CLOEXEC: u32 = include!(concat!(env!("RUST_RESPONSE_STAGE"), "/F_DUPFD_CLOEXEC.rs"));
const STDERR_FILENO: i32 = 2;

#[cfg(target_arch = "aarch64")]
pub(super) const LINUX_MEMFD: u32 = 279;
#[cfg(target_arch = "x86_64")]
pub(super) const LINUX_MEMFD: u32 = 319;
#[cfg(target_arch = "aarch64")]
pub(super) const LINUX_FCNTL: u32 = 25;
#[cfg(target_arch = "x86_64")]
pub(super) const LINUX_FCNTL: u32 = 72;

pub(super) trait Memfd: pwrite::Kernel {
    proof fn buffered_memfd(&self) ensures self.buffered();
}

// A nonnegative Linux return transfers ownership of the same numbered slot.
pub(super) struct Raw<F> { number:i64, file:Option<F> }

impl<F:OpenFile> Raw<F> {
    pub(super) closed spec fn valid(&self) -> bool {
        &&& -4095 <= self.number <= i32::MAX
        &&& if self.number < 0 { self.file is None } else { self.file matches Some(file) && file.slot() == self.number }
    }

    pub(super) closed spec fn result(&self) -> Result<F,Error> {
        if self.number < 0 { Err(Error::Os((-self.number) as i32)) } else { Ok(self.file->Some_0) }
    }
}

fn decode(raw:i64) -> (r:Result<i32,Error>)
    requires -4095 <= raw <= i32::MAX,
    ensures r == if raw < 0 { Err(Error::Os((-raw) as i32)) } else { Ok(raw as i32) },
{
    include!(concat!(env!("RUST_RESPONSE_STAGE"), "/decode_fd.rs"))
}

fn adopt<F:OpenFile>(raw:Raw<F>, fd:i32) -> (file:F)
    requires raw.valid(), raw.number == fd, fd >= 0,
    ensures raw.file == Some(file), file.slot() == fd,
{
    raw.file.unwrap()
}

fn owned<F:OpenFile>(raw:Raw<F>) -> (r:Result<F,Error>)
    requires raw.valid(),
    ensures r == raw.result(),
{
    include!(concat!(env!("RUST_RESPONSE_STAGE"), "/owned.rs"))
}

pub(super) trait Kernel {
    type File: Memfd;
    spec fn created(&self, nr:u32, name:Seq<u8>, flags:u32, r:Result<Scoped<Self::File>,Error>) -> bool;
    spec fn duplicated(&self, nr:u32, fd:u32, cmd:u32, min:i32, r:Result<Scoped<Self::File>,Error>) -> bool;
    spec fn releases(&self) -> Seq<(u32,int)>;

    fn memfd(&self, nr:u32, name:&[u8], flags:u32) -> (raw:Raw<Scoped<Self::File>>)
        requires nr == LINUX_MEMFD, flags == 1,
        ensures raw.valid(), self.created(nr,name@,flags,raw.result()),
            raw.result() matches Ok(file) ==> file.bytes().len() == 0 && file.offset() == 0 && file.close_on_exec();

    fn fcntl(&self, nr:u32, fd:&Scoped<Self::File>, cmd:u32, min:i32) -> (raw:Raw<Scoped<Self::File>>)
        requires nr == LINUX_FCNTL, cmd == 1030, min == 3,
        ensures raw.valid(), self.duplicated(nr,fd.slot(),cmd,min,raw.result()),
            raw.result() matches Ok(file) ==> min <= file.slot() && file.slot() != fd.slot() &&
                file.close_on_exec() && file.description() == fd.description() &&
                file.bytes() == fd.bytes() && file.offset() == fd.offset();

    fn close(&mut self, file:Scoped<Self::File>)
        ensures final(self).releases() == old(self).releases().push((file.slot(),file.description()));
}

pub(super) struct LinuxDescriptors<K>(pub(super) K);

impl<K: Kernel> LinuxDescriptors<K> {
    fn make(&self, name:&[u8], flags:u32) -> (r:Result<Scoped<K::File>,Error>)
        requires flags == 1,
        ensures self.creates(name,r),
            r matches Ok(file) ==> file.bytes().len() == 0 && file.offset() == 0 && file.close_on_exec(),
    {
        include!(concat!(env!("RUST_RESPONSE_STAGE"), "/memfd.rs"))
    }

    fn duplicate(&self, fd:&Scoped<K::File>, min:i32) -> (r:Result<Scoped<K::File>,Error>)
        requires min == 3,
        ensures self.duplicates(*fd,r),
            r matches Ok(file) ==> file.slot() >= 3 && file.slot() != fd.slot() &&
                file.close_on_exec() && file.description() == fd.description() &&
                file.bytes() == fd.bytes() && file.offset() == fd.offset(),
    {
        include!(concat!(env!("RUST_RESPONSE_STAGE"), "/fcntl.rs"))
    }

    fn close_owned(&mut self, file:Scoped<K::File>)
        ensures final(self).releases() == old(self).releases().push((file.slot(),file.description())),
    {
        include!(concat!(env!("RUST_RESPONSE_STAGE"), "/close.rs"))
    }
}

impl<K: Kernel> Duplicate for LinuxDescriptors<K> {
    type File = Scoped<K::File>;
    type Error = Error;

    closed spec fn duplicates(&self, file:Self::File, r:Result<Self::File,Error>) -> bool {
        self.0.duplicated(LINUX_FCNTL,file.slot(),1030,3,r)
    }

    fn above_stdio(&self, file:&Self::File) -> Result<Self::File,Error> {
        include!(concat!(env!("RUST_RESPONSE_STAGE"), "/dup.rs"))
    }
}

impl<'a,K: Kernel> Storage<&'a [u8]> for LinuxDescriptors<K> {
    closed spec fn creates(&self, name:&'a [u8], r:Result<Self::File,Error>) -> bool {
        self.0.created(LINUX_MEMFD,name@,1,r)
    }

    closed spec fn writes(&self, prior:Self::File, contents:Seq<u8>, r:Result<Self::File,Error>) -> bool {
        match r {
            Ok(filled) => pwrite::filling(&prior,&filled,contents,Ok(())),
            Err(e) => exists|partial:Self::File| #[trigger] pwrite::filling(&prior,&partial,contents,Err(e)),
        }
    }

    closed spec fn releases(&self) -> Seq<(u32,int)> { self.0.releases() }

    fn create(&self, name:&'a [u8]) -> Result<Self::File,Error> {
        include!(concat!(env!("RUST_RESPONSE_STAGE"), "/create.rs"))
    }

    fn write_at_zero(&self, file:&mut Self::File, contents:&[u8]) -> Result<(),Error> {
        let ghost before = *file;
        proof { file.0.buffered_memfd(); }
        let r = include!(concat!(env!("RUST_RESPONSE_STAGE"), "/write.rs"));
        proof {
            let after = *file;
            assert(pwrite::filling(&before,&after,contents@,r));
            assert(self.writes(before,contents@,match r { Ok(_) => Ok(after), Err(e) => Err(e) })) by {
                if let Err(e) = r {
                    let partial = after;
                    assert(pwrite::filling(&before,&partial,contents@,Err(e)));
                } else if let Ok(unit) = r { assert(unit == ()); }
            }
        }
        r
    }

    fn release(&mut self, file:Self::File) {
        include!(concat!(env!("RUST_RESPONSE_STAGE"), "/release.rs"))
    }
}

pub(super) fn stage_encoded<K:Kernel>(
    io:&mut LinuxDescriptors<K>, files:&mut Owners<Arc<Scoped<K::File>>>,
    name:&[u8], words:&[Vec<u8>], accepts:impl Fn(&Vec<u8>)->bool,
    encode:impl FnOnce(&[Vec<u8>])->Vec<u8>,
) -> (r:Result<Option<Vec<u8>>,Error>)
    requires encode.requires((words,)),
        forall|i:int| 0 <= i < words.len() ==> accepts.requires((&(#[trigger] words@[i]),)),
    ensures match r {
        Ok(Some(path)) => {
            &&& forall|i:int| 0 <= i < words.len() ==> accepts.ensures((&(#[trigger] words@[i]),),true)
            &&& exists|bytes:Vec<u8>| #[trigger] encode.ensures((words,),bytes) &&
                staged::stored(old(files).0@,final(files).0@,bytes@,Ok::<_,Error>(path))
        },
        Ok(None) => final(files).0@ == old(files).0@ && final(io).releases() == old(io).releases() &&
            exists|i:int| 0 <= i < words.len() && accepts.ensures((&(#[trigger] words@[i]),),false),
        Err(e) => final(files).0@ == old(files).0@ && exists|bytes:Vec<u8>|
            #[trigger] encode.ensures((words,),bytes) && staged::store_error(old(io),name,bytes@,e,
                final(io).releases().skip(old(io).releases().len() as int)),
    },
{
    include!(concat!(env!("RUST_RESPONSE_STAGE"), "/entry.rs"))
}

}
