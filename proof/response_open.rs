//! Refine the regular-file path and descriptor checks to native observations.

use super::{File, Kernel};
use crate::read_budget::{self, FileEvent, ReadSource, ReadState, RegularFiles};
use crate::transfers::libc::EINTR;
use vstd::prelude::*;

verus! {

mod flags {
    pub const RDONLY: u32 = 0;
    pub const NOCTTY: u32 = 0o400;
    pub const NONBLOCK: u32 = 0o4000;
    pub const CLOEXEC: u32 = 0o2000000;
}

pub(crate) trait Metadata {
    spec fn mode(&self) -> u32;
    fn file_mode(&self) -> (out: u32) ensures out == self.mode();
}

spec fn regular<M: Metadata>(meta: &M) -> bool {
    (meta.mode() & 0xf000) == 0x8000
}

fn is_file<M: Metadata>(metadata: &M) -> (r: bool)
    ensures r == regular(metadata),
{
    let mode = metadata.file_mode();
    include!(concat!(env!("RUST_RESPONSE_OPEN"), "/is_file.rs"))
}

pub(crate) enum Native<M,E> {
    PathStat(Seq<u8>, Result<M,E>),
    Open(Seq<u8>, u32, u32, Result<i32,E>),
    FdStat(i32, Result<M,E>),
    Close(i32, ReadState<E>),
}

pub(crate) trait Namespace {
    type Handle: Kernel;
    type Info: Metadata;

    spec fn log(&self) -> Seq<Native<Self::Info, <Self::Handle as Kernel>::Error>>;
    spec fn rejected(path: Seq<u8>) -> <Self::Handle as Kernel>::Error;
    spec fn too_large() -> <Self::Handle as Kernel>::Error;
    spec fn mismatch() -> <Self::Handle as Kernel>::Error;

    fn path_stat(&mut self, path: &[u8]) -> (r: Result<Self::Info, <Self::Handle as Kernel>::Error>)
        ensures final(self).log() == old(self).log().push(Native::PathStat(path@,r));

    fn open_path(&mut self, path: &[u8], flags: u32, mode: u32)
        -> (r: Result<Self::Handle, <Self::Handle as Kernel>::Error>)
        ensures final(self).log() == old(self).log().push(Native::Open(path@,flags,mode,match r {
            Ok(file) => Ok(file.scope().fd), Err(e) => Err(e),
        }));

    fn fd_stat(&mut self, fd: i32) -> (r: Result<Self::Info, <Self::Handle as Kernel>::Error>)
        ensures final(self).log() == old(self).log().push(Native::FdStat(fd,r));

    fn close_fd(&mut self, file: Self::Handle, Ghost(state): Ghost<ReadState<<Self::Handle as Kernel>::Error>>)
        ensures final(self).log() == old(self).log().push(Native::Close(file.scope().fd,state));

    fn rejected_error(path: &[u8]) -> (e: <Self::Handle as Kernel>::Error) ensures e == Self::rejected(path@);
    fn large_error() -> (e: <Self::Handle as Kernel>::Error) ensures e == Self::too_large();
    fn mismatched_error() -> (e: <Self::Handle as Kernel>::Error) ensures e == Self::mismatch();
}

pub(crate) type Os<N> = <<N as Namespace>::Handle as Kernel>::Error;

spec fn observation<N: Namespace>(event: Native<N::Info,Os<N>>) -> Option<FileEvent<N::Info,Os<N>>> {
    match event {
        Native::PathStat(path,r) => Some(FileEvent::Path(path,match r {
            Ok(m) => Ok(regular(&m)), Err(e) => Err(e),
        })),
        Native::Open(_,_,_,Err(e)) if N::Handle::raw_errno(e) == Some(EINTR) => None,
        Native::Open(path,_,_,r) => Some(FileEvent::Open(path,match r {
            Ok(fd) => Ok(fd as int), Err(e) => Err(e),
        })),
        Native::FdStat(fd,r) => Some(FileEvent::Stat(fd as int,match r {
            Ok(m) => Ok((m,regular(&m))), Err(e) => Err(e),
        })),
        Native::Close(fd,state) => Some(FileEvent::Closed(fd as int,state)),
    }
}

spec fn events<N: Namespace>(log: Seq<Native<N::Info,Os<N>>>) -> Seq<FileEvent<N::Info,Os<N>>> {
    log.filter(|e| observation::<N>(e) is Some).map_values(|e| observation::<N>(e)->Some_0)
}

proof fn recorded<N: Namespace>(before: Seq<Native<N::Info,Os<N>>>, event: Native<N::Info,Os<N>>)
    ensures events::<N>(before.push(event)) ==
        match observation::<N>(event) {
            Some(e) => events::<N>(before).push(e), None => events::<N>(before),
        },
{
    before.lemma_filter_push(event, |e| observation::<N>(e) is Some);
    assert(events::<N>(before.push(event)) =~=
        match observation::<N>(event) {
            Some(e) => events::<N>(before).push(e), None => events::<N>(before),
        });
}

spec fn attempts<N:Namespace>(start:Seq<Native<N::Info,Os<N>>>, end:Seq<Native<N::Info,Os<N>>>,
    path:Seq<u8>, flags:u32, mode:u32) -> bool {
    &&& start.is_prefix_of(end)
    &&& forall|i:int| start.len() <= i < end.len() ==>
        (#[trigger] end[i] matches Native::Open(p,f,m,_) && p == path && f == flags && m == mode)
}

proof fn appended_attempt<N:Namespace>(start:Seq<Native<N::Info,Os<N>>>, before:Seq<Native<N::Info,Os<N>>>,
    path:Seq<u8>, flags:u32, mode:u32, reply:Result<i32,Os<N>>)
    requires attempts::<N>(start,before,path,flags,mode),
    ensures attempts::<N>(start,before.push(Native::Open(path,flags,mode,reply)),path,flags,mode),
{
    let end = before.push(Native::Open(path,flags,mode,reply));
    assert forall|i:int| start.len() <= i < end.len() implies
        (#[trigger] end[i] matches Native::Open(p,f,m,_) && p == path && f == flags && m == mode) by {
        if i < before.len() { assert(end[i] == before[i]); }
    }
}

pub(crate) struct RegularInput<N>(pub(crate) N);

impl<N: Namespace> RegularInput<N> {
    #[verifier::exec_allows_no_decreases_clause]
    #[verifier::loop_isolation(false)]
    fn open_retried(&mut self, path: &[u8], flags: u32, mode: u32) -> (r: Result<N::Handle,Os<N>>)
        ensures attempts::<N>(old(self).0.log(), final(self).0.log(), path@, flags, mode),
            events::<N>(final(self).0.log()) == events::<N>(old(self).0.log()).push(FileEvent::Open(
                path@, match r { Ok(h) => Ok(h.scope().fd as int), Err(e) => Err(e) })),
    {
        let ghost initial = self.0.log();
        let ghost before = events::<N>(initial);
        include!(concat!(env!("RUST_RESPONSE_OPEN"), "/open_retry.rs"))
    }

    fn open_nonblocking(&mut self, path: &[u8], flags: u32) -> (r: Result<File<N::Handle>,Os<N>>)
        requires flags == 0o400,
        ensures
            attempts::<N>(old(self).0.log(), final(self).0.log(), path@, 0o2004400, 0),
            events::<N>(final(self).0.log()) == events::<N>(old(self).0.log()).push(FileEvent::Open(
                path@, match r { Ok(h) => Ok(h.handle()), Err(e) => Err(e) })),
            r matches Ok(file) ==> file.state() is Open,
    {
        include!(concat!(env!("RUST_RESPONSE_OPEN"), "/open_nonblocking.rs"))
    }
}

impl<N: Namespace> RegularFiles for RegularInput<N> {
    type File = File<N::Handle>;
    type Error = Os<N>;
    type Metadata = N::Info;

    closed spec fn events(&self) -> Seq<FileEvent<Self::Metadata, Self::Error>> { events::<N>(self.0.log()) }
    closed spec fn not_regular_error(path: Seq<u8>) -> Self::Error { N::rejected(path) }
    closed spec fn too_large_error() -> Self::Error { N::too_large() }
    closed spec fn mismatch_error() -> Self::Error { N::mismatch() }

    fn path_regular(&mut self, path: &[u8]) -> Result<bool, Self::Error> {
        let ghost before = self.0.log();
        include!(concat!(env!("RUST_RESPONSE_OPEN"), "/path_regular.rs"))
    }

    fn open(&mut self, path: &[u8]) -> Result<Self::File, Self::Error> {
        include!(concat!(env!("RUST_RESPONSE_OPEN"), "/open_regular.rs"))
    }

    fn stat(&mut self, file: &Self::File) -> Result<(Self::Metadata,bool),Self::Error> {
        let ghost before = self.0.log();
        let fd = file.inner.descriptor();
        include!(concat!(env!("RUST_RESPONSE_OPEN"), "/regular_stat.rs"))
    }

    fn close(&mut self, file: Self::File) {
        let ghost before = self.0.log();
        let ghost record = Native::Close(file.inner.scope().fd,file.state());
        include!(concat!(env!("RUST_RESPONSE_OPEN"), "/regular_close.rs"));
        proof { recorded::<N>(before,record); }
    }

    fn not_regular(path: &[u8]) -> Self::Error { N::rejected_error(path) }
    fn too_large() -> Self::Error { N::large_error() }
    fn mismatch() -> Self::Error { N::mismatched_error() }
}


fn read_regular<N: Namespace>(io: &mut RegularInput<N>, path: &[u8], remaining: &mut usize)
    -> (r: Result<Vec<u8>,Os<N>>)
    requires old(io).0.log().len() == 0,
    ensures crate::read_budget::read_result::<RegularInput<N>>(
        final(io).events(), path@, *old(remaining), *final(remaining),
        match r { Ok(bytes) => Ok(bytes@), Err(e) => Err(e) }),
{
    include!(concat!(env!("RUST_RESPONSE_OPEN"), "/regular_entry.rs"))
}

}
