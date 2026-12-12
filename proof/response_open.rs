//! Refine the regular-file path and descriptor checks to native observations.

use super::{File, Kernel};
use crate::file_identity::{Entry, Version};
use crate::native_commit::{
    Abi, File as NativeFile, Reply, carrying_close, finished, open_call, open_nonblocking, opening,
    retain, retains, unchanged_slots,
};
use crate::native_direct_output::{
    PathIo, close_call, drop_file, entry_follow, entry_from_file, entry_reply, followed_entry,
    stat_fd,
};
use crate::read_budget::{self, FileEvent, ReadSource, ReadState, RegularFiles};
use vstd::prelude::*;

verus! {

mod flags {
    pub const RDONLY: u32 = 0;
    pub const NOCTTY: u32 = 0o400;
}

pub(crate) trait Namespace: PathIo {
    type Handle: Kernel;

    spec fn rejected(path: Seq<u8>) -> <Self::Handle as Kernel>::Error;
    spec fn too_large() -> <Self::Handle as Kernel>::Error;
    spec fn mismatch() -> <Self::Handle as Kernel>::Error;

    // Bind the seek/read context to the owner constructed by pinned std.
    fn input(file: NativeFile) -> (handle: Self::Handle)
        ensures handle.scope().fd == file.descriptor;

    spec fn os_error(errno: i32) -> <Self::Handle as Kernel>::Error;
    fn from_raw_os_error(errno: i32) -> (e: <Self::Handle as Kernel>::Error)
        ensures e == Self::os_error(errno), Self::Handle::raw_errno(e) == Some(errno);

    fn owner(handle: Self::Handle) -> (file: NativeFile)
        ensures file.descriptor == handle.scope().fd;

    fn rejected_error(path: &[u8]) -> (e: <Self::Handle as Kernel>::Error) ensures e == Self::rejected(path@);
    fn large_error() -> (e: <Self::Handle as Kernel>::Error) ensures e == Self::too_large();
    fn mismatched_error() -> (e: <Self::Handle as Kernel>::Error) ensures e == Self::mismatch();
}

pub(crate) type Os<N> = <<N as Namespace>::Handle as Kernel>::Error;

fn io_result<N:Namespace,T>(raw:Result<T,i32>) -> (r:Result<T,Os<N>>)
    ensures match raw {
        Ok(value) => r == Ok(value),
        Err(errno) => r == Err(N::os_error(errno)) && N::Handle::raw_errno(r->Err_0) == Some(errno),
    },
{
    match raw {
        Ok(value) => Ok(value),
        Err(errno) => Err(include!(concat!(env!("RUST_RESPONSE_OPEN"), "/io_error.rs"))),
    }
}

type Event<N> = FileEvent<Version,Os<N>>;

spec fn observed_path<N:Namespace>(before:&N,after:&N,abi:Abi,path:Seq<u8>,result:Result<bool,Os<N>>)->bool {
    let receipt=after.history().skip(before.history().len() as int);
    exists|raw:Result<Entry,i32>| #[trigger] followed_entry(abi,path,receipt,raw) &&
        result==match raw {Ok(info)=>Ok(info.regular),Err(e)=>Err(N::os_error(e))}
}

// Each operation accounts for exactly the intervening native calls.
// A retry is part of the same open and has no separate public event.
spec fn checked<N:Namespace>(before:&N,after:&N,abi:Abi,event:Event<N>) -> bool {
    let start=before.history();
    let seen=after.history();
    let reply=seen.last().1;
    match event {
        FileEvent::Path(path,result) => unchanged_slots(before,after) && start.is_prefix_of(seen) &&
            observed_path(before,after,abi,path,result),
        FileEvent::Open(path,result) => {
            let call=open_call(abi,path,0o2004400,0);
            &&& !path.contains(0u8) && finished(call,start,seen,reply) && opening(before,after,call,reply)
            &&& match reply {
                Reply::Opened(fd) => result==Ok(fd as int),
                Reply::Error(e) => result==Err(N::os_error(e)),
                _ => false,
            }
        },
        FileEvent::Stat(fd,result) => unchanged_slots(before,after) && 0<=fd<=i32::MAX &&
            seen==start.push((stat_fd(abi,fd as i32),reply)) &&
            exists|raw:Result<Entry,i32>| #[trigger] entry_reply(raw,reply) &&
                result==match raw {Ok(info)=>Ok((info.version,info.regular)),Err(e)=>Err(N::os_error(e))},
        FileEvent::Closed(fd,_) => 0<=fd<=i32::MAX && seen==start.push((close_call(abi,fd as i32),reply))
            && carrying_close(before,after,fd as i32,reply),
    }
}

spec fn run<N:Namespace>(before:&N,after:&N,abi:Abi,log:Seq<Event<N>>) -> bool
    decreases log.len(),
{
    if log.len()==0 { *after==*before } else {
        exists|mid:N| #[trigger] checked(&mid,after,abi,log.last()) && run(before,&mid,abi,log.drop_last())
    }
}

pub(crate) struct RegularInput<N:Namespace> {
    native:N,
    abi:Abi,
    start:Ghost<N>,
    log:Ghost<Seq<Event<N>>>,
    retired:Ghost<Option<File<N::Handle>>>,
}

impl<N: Namespace> RegularInput<N> {
    spec fn closure(&self,event:Event<N>)->bool {
        event matches FileEvent::Closed(fd,state) ==> self.retired@ matches Some(file) &&
            file.witnessed() && file.handle()==fd && file.state()==state
    }

    fn append(&mut self,Ghost(before):Ghost<Self>,Ghost(event):Ghost<Event<N>>)
        requires before.log@.len()==0 || before.recorded(), old(self).abi==before.abi,
            checked(&before.native,&old(self).native,before.abi,event), old(self).closure(event),
        ensures final(self).abi==old(self).abi, final(self).native==old(self).native,
            final(self).events()==before.events().push(event),
            final(self).origin()==before.origin(), final(self).recorded(),
    {
        self.start=Ghost(before.origin().1);
        assert(self.native.history().take(before.native.history().len() as int) =~= before.native.history());
        proof { retain(&self.start@,&before.native,&self.native); }
        self.log=Ghost(before.log@.push(event));
        assert(self.log@.drop_last() =~= before.log@);
        assert(run(&self.start@,&before.native,before.abi,before.log@));
        assert(checked(&before.native,&self.native,self.abi,self.log@.last()));
        reveal_with_fuel(run,2);
        assert(run(&self.start@,&self.native,self.abi,self.log@));
    }
}

impl<N: Namespace> RegularFiles for RegularInput<N> {
    type File = File<N::Handle>;
    type Error = Os<N>;
    type Metadata = Version;

    type Origin=(Abi,N);
    closed spec fn origin(&self) -> Self::Origin { (self.abi,if self.log@.len()==0 {self.native} else {self.start@}) }
    closed spec fn recorded(&self) -> bool {
        retains(&self.origin().1,&self.native) &&
            run(&self.origin().1,&self.native,self.abi,self.log@) &&
            (self.log@.len()>0 ==> self.closure(self.log@.last()))
    }
    closed spec fn events(&self) -> Seq<FileEvent<Self::Metadata, Self::Error>> { self.log@ }
    closed spec fn not_regular_error(path: Seq<u8>) -> Self::Error { N::rejected(path) }
    closed spec fn too_large_error() -> Self::Error { N::too_large() }
    closed spec fn mismatch_error() -> Self::Error { N::mismatch() }

    fn path_regular(&mut self, path: &[u8]) -> Result<bool, Self::Error> {
        let raw=entry_follow(&mut self.native,self.abi,path);
        assert(followed_entry(self.abi,path@,self.native.history().skip(old(self).native.history().len() as int),raw));
        let ghost result=match raw {Ok(info)=>Ok(info.regular),Err(e)=>Err(N::os_error(e))};
        let ghost event=FileEvent::Path(path@,result);
        assert(observed_path(&old(self).native,&self.native,self.abi,path@,result));
        self.append(Ghost(*old(self)),Ghost(event));
        include!(concat!(env!("RUST_RESPONSE_OPEN"), "/path_regular.rs"))
    }

    fn open(&mut self, path: &[u8]) -> Result<Self::File, Self::Error> {
        proof {
            assert(!path@.contains(0u8));
            assert((flags::RDONLY | flags::NOCTTY) == 0o400u32) by (bit_vector);
            assert((0o400u32 | 0o2004000u32) == 0o2004400u32) by (bit_vector);
        }
        let raw=include!(concat!(env!("RUST_RESPONSE_OPEN"), "/open_regular.rs"));
        let ghost event=FileEvent::Open(path@,match &raw {Ok(f)=>Ok(f.descriptor as int),Err(e)=>Err(N::os_error(*e))});
        self.append(Ghost(*old(self)),Ghost(event));
        let inner=N::input(io_result::<N,_>(raw)?);
        Ok(File {initial:Ghost(inner),reservation_failed:Ghost(false),inner,observation:Ghost(ReadState::Open)})
    }

    fn stat(&mut self, file: &Self::File) -> Result<(Self::Metadata,bool),Self::Error> {
        let fd=file.inner.descriptor();
        let raw=entry_from_file(&mut self.native,self.abi,&NativeFile { descriptor: fd });
        assert(entry_reply(raw,self.native.history().last().1));
        self.append(Ghost(*old(self)),Ghost(FileEvent::Stat(fd as int,match raw {
            Ok(info)=>Ok((info.version,info.regular)),Err(e)=>Err(N::os_error(e)),
        })));
        include!(concat!(env!("RUST_RESPONSE_OPEN"), "/regular_stat.rs"))
    }

    fn close(&mut self,file:Self::File) {
        let ghost event=FileEvent::Closed(file.handle(),file.state());
        self.retired=Ghost(Some(file));
        include!(concat!(env!("RUST_RESPONSE_OPEN"), "/regular_close.rs"));
        self.append(Ghost(*old(self)),Ghost(event));
    }

    fn not_regular(path: &[u8]) -> Self::Error { N::rejected_error(path) }
    fn too_large() -> Self::Error { N::large_error() }
    fn mismatch() -> Self::Error { N::mismatched_error() }
}


pub(crate) fn read_regular<N: Namespace>(io: &mut RegularInput<N>, path: &[u8], remaining: &mut usize)
    -> (r: Result<Vec<u8>,Os<N>>)
    requires old(io).events().len() == 0,
    ensures final(io).origin()==old(io).origin(), final(io).recorded(),
        crate::read_budget::read_result::<RegularInput<N>>(
        final(io).events(), path@, *old(remaining), *final(remaining),
        match r { Ok(bytes) => Ok(bytes@), Err(e) => Err(e) }),
{
    include!(concat!(env!("RUST_RESPONSE_OPEN"), "/regular_entry.rs"))
}

}
