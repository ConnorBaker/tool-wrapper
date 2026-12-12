//! Refine the regular-file path and descriptor checks to native observations.

use super::{File, Kernel};
use crate::file_identity::{Entry, Version};
use crate::native_commit::{
    Abi, Call, Observations, Reply, carrying_close, current_slots, finished, open_call,
    open_nonblocking, opening, restored_slots, retain, retains, unchanged_slots,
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

    // An unconstrained source of returning stream calls, without ownership.
    fn stream(&self) -> Self::Handle;

    spec fn os_error(errno: i32) -> <Self::Handle as Kernel>::Error;
    fn from_raw_os_error(errno: i32) -> (e: <Self::Handle as Kernel>::Error)
        ensures e == Self::os_error(errno), Self::Handle::raw_errno(e) == Some(errno);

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

pub(crate) open spec fn input_call(abi:Abi,path:Seq<u8>)->Call {
    open_call(abi,path,0o2004400,0)
}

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
            let call=input_call(abi,path);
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

proof fn predecessor<N:Namespace>(start:&N,end:&N,abi:Abi,log:Seq<Event<N>>) -> (prior:N)
    requires run(start,end,abi,log), log.len() > 0,
    ensures checked(&prior,end,abi,log.last()), run(start,&prior,abi,log.drop_last()),
        log.len() == 1 ==> prior == *start,
{
    reveal_with_fuel(run,2);
    choose|mid:N| #[trigger] checked(&mid,end,abi,log.last()) && run(start,&mid,abi,log.drop_last())
}

pub(crate) struct RegularInput<N:Namespace> {
    native:N,
    abi:Abi,
    start:Ghost<N>,
    log:Ghost<Seq<Event<N>>>,
    retired:Ghost<Option<File<N::Handle>>>,
}

impl<N: Namespace> RegularInput<N> {
    pub(crate) closed spec fn actor(&self) -> N { self.native }

    // Move the actual session actor through this adapter twice, once on
    // entry and once after saving the completed read as a ghost value.
    pub(crate) fn swap_actor(&mut self,io:&mut N)
        ensures final(self).origin().0 == crate::native_task::HOST, final(self).events().len() == 0, final(self).stream_bound(),
            final(self).origin().1 == *old(io), *final(io) == old(self).actor(),
    {
        core::mem::swap(&mut self.native,io);
        self.abi = crate::native_task::HOST;
        self.log = Ghost(Seq::empty());
        self.retired = Ghost(None);
    }

    pub(crate) closed spec fn retired(&self) -> Option<File<N::Handle>> { self.retired@ }

    // The descriptor is live from the successful open through fstat and
    // every seek/read. Closing consumes this same owner on either outcome.
    pub(crate) open spec fn stream_bound(&self) -> bool {
        let end=self.actor();
        let n=end.history().len();
        if self.events().len()>1 && self.events()[1] matches FileEvent::Open(_,Ok(_)) {
            let fd=self.events()[1]->Open_1->Ok_0;
            let slot=fd as u32;
            &&& self.events().len()==4 && 0<=fd<=i32::MAX
            &&& n>=self.origin().1.history().len()+3
            &&& end.history()[n-3]==(input_call(self.origin().0,self.events()[1]->Open_0),Reply::Opened(fd as i32))
            &&& end.history()[n-2].0==stat_fd(self.origin().0,fd as i32)
            &&& end.history()[n-1].0==close_call(self.origin().0,fd as i32)
            &&& end.slots_at(n-2).contains_key(slot) && end.slots_at(n-2)==end.slots_at(n-1)
            &&& !current_slots(&end).contains_key(slot)
            &&& self.retired() matches Some(file) && file.on_owner(fd) &&
                self.events()[3]==FileEvent::Closed(fd,file.state())
        } else { self.events().len()<=2 && self.retired() is None }
    }

    // A full regular read releases its temporary slot, even on failure.
    // Every preexisting binding survives every intermediate Linux cut.
    pub(crate) open spec fn restored(&self) -> bool {
        let slots = current_slots(&self.origin().1);
        &&& restored_slots(&self.origin().1,&self.actor())
        &&& forall|i:int| 0 <= i < self.events().len() ==>
            (#[trigger] self.events()[i] matches FileEvent::Open(_,Ok(fd)) ==>
                0 <= fd <= i32::MAX && !slots.contains_key(fd as u32))
    }

    pub(crate) proof fn no_read(&self)
        requires self.events().len()==0,
        ensures self.restored(), self.actor()==self.origin().1,
    {}

    pub(crate) proof fn finish(&self,path:Seq<u8>,before:usize,after:usize,result:Result<Seq<u8>,Os<N>>)
        requires self.recorded(), read_budget::read_result::<Self>(self.events(),path,before,after,result),
        ensures self.restored(), self.stream_bound(),
    {
        let log = self.log@;
        let first = self.origin().1;
        let last = self.native;
        let slots = current_slots(&first);
        let abi = self.abi;
        let prior = predecessor(&first,&last,abi,log);
        if log.len() == 4 {
            let acquired = predecessor(&first,&prior,abi,log.drop_last());
            let inspected = predecessor(&first,&acquired,abi,log.drop_last().drop_last());
            predecessor(&first,&inspected,abi,log.drop_last().drop_last().drop_last());
            assert(last.history()[last.history().len()-3]==acquired.history().last());
            assert(last.slots_at(last.history().len()-2)==current_slots(&acquired));
            assert(last.slots_at(last.history().len()-1)==current_slots(&prior));
            self.retired@->Some_0.bind();
            assert(current_slots(&last) =~= slots);
            assert(slots.submap_of(current_slots(&acquired)));
        } else if log.len() == 2 {
            predecessor(&first,&prior,abi,log.drop_last());
        }
        assert forall|i:int| 0 <= i < log.len() implies
            (#[trigger] log[i] matches FileEvent::Open(_,Ok(fd)) ==>
                0 <= fd <= i32::MAX && !slots.contains_key(fd as u32)) by {
            assert(i==0 || i==1 || i==2 || i==3);
        }
    }

    spec fn closure(&self,event:Event<N>)->bool {
        match event {
            FileEvent::Closed(fd,state) => self.retired@ matches Some(file) &&
                file.witnessed() && file.handle()==fd && file.state()==state,
            _ => self.retired@ is None,
        }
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
        self.retired=Ghost(None);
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
        let owner=io_result::<N,_>(raw)?;
        let inner=self.native.stream();
        Ok(File {owner,initial:Ghost(inner),reservation_failed:Ghost(false),inner,observation:Ghost(ReadState::Open)})
    }

    fn stat(&mut self, file: &Self::File) -> Result<(Self::Metadata,bool),Self::Error> {
        let raw=entry_from_file(&mut self.native,self.abi,&file.owner);
        assert(entry_reply(raw,self.native.history().last().1));
        self.append(Ghost(*old(self)),Ghost(FileEvent::Stat(file.handle(),match raw {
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
    ensures final(io).origin()==old(io).origin(), final(io).recorded(), final(io).restored(), final(io).stream_bound(),
        crate::read_budget::read_result::<RegularInput<N>>(
        final(io).events(), path@, *old(remaining), *final(remaining),
        match r { Ok(bytes) => Ok(bytes@), Err(e) => Err(e) }),
{
    let result=include!(concat!(env!("RUST_RESPONSE_OPEN"), "/regular_entry.rs"));
    proof {
        io.finish(path@,*old(remaining),*remaining,match &result { Ok(bytes)=>Ok(bytes@),Err(e)=>Err(*e) });
    }
    result
}

}
