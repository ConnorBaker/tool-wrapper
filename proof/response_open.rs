//! Refine the regular-file path and descriptor checks to native observations.

use super::{File, Kernel};
use crate::file_identity::{Entry, Version};
use crate::native_commit::{
    Abi, Call, Observations, Reply, allocated, carrying_close, current_slots, finished, open_call,
    open_nonblocking, opening, restored_slots, retain, retains, unchanged_slots,
};
use crate::native_direct_output::{
    PathIo, close_call, drop_file, entry_follow, entry_from_file, entry_reply, entry_value,
    followed_entry, stat_fd,
};
use crate::read_budget::{
    self, FileEvent, ReadError, ReadOperation, ReadSource, ReadState, RegularFiles,
};
use crate::response_diagnostic::IoDiagnostic;
use vstd::prelude::*;

verus! {

mod flags {
    pub const RDONLY: u32 = 0;
    pub const NOCTTY: u32 = 0o400;
}

pub(crate) trait Namespace: PathIo {
    type Handle: Kernel;

    // An unconstrained source of returning stream calls, without ownership.
    fn stream(&self) -> Self::Handle;

    spec fn os_error(errno: i32) -> <Self::Handle as Kernel>::Error;
    fn from_raw_os_error(errno: i32) -> (e: <Self::Handle as Kernel>::Error)
        ensures e == Self::os_error(errno), e.raw_errno() == Some(errno);

}

pub(crate) type Os<N> = <<N as Namespace>::Handle as Kernel>::Error;

spec fn refused<N:Namespace,T>(r:Result<T,Os<N>>,errno:i32) -> bool {
    r == Err(N::os_error(errno)) && r->Err_0.raw_errno() == Some(errno)
}

fn io_result<N:Namespace,T>(raw:Result<T,i32>) -> (r:Result<T,Os<N>>)
    ensures match raw {
        Ok(value) => r == Ok(value),
        Err(errno) => refused::<N,_>(r,errno),
    },
{
    match raw {
        Ok(value) => Ok(value),
        Err(errno) => Err(include!(concat!(env!("RUST_RESPONSE_OPEN"), "/io_error.rs"))),
    }
}

spec fn status<N:Namespace,T>(raw:Result<Entry,i32>,result:Result<T,Os<N>>,project:spec_fn(Entry)->T) -> bool {
    match raw { Ok(info) => result==Ok(project(info)), Err(e) => refused::<N,_>(result,e) }
}

fn path_result<N:Namespace>(raw:Result<Entry,i32>) -> (r:Result<bool,Os<N>>)
    ensures status::<N,_>(raw,r,|info:Entry|info.regular),
{ include!(concat!(env!("RUST_RESPONSE_OPEN"), "/path_regular.rs")) }

fn opened_result<N:Namespace>(raw:Result<Entry,i32>) -> (r:Result<(Version,bool),Os<N>>)
    ensures status::<N,_>(raw,r,|info:Entry|(info.version,info.regular)),
{ include!(concat!(env!("RUST_RESPONSE_OPEN"), "/regular_stat.rs")) }

type Event<N> = FileEvent<Version,Os<N>>;

pub(crate) open spec fn input_call(abi:Abi,path:Seq<u8>)->Call {
    open_call(abi,path,0o2004400,0)
}

spec fn observed_path<N:Namespace>(before:&N,after:&N,abi:Abi,path:Seq<u8>,result:Result<bool,Os<N>>)->bool {
    let receipt=after.history().skip(before.history().len() as int);
    exists|raw:Result<Entry,i32>| #[trigger] followed_entry(abi,path,receipt,raw) &&
        status::<N,_>(raw,result,|info:Entry|info.regular)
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
                Reply::Error(e) => refused::<N,_>(result,e),
                _ => false,
            }
        },
        FileEvent::Stat(fd,result) => unchanged_slots(before,after) && 0<=fd<=i32::MAX &&
            seen==start.push((stat_fd(abi,fd as i32),reply)) &&
            crate::native_metadata::sampled::<N>(current_slots(before),seen.last()) &&
            exists|raw:Result<Entry,i32>| #[trigger] entry_reply(raw,reply) &&
                status::<N,_>(raw,result,|info:Entry|(info.version,info.regular)),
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
            &&& self.events()[2] matches FileEvent::Stat(_,Ok((info,_))) ==>
                crate::native_metadata::describes::<N>(end.slots_at(n-2),fd as i32,info.sampled_identity())
            &&& !current_slots(&end).contains_key(slot)
            &&& self.retired() matches Some(file) && file.on_owner(fd) &&
                self.events()[3]==FileEvent::Closed(fd,file.state())
        } else { self.events().len()<=2 && self.retired() is None }
    }

    // A stable stream constrains syscall replies, not the returned buffer.
    pub(crate) open spec fn stable(&self,image:Seq<u8>) -> bool {
        self.retired() matches Some(file) ==> file.stable(image)
    }

    pub(crate) open spec fn identifies(&self,id:crate::file_identity::FileIdentity) -> bool {
        let end=self.actor();
        self.retired() matches Some(file) && crate::native_metadata::describes::<N>(
            end.slots_at(end.history().len()-2),file.handle() as i32,id)
    }

    pub(crate) proof fn stable_result(&self,path:Seq<u8>,before:usize,after:usize,
        result:Result<Seq<u8>,ReadError<Os<N>>>,image:Seq<u8>)
        requires self.stream_bound(),read_budget::read_result::<Self>(self.events(),path,before,after,result),
            self.stable(image),
        ensures self.retired() matches Some(file) ==> file.accepted().is_prefix_of(image),
        match result {
            Ok(data) => data==image && before==after+image.len() &&
                (self.events()[2] matches FileEvent::Stat(_,Ok((sample,true))) &&
                    self.identifies(sample.sampled_identity())),
            Err(ReadError::LengthMismatch{measured,collected}) =>
                measured!=image.len() && before==after &&
                collected==if measured<image.len() {measured+1} else {image.len() as int},
            Err(_) => before==after,
        },
    {
        if let Some(file)=self.retired() {
            file.contents(image);
            if let Ok(data)=result {
                assert(data =~= image);
            }
        }
    }

    // Regular metadata, a successful or interrupted open, and a stable
    // readable stream. A late close error is immaterial to this result.
    pub(crate) open spec fn available(&self,image:Seq<u8>) -> bool {
        let seen=self.actor().history();
        &&& forall|i:int| self.origin().1.history().len()<=i<seen.len() ==> {
            let (request,reply)=#[trigger] seen[i];
            match request {
                Call::StatAt(..) | Call::StatFd(..) => reply matches Reply::Metadata(s) && entry_value(s).regular,
                Call::Open(..) => reply is Opened || reply==Reply::Error(crate::transfers::libc::EINTR),
                _ => true,
            }
        }
        &&& self.retired() matches Some(file) ==> file.available(image)
    }

    pub(crate) open spec fn budgeted(&self,before:usize,after:usize,
        result:Result<Seq<u8>,ReadError<Os<N>>>,image:Seq<u8>) -> bool {
        if image.len()<=before { result==Ok(image) && before==after+image.len() }
        else {
            &&& before==after
            &&& result matches Err(ReadError::TooLarge{measured,remaining}) && measured==image.len() && remaining==before
            &&& self.retired() matches Some(file) && file.state() is AtEnd &&
                file.endpoint().read_calls()==file.initial().read_calls() &&
                file.endpoint().seek_calls().len()==file.initial().seek_calls().len()+1
        }
    }

    proof fn progress(&self,path:Seq<u8>,before:usize,after:usize,
        result:Result<Seq<u8>,ReadError<Os<N>>>,image:Seq<u8>)
        requires !path.contains(0u8), self.available(image), self.stream_bound(), self.restored(),
            read_budget::read_result::<Self>(self.events(),path,before,after,result),
            result matches Err(e) ==> self.failure(path,e),
        ensures self.budgeted(before,after,result,image),
    {
        self.stable_result(path,before,after,result,image);
        if let Some(file)=self.retired() { file.available_length(image); }
        let seen=self.actor().history();
        let from=self.origin().1.history().len() as int;
        if from<seen.len() { assert(seen.skip(from)[0]==seen[from]); }
        if result matches Err(ReadError::PathNotRegular) {
            let info=choose|info:Entry| !info.regular &&
                #[trigger] followed_entry(self.origin().0,path,seen.skip(from),Ok(info));
            assert(info.regular);
        }
    }

    // An admission errno belongs to its original call. In particular, a
    // close after a failed fstat cannot replace the fstat error.
    pub(crate) open spec fn failure(&self,path:Seq<u8>,cause:ReadError<Os<N>>) -> bool {
        let (abi,start)=self.origin();
        let seen=self.actor().history();
        let from=start.history().len() as int;
        let n=seen.len();
        match cause {
            ReadError::PathNotRegular => exists|info:Entry| !info.regular &&
                #[trigger] followed_entry(abi,path,seen.skip(from),Ok(info)),
            ReadError::OpenedNotRegular => n>=from+2 &&
                (seen[n-2].1 matches Reply::Metadata(s) && !entry_value(s).regular),
            ReadError::Io(ReadOperation::Lookup,e) => e.raw_errno() matches Some(code)
                && followed_entry(abi,path,seen.skip(from),Err(code)),
            ReadError::Io(ReadOperation::Open,e) => e.raw_errno() matches Some(code)
                && code!=4 && n>from && seen.last()==(input_call(abi,path),Reply::Error(code)),
            ReadError::Io(ReadOperation::Metadata,e) => e.raw_errno() matches Some(code)
                && n>=from+2 && seen[n-2].1==Reply::Error(code),
            ReadError::Io(op,e) => self.retired() matches Some(f) && f.state()==ReadState::Failed(op,e),
            ReadError::TooLarge{measured,..} => self.retired() matches Some(f) && f.state()==ReadState::AtEnd(measured),
            ReadError::LengthMismatch{measured,collected} => self.retired() matches Some(f)
                && (f.state() matches ReadState::Observed(n,bytes) && n==measured && bytes.len()==collected),
        }
    }

    // A successful open moves one fresh owner to the caller. The second
    // stat supplies its version, even if the path was rebound after lookup.
    pub(crate) open spec fn handed_over(&self,path:Seq<u8>,fd:int,info:Version) -> bool {
        let (abi,start)=self.origin();
        let end=self.actor();
        let n=end.history().len();
        let call=input_call(abi,path);
        let reply=Reply::Opened(fd as i32);
        &&& 0<=fd<=i32::MAX && self.retired() is None
        &&& retains(&start,&end) && n>=start.history().len()+2
        &&& end.history()[n-2]==(call,reply)
        &&& end.history()[n-1].0==stat_fd(abi,fd as i32)
        &&& end.history()[n-1].1 matches Reply::Metadata(s)
            && entry_value(s).regular && info==entry_value(s).version
            && info.sampled_length()==s.size
        &&& crate::native_metadata::describes::<N>(current_slots(&end),fd as i32,info.sampled_identity())
        &&& forall|i:int| start.history().len()<=i<n-1 ==>
            #[trigger] end.slots_at(i)==current_slots(&start)
        &&& end.slots_at(n-1)==current_slots(&end)
        &&& allocated(current_slots(&start),current_slots(&end),call,reply)
        &&& current_slots(&end)[fd as u32].descriptor.close_on_exec
    }

    pub(crate) proof fn finish_open(&self,path:Seq<u8>,result:Result<(int,Version),ReadError<Os<N>>>)
        requires self.recorded(), read_budget::opened::<Self>(self.events(),path,result),
        ensures match result {
            Ok((fd,info)) => self.handed_over(path,fd,info),
            Err(e) => self.restored() && self.stream_bound() && self.failure(path,e),
        },
    {
        if let Err(e)=result {
            self.finish(path,0,0,Err(e));
        } else {
            let log=self.log@;
            let first=self.origin().1;
            let last=self.native;
            let abi=self.abi;
            let acquired=predecessor(&first,&last,abi,log);
            let inspected=predecessor(&first,&acquired,abi,log.drop_last());
            predecessor(&first,&inspected,abi,log.drop_last().drop_last());
            assert(last.history()[last.history().len()-2]==acquired.history().last());
            assert(last.slots_at(last.history().len()-1)==current_slots(&acquired));
            let extra=if abi is Arm {0o400000u32} else {0o100000u32};
            assert(((0o2004400u32 | extra) & 0o2000000u32) != 0) by (bit_vector);
            assert(input_call(abi,path)->Open_3 & 0o2000000u32 != 0);
        }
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

    pub(crate) proof fn finish(&self,path:Seq<u8>,before:usize,after:usize,result:Result<Seq<u8>,ReadError<Os<N>>>)
        requires self.recorded(), read_budget::read_result::<Self>(self.events(),path,before,after,result),
        ensures self.restored(), self.stream_bound(), result matches Err(e) ==> self.failure(path,e),
            forall|image:Seq<u8>| !path.contains(0u8) && #[trigger] self.available(image) ==>
                self.budgeted(before,after,result,image),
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
            assert(last.history()[last.history().len()-2]==prior.history().last());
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
        assert forall|image:Seq<u8>| !path.contains(0u8) && #[trigger] self.available(image) implies
            self.budgeted(before,after,result,image) by {
            self.progress(path,before,after,result,image);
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
    fn path_regular(&mut self, path: &[u8]) -> Result<bool, Self::Error> {
        self.retired=Ghost(None);
        let raw=entry_follow(&mut self.native,self.abi,path);
        assert(followed_entry(self.abi,path@,self.native.history().skip(old(self).native.history().len() as int),raw));
        let result=path_result::<N>(raw);
        let ghost event=FileEvent::Path(path@,result);
        assert(observed_path(&old(self).native,&self.native,self.abi,path@,result));
        self.append(Ghost(*old(self)),Ghost(event));
        result
    }

    fn open(&mut self, path: &[u8]) -> Result<Self::File, Self::Error> {
        proof {
            assert(!path@.contains(0u8));
            assert((flags::RDONLY | flags::NOCTTY) == 0o400u32) by (bit_vector);
            assert((0o400u32 | 0o2004000u32) == 0o2004400u32) by (bit_vector);
        }
        let raw=include!(concat!(env!("RUST_RESPONSE_OPEN"), "/open_regular.rs"));
        let opened=io_result::<N,_>(raw);
        let ghost event=FileEvent::Open(path@,match &opened {Ok(f)=>Ok(f.descriptor as int),Err(e)=>Err(*e)});
        self.append(Ghost(*old(self)),Ghost(event));
        let owner=opened?;
        let inner=self.native.stream();
        Ok(File {owner,initial:Ghost(inner),reservation_failed:Ghost(false),inner,observation:Ghost(ReadState::Open)})
    }

    fn stat(&mut self, file: &Self::File) -> Result<(Self::Metadata,bool),Self::Error> {
        let raw=entry_from_file(&mut self.native,self.abi,&file.owner);
        assert(entry_reply(raw,self.native.history().last().1));
        let result=opened_result::<N>(raw);
        self.append(Ghost(*old(self)),Ghost(FileEvent::Stat(file.handle(),result)));
        result
    }

    fn close(&mut self,file:Self::File) {
        let ghost event=FileEvent::Closed(file.handle(),file.state());
        self.retired=Ghost(Some(file));
        include!(concat!(env!("RUST_RESPONSE_OPEN"), "/regular_close.rs"));
        self.append(Ghost(*old(self)),Ghost(event));
    }

}


pub(crate) fn read_regular<N: Namespace>(io: &mut RegularInput<N>, path: &[u8], remaining: &mut usize)
    -> (r: Result<Vec<u8>,ReadError<Os<N>>>)
    requires old(io).events().len() == 0,
    ensures final(io).origin()==old(io).origin(), final(io).recorded(), final(io).restored(), final(io).stream_bound(),
        r matches Err(e) ==> final(io).failure(path@,e),
        forall|image:Seq<u8>| !path@.contains(0u8) && #[trigger] final(io).available(image) ==>
            final(io).budgeted(*old(remaining),*final(remaining),match r { Ok(b)=>Ok(b@),Err(e)=>Err(e) },image),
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
