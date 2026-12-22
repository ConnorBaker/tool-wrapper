//! Refine the shared reader's file effects to the Linux adapter contract.

use crate::file_identity::StatusSource;
use crate::file_identity::{Entry, Version};
use crate::installed_open::{self as native, State, convert, description, slot};
use crate::native_commit::{
    Call, Observations, Reply, allocated, borrowed, carrying_close, current_slots, finished,
    open_call, opening, restored_slots, retain, retains, unchanged_slots,
};
use crate::native_direct_output::{
    PathIo, close_call, entry_reply, entry_value, followed_entry, stat_fd,
};
use crate::native_publication_io::installed_files::{allocating, follows, stable, trace_agrees};
use crate::native_task::HOST;
use crate::read_budget::{self, FileEvent, ReadError, ReadOperation, ReadState};
use crate::regular_file::Stream;
use crate::std_wait::io_errno;
use std::fs::File;
use std::io;
use vstd::prelude::*;

verus! {

spec fn preserves_errno<T>(reply:io::Result<T>) -> bool {
    reply matches Err(e) ==> io_errno(&e) is Some
}

// A reused descriptor number alone cannot identify the stream. The
// installed File must name the description held in that slot at this cut.
pub(crate) open spec fn bound<N:PathIo>(actor:&N,file:&File) -> bool {
    slot(file)>=0 && borrowed(current_slots(actor),slot(file),description(file))
}

pub(crate) open spec fn input_call(path:Seq<u8>)->Call {
    open_call(HOST,path,0o2004400,0)
}

// Each operation accounts for exactly the intervening native calls.
// A retry is part of the same open and has no separate public event.
pub(crate) closed spec fn checked<N:PathIo>(before:&N,after:&N,event:FileEvent) -> bool {
    let start=before.history();
    let seen=after.history();
    let reply=seen.last().1;
    match event {
        FileEvent::Path(path,result) => unchanged_slots(before,after) && start.is_prefix_of(seen) &&
            preserves_errno(result) && followed_entry(HOST,path,seen.skip(start.len() as int),convert(result)),
        FileEvent::Open(path,result) => {
            let call=input_call(path);
            &&& !path.contains(0u8) && finished(call,start,seen,reply) && opening(before,after,call,reply)
            &&& preserves_errno(result) && native::open_reply(convert(result))==reply
            &&& result matches Ok(file) ==> bound(after,&file)
        },
        FileEvent::Stat(file,result) => unchanged_slots(before,after) && bound(before,&file) &&
            seen==start.push((stat_fd(HOST,slot(&file)),reply)) &&
            crate::native_metadata::sampled(current_slots(before),seen.last()) &&
            preserves_errno(result) && entry_reply(convert(result),reply),
        FileEvent::Closed(stream) => {
            let fd=slot(&stream.owner);
            &&& stream.on_owner(fd as int) && bound(before,&stream.owner)
            &&& seen==start.push((close_call(HOST,fd),reply)) && carrying_close(before,after,fd,reply)
        },
    }
}

spec fn run<N:PathIo>(before:&N,after:&N,log:Seq<FileEvent>) -> bool
    decreases log.len(),
{
    if log.len()==0 { *after==*before } else {
        exists|mid:N| #[trigger] checked(&mid,after,log.last()) && run(before,&mid,log.drop_last())
    }
}

proof fn predecessor<N:PathIo>(start:&N,end:&N,log:Seq<FileEvent>) -> (prior:N)
    requires run(start,end,log), log.len() > 0,
    ensures checked(&prior,end,log.last()), run(start,&prior,log.drop_last()),
        log.len() == 1 ==> prior == *start,
{
    reveal_with_fuel(run,2);
    choose|mid:N| #[trigger] checked(&mid,end,log.last()) && run(start,&mid,log.drop_last())
}

pub(crate) struct RegularInput<N:PathIo> {
    pub(crate) storage:N,
    pub(crate) start:Ghost<N>,
    pub(crate) log:Ghost<Seq<FileEvent>>,
}

impl<N: PathIo> RegularInput<N> {
    pub(crate) open spec fn actor(&self) -> N { self.storage }

    pub(crate) fn new(actor:N) -> (r:Self)
        ensures r.actor()==actor, r.events().len()==0, r.stream_bound(), r.origin()==actor,
    {
        Self { storage:actor, start:Ghost(actor), log:Ghost(Seq::empty()) }
    }

    // Only the observations of the last read are local. The descriptor
    // history continues across loads, callback returns and staging.
    pub(crate) fn begin(&mut self)
        ensures final(self).actor()==old(self).actor(), final(self).events().len()==0,
            final(self).stream_bound(), final(self).origin()==old(self).actor(),
    {
        self.log=Ghost(Seq::empty());
    }

    pub(crate) closed spec fn origin(&self) -> N {
        if self.log@.len()==0 {self.actor()} else {self.start@}
    }

    pub(crate) closed spec fn recorded(&self) -> bool {
        retains(&self.origin(),&self.actor()) && run(&self.origin(),&self.actor(),self.log@)
    }

    pub(crate) closed spec fn events(&self) -> Seq<FileEvent> { self.log@ }

    pub(crate) closed spec fn retired(&self) -> Option<Stream> {
        if self.events().len()>0 && self.events().last() is Closed {
            Some(self.events().last()->Closed_0)
        } else { None }
    }

    // The descriptor is live from the successful open through fstat and
    // every seek/read. Closing consumes this same owner on either outcome.
    pub(crate) open spec fn stream_bound(&self) -> bool {
        let end=self.actor();
        let n=end.history().len();
        if self.events().len()>1 && self.events()[1] matches FileEvent::Open(_,Ok(_)) {
            let owner=self.events()[1]->Open_1->Ok_0;
            let fd=slot(&owner);
            let slot=fd as u32;
            &&& self.events().len()==4 && 0<=fd<=i32::MAX
            &&& n>=self.origin().history().len()+3
            &&& end.history()[n-3]==(input_call(self.events()[1]->Open_0),Reply::Opened(fd as i32))
            &&& end.history()[n-2].0==stat_fd(HOST,fd as i32)
            &&& end.history()[n-1].0==close_call(HOST,fd as i32)
            &&& end.slots_at(n-2).contains_key(slot) && end.slots_at(n-2)==end.slots_at(n-1)
            &&& self.events()[2] matches FileEvent::Stat(_,Ok(info)) ==>
                crate::native_metadata::describes(end.slots_at(n-2),fd as i32,info.version.sampled_identity())
            &&& !current_slots(&end).contains_key(slot)
            &&& self.retired() matches Some(file) && file.initial==owner && file.on_owner(fd as int) &&
                borrowed(end.slots_at(n-2),fd,description(&file.owner))
        } else { self.events().len()<=2 && self.retired() is None }
    }

    // A stable stream constrains syscall replies, not the returned buffer.
    pub(crate) open spec fn stable(&self,image:Seq<u8>) -> bool {
        self.retired() matches Some(file) ==> file.stable(image)
    }

    pub(crate) open spec fn identifies(&self,id:crate::file_identity::FileIdentity) -> bool {
        let end=self.actor();
        self.retired() matches Some(file) && crate::native_metadata::describes(
            end.slots_at(end.history().len()-2),file.handle() as i32,id)
    }

    pub(crate) proof fn stable_result(&self,path:Seq<u8>,before:usize,after:usize,
        result:Result<Seq<u8>,ReadError>,image:Seq<u8>)
        requires self.stream_bound(),read_budget::read_result(self.events(),path,before,after,result),
            self.stable(image),
        ensures self.retired() matches Some(file) ==> file.accepted().is_prefix_of(image),
        match result {
            Ok(data) => data==image && before==after+image.len() &&
                (self.events()[2] matches FileEvent::Stat(_,Ok(sample)) && sample.regular &&
                    self.identifies(sample.version.sampled_identity())),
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
        &&& forall|i:int| self.origin().history().len()<=i<seen.len() ==> {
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
        result:Result<Seq<u8>,ReadError>,image:Seq<u8>) -> bool {
        if image.len()<=before { result==Ok(image) && before==after+image.len() }
        else {
            &&& before==after
            &&& result matches Err(ReadError::TooLarge{measured,remaining}) && measured==image.len() && remaining==before
            &&& self.retired() matches Some(file) && file.state() is AtEnd &&
                file.reads().len()==0 && file.seeks().len()==1
        }
    }

    proof fn progress(&self,path:Seq<u8>,before:usize,after:usize,
        result:Result<Seq<u8>,ReadError>,image:Seq<u8>)
        requires !path.contains(0u8), self.available(image), self.stream_bound(), self.restored(),
            read_budget::read_result(self.events(),path,before,after,result),
            result matches Err(e) ==> self.failure(path,e),
        ensures self.budgeted(before,after,result,image),
    {
        self.stable_result(path,before,after,result,image);
        if let Some(file)=self.retired() { file.available_length(image); }
        let seen=self.actor().history();
        let from=self.origin().history().len() as int;
        if from<seen.len() { assert(seen.skip(from)[0]==seen[from]); }
        if result matches Err(ReadError::PathNotRegular) {
            let info=choose|info:Entry| !info.regular &&
                #[trigger] followed_entry(HOST,path,seen.skip(from),Ok(info));
            assert(info.regular);
        }
    }

    // An admission errno belongs to its original call. In particular, a
    // close after a failed fstat cannot replace the fstat error.
    pub(crate) open spec fn failure(&self,path:Seq<u8>,cause:ReadError) -> bool {
        let start=self.origin();
        let seen=self.actor().history();
        let from=start.history().len() as int;
        let n=seen.len();
        match cause {
            ReadError::PathNotRegular => exists|info:Entry| !info.regular &&
                #[trigger] followed_entry(HOST,path,seen.skip(from),Ok(info)),
            ReadError::OpenedNotRegular => n>=from+2 &&
                (seen[n-2].1 matches Reply::Metadata(s) && !entry_value(s).regular),
            ReadError::Io(ReadOperation::Lookup,e) => io_errno(&e) matches Some(code)
                && followed_entry(HOST,path,seen.skip(from),Err(code)),
            ReadError::Io(ReadOperation::Open,e) => io_errno(&e) matches Some(code)
                && code!=4 && n>from && seen.last()==(input_call(path),Reply::Error(code)),
            ReadError::Io(ReadOperation::Metadata,e) => io_errno(&e) matches Some(code)
                && n>=from+2 && seen[n-2].1==Reply::Error(code),
            ReadError::Io(op,e) => self.retired() matches Some(f) && f.state()==ReadState::Failed(op,e),
            ReadError::TooLarge{measured,..} => self.retired() matches Some(f) && f.state()==ReadState::AtEnd(measured),
            ReadError::LengthMismatch{measured,collected} => self.retired() matches Some(f)
                && (f.state() matches ReadState::Observed(n,bytes) && n==measured && bytes.len()==collected),
        }
    }

    // A successful open moves one fresh owner to the caller. The second
    // stat supplies its version, even if the path was rebound after lookup.
    pub(crate) open spec fn handed_over(&self,path:Seq<u8>,file:File,info:Version) -> bool {
        let fd=slot(&file);
        let start=self.origin();
        let end=self.actor();
        let n=end.history().len();
        let call=input_call(path);
        let reply=Reply::Opened(fd as i32);
        &&& bound(&end,&file) && self.retired() is None
        &&& retains(&start,&end) && n>=start.history().len()+2
        &&& end.history()[n-2]==(call,reply)
        &&& end.history()[n-1].0==stat_fd(HOST,fd as i32)
        &&& end.history()[n-1].1 matches Reply::Metadata(s)
            && entry_value(s).regular && info==entry_value(s).version
            && info.sampled_length()==s.size
        &&& crate::native_metadata::describes(current_slots(&end),fd as i32,info.sampled_identity())
        &&& forall|i:int| start.history().len()<=i<n-1 ==>
            #[trigger] end.slots_at(i)==current_slots(&start)
        &&& end.slots_at(n-1)==current_slots(&end)
        &&& allocated(current_slots(&start),current_slots(&end),call,reply)
        &&& current_slots(&end)[fd as u32].descriptor.close_on_exec
    }

    pub(crate) proof fn finish_open(&self,path:Seq<u8>,result:read_budget::OpenResult)
        requires self.recorded(), read_budget::opened(self.events(),path,result),
        ensures match result {
            Ok((file,info)) => self.handed_over(path,file,info),
            Err(e) => self.restored() && self.stream_bound() && self.failure(path,e),
        },
    {
        if let Err(e)=result {
            self.finish(path,0,0,Err(e));
        } else {
            let log=self.log@;
            let first=self.origin();
            let last=self.actor();
            let acquired=predecessor(&first,&last,log);
            let inspected=predecessor(&first,&acquired,log.drop_last());
            predecessor(&first,&inspected,log.drop_last().drop_last());
            assert(last.history()[last.history().len()-2]==acquired.history().last());
            assert(last.slots_at(last.history().len()-1)==current_slots(&acquired));
            let extra=if HOST is Arm {0o400000u32} else {0o100000u32};
            assert(((0o2004400u32 | extra) & 0o2000000u32) != 0) by (bit_vector);
            assert(input_call(path)->Open_3 & 0o2000000u32 != 0);
        }
    }

    // A full regular read releases its temporary slot, even on failure.
    // Every preexisting binding survives every intermediate Linux cut.
    pub(crate) open spec fn restored(&self) -> bool {
        let slots = current_slots(&self.origin());
        &&& restored_slots(&self.origin(),&self.actor())
        &&& forall|i:int| 0 <= i < self.events().len() ==>
            (#[trigger] self.events()[i] matches FileEvent::Open(_,Ok(file)) ==>
                slot(&file)>=0 && !slots.contains_key(slot(&file) as u32))
    }

    pub(crate) proof fn no_read(&self)
        requires self.events().len()==0,
        ensures self.restored(), self.actor()==self.origin(),
    {}

    pub(crate) proof fn finish(&self,path:Seq<u8>,before:usize,after:usize,result:Result<Seq<u8>,ReadError>)
        requires self.recorded(), read_budget::read_result(self.events(),path,before,after,result),
        ensures self.restored(), self.stream_bound(), result matches Err(e) ==> self.failure(path,e),
            forall|image:Seq<u8>| !path.contains(0u8) && #[trigger] self.available(image) ==>
                self.budgeted(before,after,result,image),
    {
        let log = self.log@;
        let first = self.origin();
        let last = self.actor();
        let slots = current_slots(&first);
        let prior = predecessor(&first,&last,log);
        if log.len() == 4 {
            let acquired = predecessor(&first,&prior,log.drop_last());
            let inspected = predecessor(&first,&acquired,log.drop_last().drop_last());
            predecessor(&first,&inspected,log.drop_last().drop_last().drop_last());
            assert(last.history()[last.history().len()-3]==acquired.history().last());
            assert(last.history()[last.history().len()-2]==prior.history().last());
            assert(last.slots_at(last.history().len()-2)==current_slots(&acquired));
            assert(last.slots_at(last.history().len()-1)==current_slots(&prior));
            assert(current_slots(&last) =~= slots);
            assert(slots.submap_of(current_slots(&acquired)));
        } else if log.len() == 2 {
            predecessor(&first,&prior,log.drop_last());
        }
        assert forall|i:int| 0 <= i < log.len() implies
            (#[trigger] log[i] matches FileEvent::Open(_,Ok(file)) ==>
                slot(&file)>=0 && !slots.contains_key(slot(&file) as u32)) by {
            assert(i==0 || i==1 || i==2 || i==3);
        }
        assert forall|image:Seq<u8>| !path.contains(0u8) && #[trigger] self.available(image) implies
            self.budgeted(before,after,result,image) by {
            self.progress(path,before,after,result,image);
        }
    }

    pub(crate) fn append(&mut self,Ghost(before):Ghost<Self>,Ghost(event):Ghost<FileEvent>)
        requires before.events().len()==0 || before.recorded(), checked(&before.actor(),&old(self).actor(),event),
        ensures final(self).actor()==old(self).actor(), final(self).events()==before.events().push(event),
            final(self).origin()==before.origin(), final(self).recorded(),
    {
        self.start=Ghost(before.origin());
        assert(self.actor().history().take(before.actor().history().len() as int) =~= before.actor().history());
        proof { retain(&self.start@,&before.actor(),&self.actor()); }
        self.log=Ghost(before.log@.push(event));
        assert(self.log@.drop_last() =~= before.log@);
        assert(run(&self.start@,&before.actor(),before.log@));
        assert(checked(&before.actor(),&self.actor(),self.log@.last()));
        reveal_with_fuel(run,2);
        assert(run(&self.start@,&self.actor(),self.log@));
    }
}

pub(crate) proof fn looked_up<N:PathIo>(before:&N,after:&N,first:State,last:State,
    reply:io::Result<Entry>,bytes:&[u8]) -> (r:FileEvent)
    requires trace_agrees(before,first), trace_agrees(after,last),
        native::stable_slots(first,last), reply matches Err(e) ==> io_errno(&e) is Some,
        StatusSource::Path(None,bytes,true).recorded(first.1.last(),first.0,last.0,convert(reply)),
    ensures checked(before,after,r),
        reply is Ok ==> !bytes@.contains(0u8),
        r == FileEvent::Path(bytes@,reply),
{
    stable(before,after,first,last);
    let path=bytes@;
    assert(StatusSource::Path(None,bytes,true).recorded(first.1.last(),first.0,last.0,convert(reply)));
    let receipt=after.history().skip(before.history().len() as int);
    if !path.contains(0u8) { assert(receipt =~= seq![after.history().last()]); }
    assert(followed_entry(HOST,path,receipt,convert(reply)));
    FileEvent::Path(path,reply)
}

pub(crate) proof fn acquired<N:PathIo>(before:&N,after:&N,first:State,last:State,
    reply:io::Result<File>,path:Seq<u8>) -> (r:FileEvent)
    requires trace_agrees(before,first), trace_agrees(after,last),
        !path.contains(0u8), reply matches Err(e) ==> io_errno(&e) is Some,
        native::opened(path,input_call(path),first,last,convert(reply)),
    ensures checked(before,after,r),
        reply matches Ok(file) ==> bound(after,&file),
        r == FileEvent::Open(path,reply),
{
    allocating(before,after,first,last);
    FileEvent::Open(path,reply)
}

pub(crate) proof fn inspected<N:PathIo>(before:&N,after:&N,first:State,last:State,
    reply:io::Result<Entry>,file:&File) -> (r:FileEvent)
    requires trace_agrees(before,first), trace_agrees(after,last),
        native::stable_slots(first,last), reply matches Err(e) ==> io_errno(&e) is Some,
        bound(before,file), StatusSource::Descriptor(file).recorded(first.1.last(),first.0,last.0,convert(reply)),
    ensures checked(before,after,r),
        bound(after,file),
        r == FileEvent::Stat(*file,reply),
{
    stable(before,after,first,last);
    assert(first.1.last()==current_slots(before));
    assert(entry_reply(convert(reply),after.history().last().1));
    FileEvent::Stat(*file,reply)
}

pub(crate) proof fn closed<N:PathIo>(before:&N,after:&N,first:State,last:State,
    reply:(),file:Stream) -> (r:FileEvent)
    requires trace_agrees(before,first), trace_agrees(after,last),
        native::preserves(first,last), bound(before,&file.owner), file.on_owner(file.handle()),
        last.0 == first.0.push((close_call(HOST,slot(&file.owner)),last.0.last().1)),
        crate::native_commit::released(first.1.last(),last.1.last(),slot(&file.owner),last.0.last().1),
    ensures checked(before,after,r), r==FileEvent::Closed(file),
{
    follows(before,after,first,last);
    assert(after.slots_at(after.history().len()-1)==current_slots(before));
    FileEvent::Closed(file)
}

pub(crate) fn read_regular<N: PathIo>(io: &mut RegularInput<N>, path: &[u8], remaining: &mut usize)
    -> (r: Result<Vec<u8>,ReadError>)
    requires old(io).events().len() == 0,
    ensures final(io).origin()==old(io).origin(), final(io).recorded(), final(io).restored(), final(io).stream_bound(),
        r matches Err(e) ==> final(io).failure(path@,e),
        forall|image:Seq<u8>| !path@.contains(0u8) && #[trigger] final(io).available(image) ==>
            final(io).budgeted(*old(remaining),*final(remaining),match r { Ok(b)=>Ok(b@),Err(e)=>Err(e) },image),
        crate::read_budget::read_result(
        final(io).events(), path@, *old(remaining), *final(remaining),
        match r { Ok(bytes) => Ok(bytes@), Err(e) => Err(e) }),
{
    let result=read_budget::regular(io,path,remaining);
    proof {
        io.finish(path@,*old(remaining),*remaining,match &result { Ok(bytes)=>Ok(bytes@),Err(e)=>Err(*e) });
    }
    result
}

}
