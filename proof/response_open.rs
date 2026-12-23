//! Refine the shared reader's file effects to the Linux adapter contract.

use crate::file_identity::{Entry, Version};
use crate::installed_open::{description, slot};
use crate::native_commit::{
    Call, Observations, Reply, allocated, borrowed, carrying_close, current_slots, finished,
    open_call, restored_slots, retains, unchanged_slots,
};
use crate::native_direct_output::{
    PathIo, close_call, entry_value, followed_entry, stat_at, stat_fd,
};
use crate::native_task::HOST;
use crate::read_budget::{self, ReadError, ReadOperation, ReadState};
use crate::regular_file::Stream;
use crate::std_wait::io_errno;
use std::fs::File;
use std::io;
use vstd::prelude::*;

verus! {

// A reused descriptor number alone cannot identify the stream. The
// installed File must name the description held in that slot at this cut.
pub(crate) open spec fn bound<N:PathIo>(actor:&N,file:&File) -> bool {
    slot(file)>=0 && borrowed(current_slots(actor),slot(file),description(file))
}

pub(crate) open spec fn input_call(path:Seq<u8>)->Call {
    open_call(HOST,path,0o2004400,0)
}

// Lookup, open, fstat and close already have a descriptor history.
// Keep the read boundary and what it cannot tell us: the consumed stream
// and the Rust error, whose OS number alone cannot identify the object.
pub(crate) struct RegularInput<N:PathIo> {
    pub(crate) storage:N,
    pub(crate) start:Ghost<N>,
    pub(crate) stream:Ghost<Option<Stream>>,
    pub(crate) error:Ghost<Option<io::Error>>,
}

impl<N:PathIo> RegularInput<N> {
    pub(crate) fn new(actor:N) -> (r:Self)
        ensures r.actor()==actor, r.unused(),
    {
        Self { storage:actor, start:Ghost(actor), stream:Ghost(None), error:Ghost(None) }
    }

    pub(crate) fn begin(&mut self)
        ensures final(self).actor()==old(self).actor(), final(self).unused(),
    {
        self.start = Ghost(self.storage);
        self.stream = Ghost(None);
        self.error = Ghost(None);
    }

    pub(crate) open spec fn actor(&self) -> N { self.storage }
    pub(crate) open spec fn origin(&self) -> N { self.start@ }
    pub(crate) open spec fn retired(&self) -> Option<Stream> { self.stream@ }
    pub(crate) open spec fn unused(&self) -> bool {
        self.actor()==self.origin() && self.retired() is None && self.error@ is None
    }

    pub(crate) open spec fn sample(&self) -> Option<Entry> {
        let seen = self.actor().history();
        match seen[seen.len()-2].1 {
            Reply::Metadata(m) if self.retired() is Some => Some(entry_value(m)),
            _ => None,
        }
    }

    // A regular path authorizes an open. Its metadata may differ from
    // the descriptor sample, which alone determines the version.
    pub(crate) open spec fn permitted(&self,path:Seq<u8>) -> bool {
        let i = self.origin().history().len() as int;
        let log = self.actor().history();
        &&& !path.contains(0u8) && log.len()>i
        &&& log[i].0==stat_at(HOST,-100i32,path,0)
        &&& log[i].1 matches Reply::Metadata(m) && entry_value(m).regular
    }

    pub(crate) open spec fn inspected(&self,path:Seq<u8>,owner:File) -> bool {
        let before=self.origin();
        let after=self.actor();
        let from=before.history().len() + 1;
        let log=after.history();
        let fd=slot(&owner);
        let request=input_call(path);
        let reply=Reply::Opened(fd);
        &&& self.retired() is None && retains(&before,&after)
        &&& self.permitted(path) && from+2 <= log.len()
        &&& finished(request,log.take(from as int),log.drop_last(),reply)
        &&& log[log.len()-2] == (request,reply)
        &&& log.last().0 == stat_fd(HOST,fd)
        &&& crate::native_metadata::sampled(current_slots(&after),log.last())
        &&& bound(&after,&owner) && current_slots(&after)[fd as u32].descriptor.close_on_exec
        &&& allocated(current_slots(&before),current_slots(&after),request,reply)
        &&& forall|i:int| before.history().len()<=i<log.len()-1 ==>
            #[trigger] after.slots_at(i)==current_slots(&before)
        &&& after.slots_at(log.len()-1)==current_slots(&after)
    }

    pub(crate) open spec fn handed_over(&self,path:Seq<u8>,file:File,info:Version) -> bool {
        &&& self.error@ is None && self.inspected(path,file)
        &&& self.actor().history().last().1 matches Reply::Metadata(s)
            && entry_value(s).regular && info==entry_value(s).version && info.sampled_length()==s.size
        &&& crate::native_metadata::describes(current_slots(&self.actor()),slot(&file),info.sampled_identity())
    }

    pub(crate) open spec fn closed(&self,path:Seq<u8>) -> bool {
        let before=self.origin();
        let end=self.actor();
        let log=end.history();
        let n=log.len();
        let fd=self.retired()->Some_0.handle() as i32;
        let request=input_call(path);
        &&& self.permitted(path) && n>=before.history().len()+4
        &&& finished(request,log.take(before.history().len() as int+1),log.drop_last().drop_last(),Reply::Opened(fd))
        &&& log[n-3]==(request,Reply::Opened(fd))
        &&& allocated(current_slots(&before),end.slots_at(n-2),request,Reply::Opened(fd))
        &&& crate::native_metadata::sampled(end.slots_at(n-2),log[n-2])
        &&& crate::native_commit::released(end.slots_at(n-1),current_slots(&end),fd,log.last().1)
        &&& forall|i:int| before.history().len()<=i<n-2 ==> #[trigger] end.slots_at(i)==current_slots(&before)
    }

    pub(crate) open spec fn stream_bound(&self) -> bool {
        let end=self.actor();
        let log=end.history();
        let n=log.len();
        self.retired() matches Some(file) ==> {
            let fd=slot(&file.initial);
            &&& file.on_owner(fd as int) && 0<=fd && n>=self.origin().history().len()+4
            &&& log[n-3].1==Reply::Opened(fd)
            &&& log[n-2].0==stat_fd(HOST,fd) && log[n-1].0==close_call(HOST,fd)
            &&& end.slots_at(n-2)==end.slots_at(n-1) && !current_slots(&end).contains_key(fd as u32)
            &&& borrowed(end.slots_at(n-2),fd,description(&file.owner))
            &&& self.sample() matches Some(info) ==> self.identifies(info.version.sampled_identity())
        }
    }

    pub(crate) open spec fn restored(&self) -> bool {
        &&& restored_slots(&self.origin(),&self.actor())
        &&& self.retired() matches Some(file) ==> slot(&file.initial)>=0 &&
            !current_slots(&self.origin()).contains_key(slot(&file.initial) as u32)
    }

    pub(crate) open spec fn refused(&self,path:Seq<u8>,e:ReadError) -> bool {
        let before = self.origin();
        let end = self.actor();
        let log = end.history();
        &&& self.restored() && self.stream_bound() && self.failure(path,e)
        &&& self.error@ == match e { ReadError::Io(_,cause) => Some(cause), _ => None }
        &&& match e {
            ReadError::PathNotRegular | ReadError::Io(ReadOperation::Lookup,_) =>
                self.retired() is None && unchanged_slots(&before,&end),
            ReadError::Io(ReadOperation::Open,_) => self.retired() is None && self.permitted(path)
                && unchanged_slots(&before,&end)
                && finished(input_call(path),log.take(before.history().len() as int+1),log,log.last().1),
            ReadError::OpenedNotRegular | ReadError::Io(ReadOperation::Metadata,_) =>
                self.closed(path) && (self.retired() matches Some(file) && file==Stream::unread(file.initial)),
            _ => false,
        }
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
        requires self.stream_bound(),read_budget::read_result(self,path,before,after,result),
            self.stable(image),
        ensures self.retired() matches Some(file) ==> file.accepted().is_prefix_of(image),
        match result {
            Ok(data) => data==image && before==after+image.len() &&
                (self.sample() matches Some(sample) && sample.regular &&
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
            read_budget::read_result(self,path,before,after,result),
            result matches Err(e) ==> self.failure(path,e),
        ensures self.budgeted(before,after,result,image),
    {
        self.stable_result(path,before,after,result,image);
        if let Some(file)=self.retired() { file.available_length(image); }
        let seen=self.actor().history();
        let from=self.origin().history().len() as int;
        if from<seen.len() { assert(seen.skip(from)[0]==seen[from]); }
    }

    // An admission errno belongs to its original call. In particular, a
    // close after a failed fstat cannot replace the fstat error.
    pub(crate) open spec fn failure(&self,path:Seq<u8>,cause:ReadError) -> bool {
        let start=self.origin();
        let seen=self.actor().history();
        let from=start.history().len() as int;
        let n=seen.len();
        match cause {
            ReadError::PathNotRegular => !path.contains(0u8) && n==from+1 &&
                seen[from].0==stat_at(HOST,-100i32,path,0) &&
                (seen[from].1 matches Reply::Metadata(s) && !entry_value(s).regular),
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

    // The last effect consumes the exact owner used by the probes and reads.
    pub(crate) proof fn finish_close(&self,live:&Self,path:Seq<u8>,stream:Stream)
        requires live.inspected(path,stream.initial), stream.on_owner(slot(&stream.initial) as int),
            self.retired()==Some(stream), self.origin()==live.origin(),
            self.actor().history()==live.actor().history().push((
                close_call(HOST,slot(&stream.owner)),self.actor().history().last().1)),
            carrying_close(&live.actor(),&self.actor(),slot(&stream.owner),self.actor().history().last().1),
        ensures self.closed(path), self.restored(), self.stream_bound(),
            self.actor().history()[self.actor().history().len()-2]==live.actor().history().last(),
    {
        let start=self.origin();
        let seen=self.actor();
        let log=seen.history();
        let n=log.len();
        let at=live.actor();
        assert(log.take(start.history().len() as int+1) =~= at.history().take(start.history().len() as int+1));
        assert(log.drop_last() =~= at.history());
        assert(log[n-2]==at.history().last());
        assert(log[n-3]==at.history()[n-3]);
        assert(seen.slots_at(n-2)==current_slots(&at));
        assert(current_slots(&seen) =~= current_slots(&start));
        assert(current_slots(&start).submap_of(current_slots(&at)));
    }

    pub(crate) proof fn finish(&self,path:Seq<u8>,before:usize,after:usize,result:Result<Seq<u8>,ReadError>)
        requires read_budget::read_result(self,path,before,after,result),
        ensures self.restored(), self.stream_bound(), result matches Err(e) ==> self.failure(path,e),
            forall|image:Seq<u8>| !path.contains(0u8) && #[trigger] self.available(image) ==>
                self.budgeted(before,after,result,image),
    {
        assert forall|image:Seq<u8>| !path.contains(0u8) && #[trigger] self.available(image) implies
            self.budgeted(before,after,result,image) by {
            self.progress(path,before,after,result,image);
        }
    }
}

pub(crate) fn read_regular<N: PathIo>(io: &mut RegularInput<N>, path: &[u8], remaining: &mut usize)
    -> (r: Result<Vec<u8>,ReadError>)
    requires old(io).unused(),
    ensures final(io).origin()==old(io).origin(), final(io).restored(), final(io).stream_bound(),
        r matches Err(e) ==> final(io).failure(path@,e),
        forall|image:Seq<u8>| !path@.contains(0u8) && #[trigger] final(io).available(image) ==>
            final(io).budgeted(*old(remaining),*final(remaining),match r { Ok(b)=>Ok(b@),Err(e)=>Err(e) },image),
        crate::read_budget::read_result(
        final(io), path@, *old(remaining), *final(remaining),
        match r { Ok(bytes) => Ok(bytes@), Err(e) => Err(e) }),
{
    let result=read_budget::regular(io,path,remaining);
    proof {
        io.finish(path@,*old(remaining),*remaining,match &result { Ok(bytes)=>Ok(bytes@),Err(e)=>Err(*e) });
    }
    result
}

}
