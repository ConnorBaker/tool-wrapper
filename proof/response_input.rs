//! Refine a regular response file's observations at the std/Linux boundary.

#[verus_verify]
#[path = "response_open.rs"]
pub(super) mod response_open;

use crate::installed_open::slot;
use std::{fs::File as NativeFile,os::fd::AsRawFd};
use crate::read_budget::{ReadOperation, ReadSource, ReadState};
use crate::response_diagnostic::IoDiagnostic;
use crate::response_take::{self, Transfer, collected, receipts, terminal_read_error};
use crate::transfers::libc::EINTR;
use vstd::prelude::*;

verus! {

broadcast use vstd::seq_lib::group_seq_properties;

pub(super) enum SeekFrom { Rewind, Measure }

impl SeekFrom {
    spec fn whence(self) -> i32 {
        match self { SeekFrom::Rewind => 0, SeekFrom::Measure => 2 }
    }
}

pub(super) struct Call<E> { pub(super) fd: i32, pub(super) offset: i64, pub(super) whence: i32, pub(super) reply: Result<i64, E> }

// The Linux File boundary records returning seek and read effects on the
// descriptor argument. Ownership stays with the caller throughout.
pub(super) trait Kernel {
    type Error: IoDiagnostic;

    spec fn seek_calls(&self) -> Seq<Call<Self::Error>>;
    spec fn read_calls(&self) -> Seq<Transfer<Self::Error>>;

    // File::seek or Seek::rewind issues a single seek and preserves errno.
    fn seek_file(&mut self, fd: i32, pos: SeekFrom) -> (r: Result<u64, Self::Error>)
        ensures old(self).read_calls()==final(self).read_calls(),
            seek_reply(old(self).seek_calls(),final(self).seek_calls(),fd,pos,r);

    // Linux File::take(limit).read_to_end preserves the seek log and
    // collects only the bytes of the consecutive reads it records.
    fn read_file_capped(&mut self, fd: i32, limit: u64) -> (r: Result<Vec<u8>, Self::Error>)
        ensures final(self).seek_calls()==old(self).seek_calls(),
            response_take::collection(old(self).read_calls(),final(self).read_calls(),
                fd,limit as int,match r { Ok(bytes)=>Ok(bytes@), Err(e)=>Err(e) });
}

pub(super) closed spec fn seek_reply<E: IoDiagnostic>(
    before: Seq<Call<E>>, after: Seq<Call<E>>, fd:i32, pos: SeekFrom, r: Result<u64,E>,
) -> bool {
    let reply = after.last().reply;
    &&& after == before.push(Call {
        fd, offset: 0, whence: pos.whence(), reply,
    })
    &&& match reply {
        Ok(at) => at >= 0 && r == Ok(at as u64) && (pos == SeekFrom::Rewind ==> at == 0),
        Err(e) => r == Err(e) && e.raw_errno() is Some,
    }
}

spec fn sought<K: Kernel>(before: &K, after: &K, fd:i32, pos: SeekFrom, r: Result<u64, K::Error>) -> bool {
    after.read_calls()==before.read_calls() &&
        seek_reply(before.seek_calls(),after.seek_calls(),fd,pos,r)
}

pub(super) struct File<K: Kernel> {
    owner: NativeFile,
    inner: K,
    initial: Ghost<K>,
    observation: Ghost<ReadState<K::Error>>,
}

impl<K: Kernel> File<K> {
    fn measure(&mut self) -> (r: Result<u64, K::Error>)
        ensures final(self).owner==old(self).owner, final(self).initial==old(self).initial,
            sought(&old(self).inner,&final(self).inner,slot(&final(self).owner),SeekFrom::Measure,r),
    {
        self.inner.seek_file(self.owner.as_raw_fd(),SeekFrom::Measure)
    }

    fn rewind_zero(&mut self) -> (r: Result<(), K::Error>)
        ensures final(self).owner==old(self).owner, final(self).initial==old(self).initial,
            sought(&old(self).inner,&final(self).inner,slot(&final(self).owner),SeekFrom::Rewind,
                match r { Ok(()) => Ok(0), Err(e) => Err(e) }),
    {
        self.inner.seek_file(self.owner.as_raw_fd(),SeekFrom::Rewind)?;
        Ok(())
    }

    spec fn received(&self,after:&Self,limit:int,answer:Result<Seq<u8>,K::Error>) -> bool {
        &&& self.owner==after.owner && self.initial==after.initial
        &&& self.inner.seek_calls()==after.inner.seek_calls()
        &&& after.collection(self.inner.read_calls(),limit,answer)
    }

    pub(crate) open spec fn collection(&self,prior:Seq<Transfer<K::Error>>,limit:int,
        answer:Result<Seq<u8>,K::Error>)->bool {
        response_take::collection(prior,self.endpoint().read_calls(),self.handle() as i32,limit,answer)
    }

    fn capped(&mut self, limit: u64) -> (r: Result<Vec<u8>, K::Error>)
        ensures old(self).received(final(self),limit as int,match r {Ok(bytes)=>Ok(bytes@),Err(e)=>Err(e)}),
    {
        self.inner.read_file_capped(self.owner.as_raw_fd(),limit)
    }
}

impl<K: Kernel> File<K> {
    pub(crate) closed spec fn endpoint(&self) -> K { self.inner }

    pub(crate) open spec fn allocation_failed(&self) -> bool {
        self.state() matches ReadState::Failed(ReadOperation::Read(_),e) && e.raw_errno() is None
    }

    // Only the suffix of the stream receipts belongs to this opening.
    pub(crate) open spec fn on_owner(&self,fd:int) -> bool {
        let seeks=self.endpoint().seek_calls();
        let reads=self.endpoint().read_calls();
        let cut=self.initial().seek_calls().len();
        let prior=self.initial().read_calls();
        let measured=|n:u64| cut<seeks.len() && n<=i64::MAX && seeks[cut as int].reply==Ok(n as i64);
        let ready=|n:u64| measured(n) && seeks.len()==cut+2 && seeks.last().reply==Ok(0i64);
        &&& self.handle()==fd && self.witnessed()
        &&& self.initial().seek_calls().is_prefix_of(seeks) && prior.is_prefix_of(reads)
        &&& forall|i:int| cut<=i<seeks.len() ==> {
            let q=#[trigger] seeks[i];
            &&& q.fd==fd && q.offset==0 && q.whence==if i==cut {2i32} else {0i32}
        }
        &&& cut<=seeks.len()<=cut+2
        &&& self.state() is Open <==> seeks.len()==cut
        &&& reads!=prior ==> seeks.len()==cut+2 && seeks.last().reply==Ok(0i64)
        &&& self.state() matches ReadState::AtEnd(n) ==> measured(n) && seeks.len()==cut+1 && reads==prior
        &&& self.state() matches ReadState::Rewound(n) ==> ready(n) && reads==prior
        &&& self.state() matches ReadState::Observed(n,bytes) ==> ready(n)
            && self.collection(prior,crate::read_budget::read_cap(n),Ok(bytes))
        &&& self.state() matches ReadState::Failed(op,e) ==> match op {
            ReadOperation::Measure => seeks.len()==cut+1 && seeks.last().reply==Err(e) &&
                reads==prior && e.raw_errno() is Some,
            ReadOperation::Rewind(n) => measured(n) && seeks.len()==cut+2
                && seeks.last().reply==Err(e) && reads==prior && e.raw_errno() is Some,
            ReadOperation::Read(n) => ready(n) && self.collection(prior,crate::read_budget::read_cap(n),Err(e)),
            _ => false,
        }
    }

    pub(crate) open spec fn stable(&self,image:Seq<u8>) -> bool {
        crate::response_take::stable(self.initial().read_calls(),self.endpoint().read_calls(),image)
    }

    // Constrain only replies to requests actually made on this opening.
    pub(crate) open spec fn available(&self,image:Seq<u8>) -> bool {
        let seeks=self.endpoint().seek_calls();
        let reads=self.endpoint().read_calls();
        &&& self.stable(image) && !self.allocation_failed()
        &&& forall|i:int| self.initial().seek_calls().len()<=i<seeks.len() ==> {
            let q=#[trigger] seeks[i];
            q.reply matches Ok(at) && (q.whence==2 ==> at==image.len())
        }
        &&& forall|i:int| self.initial().read_calls().len()<=i<reads.len() ==>
            (#[trigger] reads[i].reply matches Err(e) ==> e.raw_errno()==Some(EINTR))
    }

    pub(crate) proof fn available_length(&self,image:Seq<u8>)
        requires self.on_owner(self.handle()), self.available(image),
        ensures !(self.state() is Failed),
            self.state() matches ReadState::AtEnd(n) ==> n==image.len(),
            self.state() matches ReadState::Observed(n,_) ==> n==image.len(),
    {
        let cut=self.initial().seek_calls().len() as int;
        let seeks=self.endpoint().seek_calls();
        if cut<seeks.len() { assert(seeks[cut].reply->Ok_0==image.len()); }
        let reads=self.endpoint().read_calls();
        let prior=self.initial().read_calls().len();
        if prior<reads.len() {
            assert(reads[reads.len()-1].reply matches Err(e) ==> e.raw_errno()==Some(EINTR));
        }
        assert(terminal_read_error(prior,reads) is None);
    }

    pub(crate) open spec fn accepted(&self) -> Seq<u8> {
        collected(self.endpoint().read_calls()).skip(collected(self.initial().read_calls()).len() as int)
    }

    pub(crate) proof fn contents(&self,image:Seq<u8>)
        requires self.on_owner(self.handle()),self.stable(image),
        ensures self.accepted().is_prefix_of(image),
            self.state() matches ReadState::Observed(n,data) ==> data==self.accepted() &&
                data.len()==if n<image.len() { n+1 } else { image.len() as int },
    {
        let prior=self.initial().read_calls();
        let calls=self.endpoint().read_calls();
        reveal(receipts);
        crate::response_take::prefix(prior,calls,image,calls.len() as int);
        assert(calls.take(calls.len() as int) =~= calls);
        assert(self.accepted() =~= image.take(self.accepted().len() as int));
        if let ReadState::Observed(_,data)=self.state() {
            assert(data =~= self.accepted());
        }
    }

    pub(crate) proof fn bind(&self)
        requires self.witnessed(),
        ensures self.on_owner(self.handle()),
    {
        reveal(receipts);
        let initial=self.initial@.seek_calls();
        assert(self.inner.seek_calls().take(initial.len() as int) =~= initial);
    }

    spec fn rewound(&self, length:u64, result:Result<u64,K::Error>)->bool {
        exists|measured:K| #[trigger] sought(&self.initial@,&measured,slot(&self.owner),SeekFrom::Measure,Ok(length))
            && sought(&measured,&self.inner,slot(&self.owner),SeekFrom::Rewind,result)
    }

    spec fn streamed(&self, length:u64, result:Result<Seq<u8>,K::Error>)->bool {
        exists|ready:Self| #[trigger] ready.received(self,crate::read_budget::read_cap(length),result)
            && ready.rewound(length,Ok(0))
    }
}

impl<K: Kernel> ReadSource for File<K> {
    type Error = K::Error;
    type Initial=K;
    closed spec fn initial(&self)->K { self.initial@ }
    closed spec fn handle(&self) -> int { slot(&self.owner) as int }
    closed spec fn state(&self) -> ReadState<K::Error> { self.observation@ }

    closed spec fn witnessed(&self) -> bool {
        match self.state() {
            ReadState::Open => self.inner==self.initial@,
            ReadState::AtEnd(n) => sought(&self.initial@,&self.inner,slot(&self.owner),SeekFrom::Measure,Ok(n)),
            ReadState::Rewound(n) => self.rewound(n,Ok(0)),
            ReadState::Observed(n,bytes) => self.streamed(n,Ok(bytes)),
            ReadState::Failed(ReadOperation::Measure,e) =>
                sought(&self.initial@,&self.inner,slot(&self.owner),SeekFrom::Measure,Err(e)),
            ReadState::Failed(ReadOperation::Rewind(n),e) => self.rewound(n,Err(e)),
            ReadState::Failed(ReadOperation::Read(n),e) => self.streamed(n,Err(e)),
            _ => false,
        }
    }

    fn seek_end(&mut self) -> Result<u64, K::Error> {
        let result = self.measure();
        self.observation = Ghost(match &result {
            Ok(length) => ReadState::AtEnd(*length), Err(e) => ReadState::Failed(ReadOperation::Measure,*e),
        });
        result
    }

    fn rewind(&mut self) -> Result<(), K::Error> {
        let ghost length = self.state()->AtEnd_0;
        let result = self.rewind_zero();
        self.observation = Ghost(match &result {
            Ok(()) => ReadState::Rewound(length), Err(e) => ReadState::Failed(ReadOperation::Rewind(length),*e),
        });
        assert(sought(&self.initial@,&old(self).inner,slot(&self.owner),SeekFrom::Measure,Ok(length)));
        assert(sought(&old(self).inner,&self.inner,slot(&self.owner),SeekFrom::Rewind,match result {Ok(_)=>Ok(0),Err(e)=>Err(e)}));
        assert(self.rewound(length,match result {Ok(_)=>Ok(0),Err(e)=>Err(e)}));
        result
    }

    fn read_capped(&mut self, limit: u64) -> Result<Vec<u8>, K::Error> {
        let ghost length = self.state()->Rewound_0;
        let result = self.capped(limit);
        let ghost reply = match &result {Ok(bytes)=>Ok(bytes@),Err(e)=>Err(*e)};
        self.observation = Ghost(match &result {
            Ok(bytes) => ReadState::Observed(length, bytes@), Err(e) => ReadState::Failed(ReadOperation::Read(length),*e),
        });
        assert(self.inner.seek_calls()==old(self).inner.seek_calls());
        assert(self.initial==old(self).initial);
        reveal(receipts);
        assert(old(self).received(self,limit as int,reply));
        assert(self.streamed(length,reply));
        result
    }
}

}
