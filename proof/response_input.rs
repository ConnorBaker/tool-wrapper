//! Refine a regular response file's observations at the pinned std/Linux boundary.

#[verus_verify]
#[path = "response_open.rs"]
pub(super) mod response_open;

use crate::native_commit::File as NativeFile;
use crate::read_budget::{ReadOperation, ReadSource, ReadState};
use crate::response_diagnostic::{Category, IoDiagnostic};
use crate::response_take::{
    Buffer, Cursor, Reader, Transfer, collected, pending, reached_eof, read_to_end_capped,
    receipts, reservation, terminal_read_error,
};
use crate::transfers::{READ_LIMIT, libc::EINTR};
use vstd::prelude::*;

verus! {
broadcast use vstd::seq_lib::group_seq_properties;

mod libc {
    pub(super) use crate::transfers::libc::EINTR;
    pub const SEEK_SET: i32 = 0;
    pub const SEEK_CUR: i32 = 1;
    pub const SEEK_END: i32 = 2;
}

#[allow(dead_code)]
enum SeekFrom { Start(u64), End(i64), Current(i64) }

impl SeekFrom {
    spec fn offset(self) -> i64 {
        match self {
            SeekFrom::Start(offset) => #[verifier::truncate] (offset as i64),
            SeekFrom::End(offset) | SeekFrom::Current(offset) => offset,
        }
    }

    spec fn whence(self) -> i32 {
        match self { SeekFrom::Start(_) => 0, SeekFrom::Current(_) => 1, SeekFrom::End(_) => 2 }
    }
}

pub(super) struct Call<E> { pub(super) fd: i32, pub(super) offset: i64, pub(super) whence: i32, pub(super) reply: Result<i64, E> }

// The stream context supplies only the outcomes of calls made on the
// descriptor argument. The File owns the descriptor throughout the read.
pub(super) trait Kernel {
    type Error: IoDiagnostic;
    type Storage: Buffer;

    spec fn seek_calls(&self) -> Seq<Call<Self::Error>>;
    spec fn read_calls(&self) -> Seq<Transfer<Self::Error>>;
    spec fn errno_reads(&self) -> nat;
    // Finite consecutive EINTR replies at this read position.
    spec fn interruptions_left(&self) -> nat;
    spec fn pending_errno(&self) -> Option<Self::Error>;

    fn lseek64(&mut self, fd: i32, offset: i64, whence: i32) -> (raw: i64)
        ensures
            final(self).errno_reads() == old(self).errno_reads(),
            final(self).read_calls() == old(self).read_calls(),
            final(self).seek_calls() == old(self).seek_calls().push(Call {
                fd, offset, whence, reply: final(self).seek_calls().last().reply,
            }),
            match final(self).seek_calls().last().reply {
                Ok(at) => raw == at && at >= 0 && (whence == 0 && offset == 0 ==> at == 0),
                Err(e) => raw == -1 && final(self).pending_errno() == Some(e) && e.raw_errno() is Some,
            };

    // A syscall can fill only the requested part of the initialized slice.
    fn read_slice(&mut self, fd: i32, buf: &mut [u8], available: usize, count: usize) -> (raw: i64)
        requires count <= available <= old(buf).len(),
        ensures
            final(self).seek_calls() == old(self).seek_calls(),
            final(self).errno_reads() == old(self).errno_reads(),
            final(buf).len() == old(buf).len(),
            final(self).read_calls() == old(self).read_calls().push(Transfer {
                fd, available, count, reply: final(self).read_calls().last().reply,
            }),
            final(self).read_calls().last().returned(raw),
            final(self).read_calls().last().reply matches Err(e) && e.raw_errno() == Some(EINTR) ==>
                final(self).interruptions_left() < old(self).interruptions_left(),
            match final(self).read_calls().last().reply {
                Ok(bytes) => final(buf)@.take(raw as int) == bytes,
                Err(e) => final(self).pending_errno() == Some(e) && e.raw_errno() is Some,
            };

    // The physical write is into the unfilled extent. Its return makes those
    // bytes available to advance the cursor, which still has its old extent.
    fn read_cursor(&mut self, fd: i32, cursor: &Cursor, count: usize) -> (raw: i64)
        requires cursor.valid(), count <= cursor.available,
        ensures
            final(self).seek_calls() == old(self).seek_calls(),
            final(self).errno_reads() == old(self).errno_reads(),
            final(self).read_calls() == old(self).read_calls().push(Transfer {
                fd, available: cursor.available, count, reply: final(self).read_calls().last().reply,
            }),
            final(self).read_calls().last().returned(raw),
            final(self).read_calls().last().reply matches Err(e) && e.raw_errno() == Some(EINTR) ==>
                final(self).interruptions_left() < old(self).interruptions_left(),
            final(self).read_calls().last().reply matches Err(e) ==>
                final(self).pending_errno() == Some(e) && e.raw_errno() is Some;

    fn last_os_error(&mut self) -> (e: Self::Error)
        requires old(self).pending_errno() is Some,
        ensures final(self).seek_calls() == old(self).seek_calls(),
            final(self).read_calls() == old(self).read_calls(),
            final(self).errno_reads() == old(self).errno_reads() + 1,
            final(self).interruptions_left() == old(self).interruptions_left(),
            old(self).pending_errno() == Some(e);
}

spec fn sought<K: Kernel>(before: &K, after: &K, fd:i32, pos: SeekFrom, r: Result<u64, K::Error>) -> bool {
    let reply = after.seek_calls().last().reply;
    &&& after.read_calls() == before.read_calls()
    &&& after.seek_calls() == before.seek_calls().push(Call {
        fd, offset: pos.offset(), whence: pos.whence(), reply,
    })
    &&& match reply {
        Ok(at) => at >= 0 && r == Ok(at as u64) && after.errno_reads() == before.errno_reads()
            && (pos == SeekFrom::Start(0) ==> at == 0),
        Err(e) => r == Err(e) && e.raw_errno() is Some && after.errno_reads() == before.errno_reads() + 1,
    }
}

pub(super) struct File<K: Kernel> {
    owner: NativeFile,
    inner: K,
    initial: Ghost<K>,
    reservation_failed: Ghost<bool>,
    observation: Ghost<ReadState<K::Error>>,
}

impl<K: Kernel> File<K> {
    fn as_raw_fd(&self) -> (r:i32)
        ensures r == self.owner.descriptor,
    {
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/response_fd.rs"))
    }

    spec fn seek_result(&self,after:&Self,pos:SeekFrom,result:Result<u64,K::Error>)->bool {
        self.owner==after.owner && self.initial==after.initial &&
            sought(&self.inner,&after.inner,self.owner.descriptor,pos,result)
    }

    fn seek(&mut self, pos: SeekFrom) -> (r: Result<u64, K::Error>)
        ensures old(self).seek_result(final(self),pos, r),
    {
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/file_seek.rs"))
    }

    fn borrowed_seek(&mut self, pos: SeekFrom) -> (r: Result<u64, K::Error>)
        ensures old(self).seek_result(final(self),pos, r),
    {
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/borrowed_seek.rs"))
    }

    fn unix_seek(&mut self, pos: SeekFrom) -> (r: Result<u64, K::Error>)
        ensures old(self).seek_result(final(self),pos, r),
    {
        let fd = self.as_raw_fd();
        let kernel = &mut self.inner;
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/unix_seek.rs"))
    }

    fn measure(&mut self) -> (r: Result<u64, K::Error>)
        ensures old(self).seek_result(final(self),SeekFrom::End(0), r),
    {
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/response_seek_end.rs"))
    }

    fn rewind_zero(&mut self) -> (r: Result<(), K::Error>)
        ensures old(self).seek_result(final(self),SeekFrom::Start(0),
            match r { Ok(()) => Ok(0), Err(e) => Err(e) }),
    {
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/response_rewind.rs"))
    }

    spec fn received(&self, after:&Self, limit:int, answer:Result<Seq<u8>,K::Error>) -> bool {
        self.scope()==after.scope() && after.collection(self.reads(),limit,answer)
    }

    // Failed reads discard the vector, never the receipts for its prefix.
    pub(crate) open spec fn collection(&self,prior:Seq<Transfer<K::Error>>,limit:int,
        answer:Result<Seq<u8>,K::Error>)->bool {
        let bytes=collected(self.reads());
        &&& receipts(prior,self) && Self::ceiling(self.scope())==collected(prior).len()+limit
        &&& collected(prior).is_prefix_of(bytes) && bytes.len()<=collected(prior).len()+limit
        &&& if self.allocation_failed() {
            reservation(answer) && pending(prior,self)
        } else { terminal_read_error(prior.len(),self)==answer.err() }
        &&& answer matches Err(e) ==> self.allocation_failed()==(e.raw_errno() is None)
        &&& answer matches Ok(data) ==> bytes==collected(prior)+data && data.len()<=limit &&
            (data.len()<limit ==> reached_eof(prior.len(),self))
    }

    fn capped(&mut self, limit: u64) -> (r: Result<Vec<u8>, K::Error>)
        requires old(self).witnessed(),
            old(self).state() matches ReadState::Rewound(n) && limit==crate::read_budget::read_cap(n),
        ensures old(self).received(final(self),limit as int,match r {Ok(bytes)=>Ok(bytes@),Err(e)=>Err(e)}),
    {
        reveal(receipts);
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/response_read_capped.rs"))
    }

    fn default_rewind(&mut self) -> (r: Result<(), K::Error>)
        ensures old(self).seek_result(final(self),SeekFrom::Start(0),
            match r { Ok(()) => Ok(0), Err(e) => Err(e) }),
    {
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/seek_rewind.rs"))
    }
}

impl<K: Kernel> Reader for File<K> {
    type Scope = (NativeFile, K, Seq<Call<K::Error>>);
    type Error = K::Error;

    closed spec fn scope(&self) -> Self::Scope { (self.owner,self.initial@,self.inner.seek_calls()) }
    closed spec fn ceiling(scope:Self::Scope)->int {
        let (_,initial,seeks)=scope;
        let first=initial.seek_calls().len() as int;
        let limit=if first<seeks.len() && seeks[first].reply is Ok {
            crate::read_budget::read_cap(seeks[first].reply->Ok_0 as u64)
        } else { 0int };
        collected(initial.read_calls()).len()+limit
    }
    closed spec fn fd(&self)->i32 { self.owner.descriptor }
    open spec fn reads(&self) -> Seq<Transfer<Self::Error>> { self.endpoint().read_calls() }
    closed spec fn interruptions_left(&self) -> nat { self.inner.interruptions_left() }
    open spec fn retryable(error: Self::Error) -> bool {
        match error.raw_errno() { Some(errno) => errno == EINTR, None => error.category() is Interrupted }
    }

    fn interrupted(error: &Self::Error) -> bool {
        match error.raw_os_error() {
            Some(errno) => include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/interrupted.rs")),
            None => matches!(error.kind(), Category::Interrupted),
        }
    }

    fn read(&mut self, buf: &mut [u8], max: usize) -> Result<usize, K::Error> {
        let fd = self.as_raw_fd();
        let kernel = &mut self.inner;
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/response_read.rs"))
    }

    fn read_buf(&mut self, cursor: &mut Cursor) -> Result<(), K::Error> {
        let fd = self.as_raw_fd();
        let kernel = &mut self.inner;
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/response_read_buf.rs"))
    }
}

impl<K: Kernel> File<K> {
    pub(crate) closed spec fn endpoint(&self) -> K { self.inner }

    pub(crate) closed spec fn allocation_failed(&self) -> bool { self.reservation_failed@ }

    // Only the suffix of the stream receipts belongs to this opening.
    pub(crate) open spec fn on_owner(&self,fd:int) -> bool {
        let seeks=self.endpoint().seek_calls();
        let reads=self.endpoint().read_calls();
        let cut=self.initial().seek_calls().len();
        let prior=self.initial().read_calls();
        let measured=|n:u64| cut<seeks.len() && n<=i64::MAX && seeks[cut as int].reply==Ok(n as i64);
        let ready=|n:u64| measured(n) && seeks.len()==cut+2 && seeks.last().reply==Ok(0i64);
        &&& self.handle()==fd && self.witnessed()
        &&& self.initial().seek_calls().is_prefix_of(seeks) && receipts(prior,self)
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
            q.reply matches Ok(at) && (q.whence==libc::SEEK_END ==> at==image.len())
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
            assert(reads[reads.len()-1].reply matches Err(e) ==> Self::retryable(e));
        }
        assert(terminal_read_error(prior,self) is None);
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
        exists|measured:K| #[trigger] sought(&self.initial@,&measured,self.owner.descriptor,SeekFrom::End(0),Ok(length))
            && sought(&measured,&self.inner,self.owner.descriptor,SeekFrom::Start(0),result)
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
    open spec fn handle(&self) -> int { self.fd() as int }
    closed spec fn state(&self) -> ReadState<K::Error> { self.observation@ }

    closed spec fn witnessed(&self) -> bool {
        match self.state() {
            ReadState::Open => self.inner==self.initial@,
            ReadState::AtEnd(n) => sought(&self.initial@,&self.inner,self.owner.descriptor,SeekFrom::End(0),Ok(n)),
            ReadState::Rewound(n) => self.rewound(n,Ok(0)),
            ReadState::Observed(n,bytes) => self.streamed(n,Ok(bytes)),
            ReadState::Failed(ReadOperation::Measure,e) =>
                sought(&self.initial@,&self.inner,self.owner.descriptor,SeekFrom::End(0),Err(e)),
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
        assert(sought(&self.initial@,&old(self).inner,self.owner.descriptor,SeekFrom::End(0),Ok(length)));
        assert(sought(&old(self).inner,&self.inner,self.owner.descriptor,SeekFrom::Start(0),match result {Ok(_)=>Ok(0),Err(e)=>Err(e)}));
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
