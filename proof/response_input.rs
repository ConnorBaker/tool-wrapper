//! Refine a regular response file's observations at the pinned std/Linux boundary.

#[verus_verify]
#[path = "response_open.rs"]
pub(super) mod response_open;

use crate::read_budget::{ReadSource, ReadState};
use crate::response_take::{
    Buffer, Cursor, Reader, Transfer, collected, pending, reached_eof, read_to_end_capped,
    receipts, terminal_read_error,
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

pub(super) struct SeekScope<E> {
    pub(super) fd: i32,
    pub(super) calls: Seq<Call<E>>,
}

pub(super) trait Kernel {
    type Error;
    type Storage: Buffer<Self::Error>;

    spec fn scope(&self) -> SeekScope<Self::Error>;
    spec fn read_calls(&self) -> Seq<Transfer<Self::Error>>;
    spec fn errno_reads(&self) -> nat;
    // Finite consecutive EINTR replies at this read position.
    spec fn interruptions_left(&self) -> nat;
    spec fn pending_errno(&self) -> Option<Self::Error>;
    spec fn raw_errno(e: Self::Error) -> Option<i32>;
    spec fn interrupted_kind(e: Self::Error) -> bool;

    fn descriptor(&self) -> (fd: i32) ensures fd == self.scope().fd;
    fn error_code(e: &Self::Error) -> (code: Option<i32>) ensures code == Self::raw_errno(*e);
    fn other_interrupted(e: &Self::Error) -> (r: bool) ensures r == Self::interrupted_kind(*e);

    fn lseek64(&mut self, fd: i32, offset: i64, whence: i32) -> (raw: i64)
        requires fd == old(self).scope().fd,
        ensures
            final(self).scope().fd == fd, final(self).errno_reads() == old(self).errno_reads(),
            final(self).read_calls() == old(self).read_calls(),
            final(self).scope().calls == old(self).scope().calls.push(Call {
                fd, offset, whence, reply: final(self).scope().calls.last().reply,
            }),
            match final(self).scope().calls.last().reply {
                Ok(at) => raw == at && at >= 0 && (whence == 0 && offset == 0 ==> at == 0),
                Err(e) => raw == -1 && final(self).pending_errno() == Some(e) && Self::raw_errno(e) is Some,
            };

    // A syscall can fill only the requested part of the initialized slice.
    fn read_slice(&mut self, fd: i32, buf: &mut [u8], available: usize, count: usize) -> (raw: i64)
        requires fd == old(self).scope().fd, count <= available <= old(buf).len(),
        ensures
            final(self).scope() == old(self).scope(),
            final(self).errno_reads() == old(self).errno_reads(),
            final(buf).len() == old(buf).len(),
            final(self).read_calls() == old(self).read_calls().push(Transfer {
                fd, available, count, reply: final(self).read_calls().last().reply,
            }),
            final(self).read_calls().last().returned(raw),
            final(self).read_calls().last().reply matches Err(e) && Self::raw_errno(e) == Some(EINTR) ==>
                final(self).interruptions_left() < old(self).interruptions_left(),
            match final(self).read_calls().last().reply {
                Ok(bytes) => final(buf)@.take(raw as int) == bytes,
                Err(e) => final(self).pending_errno() == Some(e) && Self::raw_errno(e) is Some,
            };

    // The physical write is into the unfilled extent. Its return makes those
    // bytes available to advance the cursor, which still has its old extent.
    fn read_cursor(&mut self, fd: i32, cursor: &Cursor, count: usize) -> (raw: i64)
        requires fd == old(self).scope().fd, cursor.valid(), count <= cursor.available,
        ensures
            final(self).scope() == old(self).scope(),
            final(self).errno_reads() == old(self).errno_reads(),
            final(self).read_calls() == old(self).read_calls().push(Transfer {
                fd, available: cursor.available, count, reply: final(self).read_calls().last().reply,
            }),
            final(self).read_calls().last().returned(raw),
            final(self).read_calls().last().reply matches Err(e) && Self::raw_errno(e) == Some(EINTR) ==>
                final(self).interruptions_left() < old(self).interruptions_left(),
            final(self).read_calls().last().reply matches Err(e) ==>
                final(self).pending_errno() == Some(e) && Self::raw_errno(e) is Some;

    fn last_os_error(&mut self) -> (e: Self::Error)
        requires old(self).pending_errno() is Some,
        ensures final(self).scope() == old(self).scope(),
            final(self).read_calls() == old(self).read_calls(),
            final(self).errno_reads() == old(self).errno_reads() + 1,
            final(self).interruptions_left() == old(self).interruptions_left(),
            old(self).pending_errno() == Some(e);
}

spec fn sought<K: Kernel>(before: &K, after: &K, pos: SeekFrom, r: Result<u64, K::Error>) -> bool {
    let reply = after.scope().calls.last().reply;
    &&& after.scope().fd == before.scope().fd
    &&& after.read_calls() == before.read_calls()
    &&& after.scope().calls == before.scope().calls.push(Call {
        fd: before.scope().fd, offset: pos.offset(), whence: pos.whence(), reply,
    })
    &&& match reply {
        Ok(at) => at >= 0 && r == Ok(at as u64) && after.errno_reads() == before.errno_reads()
            && (pos == SeekFrom::Start(0) ==> at == 0),
        Err(e) => r == Err(e) && K::raw_errno(e) is Some && after.errno_reads() == before.errno_reads() + 1,
    }
}

pub(super) struct File<K: Kernel> {
    inner: K,
    initial: Ghost<K>,
    reservation_failed: Ghost<bool>,
    observation: Ghost<ReadState<K::Error>>,
}

impl<K: Kernel> File<K> {
    fn seek(&mut self, pos: SeekFrom) -> (r: Result<u64, K::Error>)
        ensures final(self).initial==old(self).initial, sought(&old(self).inner, &final(self).inner, pos, r),
    {
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/file_seek.rs"))
    }

    fn borrowed_seek(&mut self, pos: SeekFrom) -> (r: Result<u64, K::Error>)
        ensures final(self).initial==old(self).initial, sought(&old(self).inner, &final(self).inner, pos, r),
    {
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/borrowed_seek.rs"))
    }

    fn unix_seek(&mut self, pos: SeekFrom) -> (r: Result<u64, K::Error>)
        ensures final(self).initial==old(self).initial, sought(&old(self).inner, &final(self).inner, pos, r),
    {
        let fd = self.inner.descriptor();
        let kernel = &mut self.inner;
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/unix_seek.rs"))
    }

    fn measure(&mut self) -> (r: Result<u64, K::Error>)
        ensures final(self).initial==old(self).initial, sought(&old(self).inner, &final(self).inner, SeekFrom::End(0), r),
    {
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/response_seek_end.rs"))
    }

    fn rewind_zero(&mut self) -> (r: Result<(), K::Error>)
        ensures final(self).initial==old(self).initial, sought(&old(self).inner, &final(self).inner, SeekFrom::Start(0),
            match r { Ok(()) => Ok(0), Err(e) => Err(e) }),
    {
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/response_rewind.rs"))
    }

    spec fn received(&self, after:&Self, limit:int, answer:Result<Seq<u8>,K::Error>) -> bool {
        &&& after.inner.scope()==self.inner.scope()
        &&& after.initial==self.initial
        &&& receipts(self.reads(),after)
        &&& collected(self.reads()).is_prefix_of(collected(after.reads()))
        &&& collected(after.reads()).len()<=collected(self.reads()).len()+limit
        &&& if after.reservation_failed@ {
            answer==Err(K::Storage::out_of_memory()) && pending(self.reads(),after)
        } else { terminal_read_error(self.reads().len(),after)==answer.err() }
        &&& answer matches Ok(bytes) ==> bytes.len()<=limit &&
            (bytes.len()<limit ==> reached_eof(self.reads().len(),after)) &&
            collected(after.reads())==collected(self.reads())+bytes
    }

    fn capped(&mut self, limit: u64) -> (r: Result<Vec<u8>, K::Error>)
        ensures old(self).received(final(self),limit as int,match r {Ok(bytes)=>Ok(bytes@),Err(e)=>Err(e)}),
    {
        reveal(receipts);
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/response_read_capped.rs"))
    }

    fn default_rewind(&mut self) -> (r: Result<(), K::Error>)
        ensures final(self).initial==old(self).initial, sought(&old(self).inner, &final(self).inner, SeekFrom::Start(0),
            match r { Ok(()) => Ok(0), Err(e) => Err(e) }),
    {
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/seek_rewind.rs"))
    }
}

impl<K: Kernel> Reader for File<K> {
    type Scope = (K, SeekScope<K::Error>);
    type Error = K::Error;

    closed spec fn scope(&self) -> Self::Scope { (self.initial@,self.inner.scope()) }
    closed spec fn fd(&self)->i32 { self.inner.scope().fd }
    closed spec fn reads(&self) -> Seq<Transfer<Self::Error>> { self.inner.read_calls() }
    closed spec fn interruptions_left(&self) -> nat { self.inner.interruptions_left() }
    closed spec fn retryable(error: Self::Error) -> bool {
        match K::raw_errno(error) { Some(errno) => errno == EINTR, None => K::interrupted_kind(error) }
    }

    fn interrupted(error: &Self::Error) -> bool {
        match K::error_code(error) {
            Some(errno) => include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/interrupted.rs")),
            None => K::other_interrupted(error),
        }
    }

    fn read(&mut self, buf: &mut [u8], max: usize) -> Result<usize, K::Error> {
        let fd = self.inner.descriptor();
        let kernel = &mut self.inner;
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/response_read.rs"))
    }

    fn read_buf(&mut self, cursor: &mut Cursor) -> Result<(), K::Error> {
        let fd = self.inner.descriptor();
        let kernel = &mut self.inner;
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/response_read_buf.rs"))
    }
}

impl<K: Kernel> File<K> {
    spec fn rewound(&self, length:u64, result:Result<u64,K::Error>)->bool {
        exists|measured:K| #[trigger] sought(&self.initial@,&measured,SeekFrom::End(0),Ok(length))
            && sought(&measured,&self.inner,SeekFrom::Start(0),result)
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
    closed spec fn handle(&self) -> int { self.inner.scope().fd as int }
    closed spec fn state(&self) -> ReadState<K::Error> { self.observation@ }

    closed spec fn witnessed(&self) -> bool {
        match self.state() {
            ReadState::Open => self.inner==self.initial@,
            ReadState::AtEnd(n) => sought(&self.initial@,&self.inner,SeekFrom::End(0),Ok(n)),
            ReadState::Rewound(n) => self.rewound(n,Ok(0)),
            ReadState::Observed(n,bytes) => self.streamed(n,Ok(bytes)),
            ReadState::Failed(e) => sought(&self.initial@,&self.inner,SeekFrom::End(0),Err(e))
                || (exists|n:u64| #[trigger] self.rewound(n,Err(e)))
                || (exists|n:u64| #[trigger] self.streamed(n,Err(e))),
        }
    }

    fn seek_end(&mut self) -> Result<u64, K::Error> {
        let result = self.measure();
        self.observation = Ghost(match &result {
            Ok(length) => ReadState::AtEnd(*length), Err(e) => ReadState::Failed(*e),
        });
        result
    }

    fn rewind(&mut self) -> Result<(), K::Error> {
        let ghost length = self.state()->AtEnd_0;
        let result = self.rewind_zero();
        self.observation = Ghost(match &result {
            Ok(()) => ReadState::Rewound(length), Err(e) => ReadState::Failed(*e),
        });
        assert(sought(&self.initial@,&old(self).inner,SeekFrom::End(0),Ok(length)));
        assert(sought(&old(self).inner,&self.inner,SeekFrom::Start(0),match result {Ok(_)=>Ok(0),Err(e)=>Err(e)}));
        assert(self.rewound(length,match result {Ok(_)=>Ok(0),Err(e)=>Err(e)}));
        result
    }

    fn read_capped(&mut self, limit: u64) -> Result<Vec<u8>, K::Error> {
        let ghost length = self.state()->Rewound_0;
        let result = self.capped(limit);
        let ghost reply = match &result {Ok(bytes)=>Ok(bytes@),Err(e)=>Err(*e)};
        self.observation = Ghost(match &result {
            Ok(bytes) => ReadState::Observed(length, bytes@), Err(e) => ReadState::Failed(*e),
        });
        assert(self.inner.scope()==old(self).inner.scope());
        assert(self.initial==old(self).initial);
        reveal(receipts);
        assert(old(self).received(self,limit as int,reply));
        assert(self.streamed(length,reply));
        result
    }
}

}
