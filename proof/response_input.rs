//! Refine a regular response file's observations at the pinned std/Linux boundary.

use crate::read_budget::{ReadSource, ReadState};
use vstd::prelude::*;

verus! {

mod libc {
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

struct Call<E> { fd: i32, offset: i64, whence: i32, reply: Result<i64, E> }

trait Kernel {
    type Error;
    spec fn fd(&self) -> i32;
    spec fn calls(&self) -> Seq<Call<Self::Error>>;
    spec fn errno_reads(&self) -> nat;
    spec fn streamed(&self) -> Seq<u8>;

    fn descriptor(&self) -> (fd: i32) ensures fd == self.fd();

    fn lseek64(&mut self, fd: i32, offset: i64, whence: i32) -> (raw: i64)
        requires fd == old(self).fd(),
        ensures
            final(self).fd() == fd, final(self).errno_reads() == old(self).errno_reads(),
            final(self).calls() == old(self).calls().push(Call {
                fd, offset, whence, reply: final(self).calls().last().reply,
            }),
            match final(self).calls().last().reply {
                Ok(at) => raw == at && at >= 0 && (whence == 0 && offset == 0 ==> at == 0),
                Err(_) => raw == -1,
            };

    fn last_os_error(&mut self) -> (e: Self::Error)
        requires old(self).calls().len() > 0, old(self).calls().last().reply is Err,
        ensures final(self).fd() == old(self).fd(), final(self).calls() == old(self).calls(),
            final(self).errno_reads() == old(self).errno_reads() + 1,
            old(self).calls().last().reply == Err(e);

    // The returning std stream loop supplies observed bytes. Allocation and
    // the syscall-by-syscall construction of that prefix remain assumptions.
    fn read_to_end_capped(&mut self, limit: u64, bytes: &mut Vec<u8>) -> (r: Result<usize, Self::Error>)
        requires old(bytes)@.len() == 0,
        ensures final(self).fd() == old(self).fd(), final(self).calls() == old(self).calls(),
            final(self).streamed().len() <= limit,
            r matches Ok(n) ==> final(bytes)@ == final(self).streamed() && final(bytes)@.len() == n;
}

spec fn sought<K: Kernel>(before: &K, after: &K, pos: SeekFrom, r: Result<u64, K::Error>) -> bool {
    let reply = after.calls().last().reply;
    &&& after.fd() == before.fd()
    &&& after.calls() == before.calls().push(Call {
        fd: before.fd(), offset: pos.offset(), whence: pos.whence(), reply,
    })
    &&& match reply {
        Ok(at) => at >= 0 && r == Ok(at as u64) && after.errno_reads() == before.errno_reads()
            && (pos == SeekFrom::Start(0) ==> at == 0),
        Err(e) => r == Err(e) && after.errno_reads() == before.errno_reads() + 1,
    }
}

struct File<K: Kernel> {
    inner: K,
    observation: Ghost<ReadState<K::Error>>,
}

impl<K: Kernel> File<K> {
    fn seek(&mut self, pos: SeekFrom) -> (r: Result<u64, K::Error>)
        ensures sought(&old(self).inner, &final(self).inner, pos, r),
    {
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/file_seek.rs"))
    }

    fn borrowed_seek(&mut self, pos: SeekFrom) -> (r: Result<u64, K::Error>)
        ensures sought(&old(self).inner, &final(self).inner, pos, r),
    {
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/borrowed_seek.rs"))
    }

    fn unix_seek(&mut self, pos: SeekFrom) -> (r: Result<u64, K::Error>)
        ensures sought(&old(self).inner, &final(self).inner, pos, r),
    {
        let fd = self.inner.descriptor();
        let kernel = &mut self.inner;
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/unix_seek.rs"))
    }

    fn measure(&mut self) -> (r: Result<u64, K::Error>)
        ensures sought(&old(self).inner, &final(self).inner, SeekFrom::End(0), r),
    {
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/response_seek_end.rs"))
    }

    fn rewind_zero(&mut self) -> (r: Result<(), K::Error>)
        ensures sought(&old(self).inner, &final(self).inner, SeekFrom::Start(0),
            match r { Ok(()) => Ok(0), Err(e) => Err(e) }),
    {
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/response_rewind.rs"))
    }

    fn capped(&mut self, limit: u64) -> (r: Result<Vec<u8>, K::Error>)
        ensures final(self).inner.fd() == old(self).inner.fd(),
            final(self).inner.calls() == old(self).inner.calls(),
            r matches Ok(bytes) ==> bytes@ == final(self).inner.streamed() && bytes@.len() <= limit,
    {
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/response_read_capped.rs"))
    }

    fn default_rewind(&mut self) -> (r: Result<(), K::Error>)
        ensures sought(&old(self).inner, &final(self).inner, SeekFrom::Start(0),
            match r { Ok(()) => Ok(0), Err(e) => Err(e) }),
    {
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/seek_rewind.rs"))
    }
}

impl<K: Kernel> ReadSource for File<K> {
    type Error = K::Error;
    closed spec fn handle(&self) -> int { self.inner.fd() as int }
    closed spec fn state(&self) -> ReadState<K::Error> { self.observation@ }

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
        result
    }

    fn read_capped(&mut self, limit: u64) -> Result<Vec<u8>, K::Error> {
        let ghost length = self.state()->Rewound_0;
        let result = self.capped(limit);
        self.observation = Ghost(match &result {
            Ok(bytes) => ReadState::Observed(length, bytes@), Err(e) => ReadState::Failed(*e),
        });
        result
    }
}

}
