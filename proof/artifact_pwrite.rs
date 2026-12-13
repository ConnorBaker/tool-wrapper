//! Project the signed raw positioned write into the exact writer's effects.

use super::{Call, Error, Write, Writer, all, fill, written};
use crate::staged::{OpenFile, same_descriptor};
use crate::transfers::{self, History, READ_LIMIT, Raw, narrow, unsigned};
use vstd::prelude::*;

verus! {

pub(crate) type RawCall = Raw<Seq<u8>>;

spec fn call(c:RawCall) -> Call {
    c.receipt(Write { bytes:c.buf, attempted:c.count }, |errno| Error::Os(errno))
}

pub(crate) trait Kernel: OpenFile {
    type WriteFrame;
    spec fn write_frame(&self) -> Self::WriteFrame;
    spec fn buffered(&self) -> bool;
    spec fn calls(&self) -> Seq<RawCall>;
    spec fn errno_reads(&self) -> nat;
    spec fn remaining_write_interruptions(&self) -> nat;

    fn descriptor(&self) -> (fd:i32) ensures fd as int == self.slot();

    fn pwrite64(&mut self, fd:i32, buf:&[u8], count:usize, offset:i64) -> (raw:i64)
        requires fd as int == old(self).slot(), count <= buf.len(), unsigned(offset) <= old(self).bytes().len(),
            !old(self).buffered() ==> unsigned(offset) + buf.len() <= old(self).bytes().len(),
        ensures final(self).write_frame() == old(self).write_frame(),
            same_descriptor(old(self), final(self)), final(self).buffered() == old(self).buffered(),
            final(self).calls() == old(self).calls().push(RawCall { fd, offset, count, buf:buf@,
                raw, errno:final(self).calls().last().errno }),
            final(self).calls().last().interrupted() ==> final(self).remaining_write_interruptions() < old(self).remaining_write_interruptions(),
            final(self).errno_reads() == old(self).errno_reads(),
            if raw == -1 {
                let errno = final(self).calls().last().errno;
                written(old(self).bytes(),final(self).bytes(),unsigned(offset),buf@,0,
                    if old(self).buffered() || errno == super::libc::EINTR || offset < 0 { 0 } else { count as nat })
            } else {
                0 <= raw <= count && offset >= 0 &&
                    written(old(self).bytes(),final(self).bytes(),unsigned(offset),buf@,raw as int,0)
            };

    fn last_os_error(&mut self) -> (errno:i32)
        requires old(self).calls().len() > 0, old(self).calls().last().raw == -1,
        ensures final(self).write_frame() == old(self).write_frame(),
            same_descriptor(old(self), final(self)), final(self).bytes() == old(self).bytes(),
            final(self).buffered() == old(self).buffered(), final(self).calls() == old(self).calls(),
            final(self).remaining_write_interruptions() == old(self).remaining_write_interruptions(),
            errno == old(self).calls().last().errno, final(self).errno_reads() == old(self).errno_reads()+1;
}

pub(crate) struct Scoped<K:Kernel>(pub(crate) K);

impl<K: Kernel> OpenFile for Scoped<K> {
    open spec fn slot(&self) -> u32 { self.0.slot() }
    closed spec fn description(&self) -> int { self.0.description() }
    closed spec fn bytes(&self) -> Seq<u8> { self.0.bytes() }
    closed spec fn offset(&self) -> int { self.0.offset() }
    closed spec fn close_on_exec(&self) -> bool { self.0.close_on_exec() }
    fn raw_slot(&self) -> u32 { crate::public_files::raw_slot(self.0.descriptor()) }
}

impl<K:Kernel> History for Scoped<K> {
    open spec fn follows(&self, earlier:&Self) -> bool {
        &&& earlier.0.slot() == self.0.slot()
        &&& transfers::recorded((earlier.0.calls(),earlier.0.errno_reads()),(self.0.calls(),self.0.errno_reads()),
            self.0.slot() as int,|s:Seq<u8>| s.len())
    }
    proof fn initial(&self) {
        transfers::unchanged((self.0.calls(),self.0.errno_reads()),self.0.slot() as int,|s:Seq<u8>| s.len());
    }
}

impl<K:Kernel> Writer for Scoped<K> {
    type Frame = K::WriteFrame;
    closed spec fn write_frame(&self) -> Self::Frame { self.0.write_frame() }
    closed spec fn calls(&self) -> Seq<Call> { self.0.calls().map_values(|c:RawCall| call(c)) }
    closed spec fn buffered(&self) -> bool { self.0.buffered() }
    closed spec fn write_interruptions(&self) -> nat { self.0.remaining_write_interruptions() }

    fn write_at(&mut self,buf:&[u8],off:u64) -> Result<usize,Error> {
        let fd = self.0.descriptor();
        let ghost before = self.0;
        let count = include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/read_count.rs"));
        let signed = #[verifier::truncate] (off as i64);
        assert(((off as i64) as u64) == off) by (bit_vector);
        assert(unsigned(signed) == off);
        let kernel=&mut self.0;
        let result = include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/pwrite.rs"))
            .map_err(|e:i32| -> (r:Error) ensures r==Error::Os(e) {Error::Os(e)});
        proof {
            let events = self.0.calls();
            let last = events.last();
            assert(call(last) == Call {at:off, buf:Write {bytes:buf@, attempted:count}, reply:result});
            assert(self.calls() =~= before.calls().map_values(|c:RawCall| call(c)).push(call(last)));
            assert forall|start:&Self| old(self).follows(start) implies #[trigger] self.follows(start) by {
                transfers::append((start.0.calls(),start.0.errno_reads()),(old(self).0.calls(),old(self).0.errno_reads()),
                    (events,self.0.errno_reads()),fd as int,|s:Seq<u8>| s.len());
            }
            if last.raw == -1 && signed < 0 {
                assert forall|i:int| 0 <= i < before.bytes().len()
                    implies #[trigger] self.0.bytes()[i] == before.bytes()[i] by {}
            }
        }
        result
    }
}

pub(crate) closed spec fn writing<K:Kernel>(before:&Scoped<K>, after:&Scoped<K>, offset:u64,
    bytes:Seq<u8>, r:Result<(),Error>) -> bool {
    super::completed(before,after,offset,bytes,r)
}

pub(crate) proof fn progress<K:Kernel>(before:&Scoped<K>,after:&Scoped<K>,start:u64,bytes:Seq<u8>,r:Result<(),Error>)
    requires writing(before,after,start,bytes,r), transfers::advancing(before.0.calls().len(),after.0.calls()),
    ensures r is Ok,
{
    if r is Err {
        reveal_with_fuel(transfers::cursor,2);
        let last = after.0.calls().last();
        assert(after.0.calls().len() > before.0.calls().len());
        assert(transfers::admitted(last,before.slot() as int,|s:Seq<u8>| s.len()));
        assert(after.calls().last() == call(last));
    }
}

pub(crate) fn write_file<K:Kernel>(k:K, bytes:&[u8], offset:u64) -> (r: (Result<(),Error>, Scoped<K>))
    requires offset + bytes.len() <= u64::MAX, offset + bytes.len() <= k.bytes().len(),
    ensures writing(&Scoped(k),&r.1,offset,bytes@,r.0), r.1.follows(&Scoped(k)),
        r.1.0.write_frame() == k.write_frame(),
        same_descriptor(&k,&r.1.0), r.1.0.buffered() == k.buffered(),
        crate::file_bytes::positioned_write(k.bytes(),offset,bytes@,r.1.0.bytes(),k.buffered(),r.0),
{
    let mut writer = Scoped(k);
    let result = all(&mut writer,bytes,offset);
    (result,writer)
}


pub(crate) closed spec fn filling<K:Kernel>(before:&Scoped<K>, after:&Scoped<K>, bytes:Seq<u8>, r:Result<(),Error>) -> bool {
    super::completed(before,after,0,bytes,r)
}

// On a fresh buffered file the native failed request starts exactly
// where the visible prefix ends. Its physical reply determines the error.
pub(crate) proof fn failed_fill<K:Kernel>(before:&Scoped<K>, after:&Scoped<K>, bytes:Seq<u8>, error:Error)
    requires before.bytes().len()==0, before.0.buffered(), filling(before,after,bytes,Err(error)),
    ensures same_descriptor(before,after), after.follows(before),
        after.0.calls().len()>before.0.calls().len(),
        after.bytes().len()<bytes.len(), after.bytes()==bytes.take(after.bytes().len() as int),
        ({
            let last=after.0.calls().last();
            &&& last.fd==before.slot() && unsigned(last.offset)==after.bytes().len()
            &&& last.buf==bytes.skip(after.bytes().len() as int) && 0<last.count<=last.buf.len()
            &&& if last.raw == -1 { !last.interrupted() && error==Error::Os(last.errno) }
                else { last.raw==0 && error==Error::WriteZero }
        }),
{
    let i=after.0.calls().len()-1;
    let last=after.0.calls()[i];
    let done=super::stop(before,after,0,bytes,Err(error))->Some_0;
    reveal_with_fuel(transfers::cursor,2);
    assert(i>=before.0.calls().len());
    assert(after.calls().last()==call(last));
    assert(transfers::admitted(last,before.slot() as int,|s:Seq<u8>| s.len()));
    assert(after.bytes() =~= bytes.take(done));
    assert((i64::MAX as usize)>0usize) by (bit_vector);
}

pub(crate) fn fill_file<K:Kernel>(file:&mut Scoped<K>, bytes:&[u8], start:u64) -> (r:Result<(),Error>)
    requires old(file).bytes().len() == 0, old(file).0.buffered(), start == 0,
    ensures same_descriptor(old(file), final(file)), final(file).0.buffered(),
        filling(old(file),final(file),bytes@,r),
        r matches Err(e) ==> !(e is Other),
        r is Ok ==> final(file).bytes() == bytes@,
        r is Err ==> final(file).bytes().len() <= bytes.len() &&
            final(file).bytes() == bytes@.take(final(file).bytes().len() as int),
{
    fill(file,bytes)
}

}
