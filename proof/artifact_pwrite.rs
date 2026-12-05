//! Project the signed raw positioned write into the exact writer's effects.

use super::{Call, Error, Write, Writer, all, written};
use crate::transfers::{READ_LIMIT, Raw, narrow, unsigned};
use vstd::prelude::*;

verus! {

type RawCall = Raw<Seq<u8>>;

spec fn call(c:RawCall) -> Call {
    c.receipt(Write { bytes:c.buf, attempted:c.count }, |errno| Error::Os(errno))
}

trait Kernel {
    spec fn fd(&self) -> i32;
    spec fn image(&self) -> Seq<u8>;
    spec fn buffered(&self) -> bool;
    spec fn calls(&self) -> Seq<RawCall>;
    spec fn errno_reads(&self) -> nat;

    fn descriptor(&self) -> (fd:i32) ensures fd == self.fd();

    fn pwrite64(&mut self, fd:i32, buf:&[u8], count:usize, offset:i64) -> (raw:i64)
        requires fd == old(self).fd(), count <= buf.len(), unsigned(offset) + buf.len() <= old(self).image().len(),
        ensures final(self).fd() == old(self).fd(), final(self).buffered() == old(self).buffered(),
            final(self).calls() == old(self).calls().push(RawCall { fd, offset, count, buf:buf@,
                raw, errno:final(self).calls().last().errno }),
            final(self).errno_reads() == old(self).errno_reads(),
            if raw == -1 {
                let errno = final(self).calls().last().errno;
                written(old(self).image(),final(self).image(),unsigned(offset),buf@,0,
                    if old(self).buffered() || errno == super::libc::EINTR || offset < 0 { 0 } else { count as nat })
            } else {
                0 <= raw <= count && offset >= 0 &&
                    written(old(self).image(),final(self).image(),unsigned(offset),buf@,raw as int,0)
            };

    fn last_os_error(&mut self) -> (errno:i32)
        requires old(self).calls().len() > 0, old(self).calls().last().raw == -1,
        ensures final(self).fd() == old(self).fd(), final(self).image() == old(self).image(),
            final(self).buffered() == old(self).buffered(), final(self).calls() == old(self).calls(),
            errno == old(self).calls().last().errno, final(self).errno_reads() == old(self).errno_reads()+1;
}

struct Scoped<K:Kernel>(K);

impl<K:Kernel> Writer for Scoped<K> {
    closed spec fn image(&self) -> Seq<u8> { self.0.image() }
    closed spec fn calls(&self) -> Seq<Call> { self.0.calls().map_values(|c:RawCall| call(c)) }
    closed spec fn buffered(&self) -> bool { self.0.buffered() }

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
            assert(last.fd == fd && last.count == if buf.len() < READ_LIMIT {buf.len()} else {READ_LIMIT});
            assert(self.0.errno_reads() == before.errno_reads() + if last.raw == -1 { 1int } else { 0int });
            assert(call(last) == Call {at:off, buf:Write {bytes:buf@, attempted:count}, reply:result});
            assert(self.calls() =~= before.calls().map_values(|c:RawCall| call(c)).push(call(last)));
            if last.raw == -1 && signed < 0 {
                assert forall|i:int| 0 <= i < before.image().len()
                    implies #[trigger] self.0.image()[i] == before.image()[i] by {}
            }
        }
        result
    }
}

fn write_file<K:Kernel>(k:K, bytes:&[u8], offset:u64) -> (r: (Result<(),Error>, Scoped<K>))
    requires offset + bytes.len() <= u64::MAX, offset + bytes.len() <= k.image().len(),
    ensures super::completed(&Scoped(k),&r.1,offset,bytes@,r.0),
        crate::file_bytes::positioned_write(k.image(),offset,bytes@,r.1.0.image(),k.buffered(),r.0),
{
    let mut writer = Scoped(k);
    let result = all(&mut writer,bytes,offset);
    (result,writer)
}

}
