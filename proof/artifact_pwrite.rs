//! Refine the returning FileExt write using its positioned Linux trace.

use super::{Error, completed, write_receipt};
use crate::staged::{OpenFile, same_descriptor};
use crate::transfers::{self, Raw, unsigned};
use vstd::prelude::*;

verus! {

pub(crate) type RawCall = Raw<Seq<u8>>;

pub(crate) trait Kernel: OpenFile + Sized {
    type WriteFrame;
    spec fn write_frame(&self) -> Self::WriteFrame;
    spec fn buffered(&self) -> bool;
    spec fn calls(&self) -> Seq<RawCall>;
    spec fn errno_reads(&self) -> nat;

    // A returning FileExt call accounts for the raw attempts on the same
    // descriptor and for their effect on the file image.
    fn write_all_at(&mut self, bytes:&[u8], start:u64) -> (r:Result<(),Error>)
        requires start + bytes.len() <= u64::MAX, start <= old(self).bytes().len(),
            !old(self).buffered() ==> start + bytes.len() <= old(self).bytes().len(),
        ensures same_descriptor(old(self),final(self)), final(self).buffered()==old(self).buffered(),
            final(self).write_frame()==old(self).write_frame(),
            transfers::recorded((old(self).calls(),old(self).errno_reads()),(final(self).calls(),final(self).errno_reads()),
                old(self).slot() as int,|s:Seq<u8>| s.len()),
            write_receipt((old(self).bytes(),final(self).bytes()),start,bytes@,
                (old(self).calls().len(),final(self).calls()),old(self).buffered(),r);
}

pub(crate) open spec fn observed<K:Kernel>(before:&K,after:&K) -> bool {
    &&& before.slot() == after.slot()
    &&& transfers::recorded((before.calls(),before.errno_reads()),(after.calls(),after.errno_reads()),
        before.slot() as int,|s:Seq<u8>| s.len())
}

pub(crate) proof fn progress<K:Kernel>(before:&K,after:&K,start:u64,bytes:Seq<u8>,r:Result<(),Error>)
    requires completed(before,after,start,bytes,r), transfers::advancing(before.calls().len(),after.calls()),
    ensures r is Ok,
{
    if r is Err {
        reveal_with_fuel(transfers::cursor,2);
        let last = after.calls().last();
        assert(after.calls().len() > before.calls().len());
        assert(transfers::admitted(last,before.slot() as int,|s:Seq<u8>| s.len()));
    }
}

// On a fresh buffered file the native failed request starts exactly
// where the visible prefix ends. Its physical reply determines the error.
pub(crate) proof fn failed_fill<K:Kernel>(before:&K, after:&K, bytes:Seq<u8>, error:Error)
    requires before.bytes().len()==0, before.buffered(), completed(before,after,0,bytes,Err(error)),
    ensures same_descriptor(before,after), observed(before,after),
        after.calls().len()>before.calls().len(),
        after.bytes().len()<bytes.len(), after.bytes()==bytes.take(after.bytes().len() as int),
        ({
            let last=after.calls().last();
            &&& last.fd==before.slot() && unsigned(last.offset)==after.bytes().len()
            &&& last.buf==bytes.skip(after.bytes().len() as int) && 0<last.count<=last.buf.len()
            &&& if last.raw == -1 { !last.interrupted() && error==Error::Os(last.errno) }
                else { last.raw==0 && error==Error::WriteZero }
        }),
{
    let i=after.calls().len()-1;
    let last=after.calls()[i];
    let done=super::stop(before,after,0,bytes,Err(error))->Some_0;
    reveal_with_fuel(transfers::cursor,2);
    assert(i>=before.calls().len());
    assert(transfers::admitted(last,before.slot() as int,|s:Seq<u8>| s.len()));
    assert(after.bytes() =~= bytes.take(done));
    assert((i64::MAX as usize)>0usize) by (bit_vector);
}

}
