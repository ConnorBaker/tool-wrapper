//! The public path thunk uses Rust's escaped Unix byte Debug representation.

use vstd::prelude::*;

verus! {

broadcast use vstd::seq_lib::group_seq_properties;

type Bytes = Seq<u8>;

pub(super) trait Unicode {
    // RFC 3629 chunking and Rust's Unicode printability and escape tables.
    spec fn chunks(path:Bytes) -> Seq<(Seq<char>,Bytes)>;
    spec fn escaped_scalar(ch:char) -> Bytes;

}

pub(super) trait Writer<U:Unicode> {
    type Error;

    spec fn accepted(&self) -> Bytes;
    spec fn failure(&self) -> Option<Self::Error>;
    fn bytes(&mut self,bytes:&[u8]) -> (r:Result<(),Self::Error>)
        requires old(self).failure() is None,
        ensures observed(old(self).accepted(),final(self).accepted(),final(self).failure(),bytes@,r);
    // Rust's Debug for Path delegates to the Unix byte spelling. A
    // formatter error may leave an arbitrary accepted prefix of that spelling.
    fn path(&mut self, codec:&U, path:&[u8]) -> (r:Result<(),Self::Error>)
        requires old(self).failure() is None,
        ensures observed(old(self).accepted(),final(self).accepted(),final(self).failure(),spelling::<U>(path@),r);
}

pub(super) open spec fn observed<E>(
    before:Bytes, after:Bytes, failure:Option<E>, text:Bytes, r:Result<(),E>,
) -> bool {
    &&& before.is_prefix_of(after)
    &&& after.is_prefix_of(before+text)
    &&& match r {
        Ok(()) => failure is None && after == before+text,
        Err(e) => failure == Some(e),
    }
}

spec fn digit(n:int) -> u8 {
    if n < 10 { (0x30 + n) as u8 } else { (0x41 + n - 10) as u8 }
}

spec fn escaped_byte(b:u8) -> Bytes {
    seq![92u8,120u8,digit(b as int / 16),digit(b as int % 16)]
}

spec fn malformed(bytes:Bytes) -> Bytes
    decreases bytes.len(),
{
    if bytes.len() == 0 { Seq::empty() }
    else { malformed(bytes.drop_last()) + escaped_byte(bytes.last()) }
}

pub(super) closed spec fn escaped<U:Unicode>(chars:Seq<char>) -> Bytes
    decreases chars.len(),
{
    if chars.len() == 0 { Seq::empty() }
    else { escaped::<U>(chars.drop_last()) + U::escaped_scalar(chars.last()) }
}

spec fn body<U:Unicode>(chunks:Seq<(Seq<char>,Bytes)>) -> Bytes
    decreases chunks.len(),
{
    if chunks.len() == 0 { Seq::empty() }
    else {
        let (valid,bad) = chunks.last();
        body::<U>(chunks.drop_last()) + escaped::<U>(valid) + malformed(bad)
    }
}

pub(super) closed spec fn spelling<U:Unicode>(path:Bytes) -> Bytes {
    seq![34u8] + body::<U>(U::chunks(path)) + seq![34u8]
}

pub(super) fn quoted_path<U:Unicode,W:Writer<U>>(io:&mut W, codec:&U, path:&[u8]) -> (r:Result<(),W::Error>)
    requires old(io).failure() is None,
    ensures observed(old(io).accepted(),final(io).accepted(),final(io).failure(),spelling::<U>(path@),r),
{
    io.path(codec,path)
}

}
