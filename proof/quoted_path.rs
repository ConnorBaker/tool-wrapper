//! The public path thunk uses Rust's escaped Unix byte Debug representation.

use vstd::prelude::*;

macro_rules! pinned {
    ($name:literal) => {
        include!(concat!(env!("NATIVE_DIAGNOSTIC"), "/", $name))
    };
}

verus! {

broadcast use vstd::seq_lib::group_seq_properties;

type Bytes = Seq<u8>;

pub(super) struct Chunk<'a> {
    pub(super) valid: &'a str,
    pub(super) invalid: &'a [u8],
}

pub(super) trait Unicode {
    // RFC 3629 chunking and Rust's Unicode printability and escape tables.
    spec fn chunks(path:Bytes) -> Seq<(Seq<char>,Bytes)>;
    spec fn escaped_scalar(ch:char) -> Bytes;
    fn observe<'a>(&self,path:&'a [u8]) -> (r:Vec<Chunk<'a>>)
        ensures r@.map_values(|chunk:Chunk| (chunk.valid@,chunk.invalid@)) == Self::chunks(path@);
}

pub(super) trait Writer<U:Unicode> {
    type Error;

    spec fn accepted(&self) -> Bytes;
    spec fn failure(&self) -> Option<Self::Error>;
    fn bytes(&mut self,bytes:&[u8]) -> (r:Result<(),Self::Error>)
        requires old(self).failure() is None,
        ensures observed(old(self).accepted(),final(self).accepted(),final(self).failure(),bytes@,r);
    fn valid(&mut self,valid:&str) -> (r:Result<(),Self::Error>)
        requires old(self).failure() is None,
        ensures observed(old(self).accepted(),final(self).accepted(),final(self).failure(),escaped::<U>(valid@),r);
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

fn letter(n:u8) -> (r:u8)
    requires n < 16,
    ensures r == digit(n as int),
{
    if n < 10 { b'0' + n } else { b'A' + (n - 10) }
}

fn hex(b:u8) -> (r:[u8;4])
    ensures r@ == escaped_byte(b),
{
    let high = letter(b / 16);
    let low = letter(b % 16);
    let bytes = [b'\\',b'x',high,low];
    assert(bytes@ =~= escaped_byte(b));
    bytes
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

proof fn concat(a:Bytes,b:Bytes,c:Bytes)
    ensures (a+b)+c == a+(b+c),
{
    assert((a+b)+c =~= a+(b+c));
}

#[verifier::loop_isolation(false)]
fn invalid<U:Unicode,W:Writer<U>>(io:&mut W,bytes:&[u8]) -> (r:Result<(),W::Error>)
    requires old(io).failure() is None,
    ensures observed(old(io).accepted(),final(io).accepted(),final(io).failure(),malformed(bytes@),r),
{
    let ghost start = io.accepted();
    let mut i = 0usize;
    while i < bytes.len()
        invariant i <= bytes.len(), io.failure() is None, io.accepted() == start+malformed(bytes@.take(i as int)),
        decreases bytes.len()-i,
    {
        let b = bytes[i];
        let octet = pinned!("debug-byte.rs");
        let ghost sofar = bytes@.take(i as int);
        let ghost through = bytes@.take(i as int+1);
        let r = io.bytes(&octet);
        proof {
            assert(through.drop_last() =~= sofar);
            assert(through.last() == b);
            concat(start,malformed(sofar),escaped_byte(b));
            assert(malformed(through) == malformed(sofar)+escaped_byte(b));
        }
        if r.is_err() {
            proof { encoding_prefix(bytes@,i as int+1); }
            return r;
        }
        i += 1;
    }
    assert(bytes@.take(i as int) =~= bytes@);
    Ok(())
}

proof fn encoding_prefix(bytes:Bytes,n:int)
    requires 0 <= n <= bytes.len(),
    ensures malformed(bytes.take(n)).is_prefix_of(malformed(bytes)),
    decreases bytes.len(),
{
    if n < bytes.len() {
        let prior = bytes.drop_last();
        assert(prior.take(n) =~= bytes.take(n));
        encoding_prefix(prior,n);
    } else { assert(bytes.take(n) =~= bytes); }
}

proof fn chunk_prefix<U:Unicode>(parts:Seq<(Seq<char>,Bytes)>, n:int)
    requires 0 <= n <= parts.len(),
    ensures body::<U>(parts.take(n)).is_prefix_of(body::<U>(parts)),
    decreases parts.len(),
{
    if n < parts.len() {
        let prior = parts.drop_last();
        assert(prior.take(n) =~= parts.take(n));
        chunk_prefix::<U>(prior,n);
    } else { assert(parts.take(n) =~= parts); }
}

#[verifier::loop_isolation(false)]
fn debug_bytes<U:Unicode,W:Writer<U>>(io:&mut W,codec:&U,path:&[u8]) -> (r:Result<(),W::Error>)
    requires old(io).failure() is None,
    ensures observed(old(io).accepted(),final(io).accepted(),final(io).failure(),spelling::<U>(path@),r),
{
    let ghost start = io.accepted();
    let quote: [u8;1] = [pinned!("open-quote.rs")];
    assert(quote@ =~= seq![34u8]);
    let first = io.bytes(&quote);
    if first.is_err() { return first; }
    let ghost opened = io.accepted();
    let chunks = codec.observe(path);
    let ghost parts = U::chunks(path@);
    let mut i = 0usize;
    while i < chunks.len()
        invariant chunks.len() == parts.len(), i <= chunks.len(), io.failure() is None,
            chunks@.map_values(|chunk:Chunk| (chunk.valid@,chunk.invalid@)) == parts,
            io.accepted() == opened+body::<U>(parts.take(i as int)),
        decreases chunks.len()-i,
    {
        let chunk = &chunks[i];
        let ghost preceding = parts.take(i as int);
        let ghost through = parts.take(i as int+1);
        let ghost valid = escaped::<U>(chunk.valid@);
        let ghost bad = malformed(chunk.invalid@);
        proof {
            assert(through.drop_last() =~= preceding);
            assert(through.last() == (chunk.valid@,chunk.invalid@));
            concat(opened,body::<U>(preceding),valid);
            concat(opened,body::<U>(preceding)+valid,bad);
            chunk_prefix::<U>(parts,i as int+1);
            assert(body::<U>(through) == body::<U>(preceding)+valid+bad);
            assert((opened+body::<U>(preceding)+valid).is_prefix_of(opened+body::<U>(through)));
            assert((opened+body::<U>(through)).is_prefix_of(start+spelling::<U>(path@)));
        }
        let r = io.valid(chunk.valid);
        if r.is_err() { return r; }
        let r = invalid::<U,W>(io,chunk.invalid);
        if r.is_err() { return r; }
        i += 1;
    }
    assert(parts.take(i as int) =~= parts);
    let quote: [u8;1] = [pinned!("close-quote.rs")];
    assert(quote@ =~= seq![34u8]);
    proof {
        concat(start,seq![34u8],body::<U>(parts));
        concat(start,seq![34u8]+body::<U>(parts),quote@);
    }
    io.bytes(&quote)
}

fn slice_debug<U:Unicode,W:Writer<U>>(io:&mut W,codec:&U,path:&[u8]) -> (r:Result<(),W::Error>)
    requires old(io).failure() is None,
    ensures observed(old(io).accepted(),final(io).accepted(),final(io).failure(),spelling::<U>(path@),r),
{ pinned!("slice-debug.rs") }

fn os_debug<U:Unicode,W:Writer<U>>(io:&mut W,codec:&U,path:&[u8]) -> (r:Result<(),W::Error>)
    requires old(io).failure() is None,
    ensures observed(old(io).accepted(),final(io).accepted(),final(io).failure(),spelling::<U>(path@),r),
{ pinned!("os-to-slice.rs") }

fn path_debug<U:Unicode,W:Writer<U>>(io:&mut W,codec:&U,path:&[u8]) -> (r:Result<(),W::Error>)
    requires old(io).failure() is None,
    ensures observed(old(io).accepted(),final(io).accepted(),final(io).failure(),spelling::<U>(path@),r),
{ pinned!("path-to-os.rs") }

pub(super) fn quoted_path<U:Unicode,W:Writer<U>>(io:&mut W,codec:&U,path:&[u8]) -> (r:Result<(),W::Error>)
    requires old(io).failure() is None,
    ensures observed(old(io).accepted(),final(io).accepted(),final(io).failure(),spelling::<U>(path@),r),
{ pinned!("quoted-path.rs") }
}
